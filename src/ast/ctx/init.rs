// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! This module is responsible for initializing the [Context] with theories. Modify this module
//! for other extensions.

use crate::allocator::SortAllocator;
use crate::allocator::{CommandAllocator, ObjectAllocatorExt, StrAllocator};
use crate::ast::FunctionMeta;
use crate::ast::alg::BvLenExpr;
#[cfg(feature = "cnf")]
use crate::ast::cnf::CNFCache;
#[cfg(feature = "cache")]
use crate::ast::ctx::Caches;
use crate::ast::ctx::dialect::{ATSLIB_LOGIC, Dialect};
use crate::ast::ctx::{Arena, BvInSort, BvOutSort, EMP_SET, Sig, SigIndex, SortDef, Str, Theory};
use crate::ast::ctx::{Command, Context, ContextFrame, ContextMeta, ContextStack, LOGICS};
use crate::statics::*;
use dashu::integer::UBig;
use std::collections::HashMap;
use std::marker::PhantomData;

#[inline]
fn builtin(name: Str, sig: Sig) -> (Str, Vec<(Sig, FunctionMeta)>) {
    (name, vec![(sig, FunctionMeta::Opaque)])
}

#[inline]
fn builtins(name: Str, sigs: impl IntoIterator<Item = Sig>) -> (Str, Vec<(Sig, FunctionMeta)>) {
    (
        name,
        sigs.into_iter()
            .map(|s| (s, FunctionMeta::Opaque))
            .collect(),
    )
}

impl Context {
    /// Create a new context to manipulate SMT
    ///
    /// The context is in the default dialect; see [`Context::new_dialect`] for the others.
    pub fn new() -> Self {
        Self::new_dialect()
    }
}

impl<D: Dialect> Context<D> {
    /// The signature to install for an operator that ATSLIB leaves out: the one `sig` builds, or
    /// [`Sig::Rejected`] in a dialect without all the operators
    /// ([`AtsLib`](crate::ast::AtsLib)), which keeps the name reserved but rejects every use. `sig`
    /// is only called when it is needed.
    fn unless_atslib(sig: impl FnOnce() -> Sig) -> Sig {
        if D::ALL_OPERATORS {
            sig()
        } else {
            Sig::Rejected
        }
    }

    fn default_sorts(arena: &mut Arena) -> HashMap<Str, SortDef> {
        let bool = arena.allocate_symbol(BOOL);
        HashMap::from([(bool, SortDef::Opaque(0))])
    }

    fn default_meta() -> ContextMeta<D> {
        ContextMeta {
            logic: None,
            theories: &EMP_SET,
            dialect: PhantomData,
        }
    }

    fn default_stack(arena: &mut Arena) -> ContextStack {
        ContextStack::new(
            ContextFrame {
                sorts: Self::default_sorts(arena),
                symbol_table: Default::default(),
            },
            D::GLOBAL_DECLARATIONS,
        )
    }

    #[cfg(feature = "cache")]
    fn default_caches() -> Caches {
        Caches {
            global_def_cache: Default::default(),
            defined_symbols: Default::default(),
            #[cfg(feature = "cnf")]
            cnf_cache: CNFCache::new(),
        }
    }

    /// Create a new context to manipulate SMT in dialect `D`, e.g.
    /// `Context::<AtsLib>::new_dialect()`. [`Context::new`] creates one in the default
    /// dialect.
    pub fn new_dialect() -> Self {
        let mut arena = Arena::new();
        let stack = Self::default_stack(&mut arena);
        Self {
            arena,
            meta: Self::default_meta(),
            stack,
            #[cfg(feature = "cache")]
            caches: Self::default_caches(),
        }
    }

    /// Reset the context to its initial state and return the [`reset`](Command) command: the
    /// logic becomes unset and all declarations and assertion levels are dropped.
    ///
    /// The arena is kept, so previously allocated objects remain valid.
    pub fn reset_context(&mut self) -> Command {
        self.meta = Self::default_meta();
        self.stack = Self::default_stack(&mut self.arena);
        #[cfg(feature = "cache")]
        {
            self.caches = Self::default_caches();
        }
        self.arena.reset()
    }

    fn extend_theory_ints(&mut self) {
        let int = self.int_sort();
        self.stack.builtins_mut().sorts.insert(
            self.arena.allocate_symbol(int.sort_name()),
            SortDef::Opaque(0),
        );

        let divisible = self.allocate_symbol(DIVISIBLE);
        let minus = self.allocate_symbol(SUB);
        let plus = self.allocate_symbol(ADD);
        let times = self.allocate_symbol(MUL);
        let div = self.allocate_symbol(IDIV);
        let modd = self.allocate_symbol(MOD);
        let abs = self.allocate_symbol(ABS);
        let le = self.allocate_symbol(LE);
        let lt = self.allocate_symbol(LT);
        let ge = self.allocate_symbol(GE);
        let gt = self.allocate_symbol(GT);
        let one_or_more = Sig::VarLenFunc(int.clone(), 1, int.clone());
        let two_or_more = Sig::VarLenFunc(int.clone(), 2, int.clone());
        let unary_sig = Sig::func(vec![int.clone()], int.clone());
        let binary_sig = Sig::func(vec![int.clone(), int.clone()], int.clone());
        let bin_pred_sig = Sig::VarLenFunc(int.clone(), 2, self.bool_sort());
        let default_symbol_table = HashMap::from([
            builtin(minus, one_or_more),
            builtin(plus, two_or_more.clone()),
            builtin(times, two_or_more.clone()),
            builtin(div, two_or_more.clone()),
            builtin(modd, binary_sig.clone()),
            builtin(abs, unary_sig.clone()),
            builtin(le, bin_pred_sig.clone()),
            builtin(lt, bin_pred_sig.clone()),
            builtin(ge, bin_pred_sig.clone()),
            builtin(gt, bin_pred_sig.clone()),
            builtin(
                divisible,
                Sig::ParFunc(
                    vec![SigIndex::Positive],
                    vec![],
                    vec![int.clone()],
                    self.bool_sort(),
                ),
            ),
        ]);
        self.touch_symbol_table();
        self.stack
            .builtins_mut()
            .symbol_table
            .extend(default_symbol_table);
    }

    fn extend_theory_reals(&mut self) {
        let real = self.real_sort();
        self.stack.builtins_mut().sorts.insert(
            self.arena.allocate_symbol(real.sort_name()),
            SortDef::Opaque(0),
        );
        let minus = self.allocate_symbol(SUB);
        let plus = self.allocate_symbol(ADD);
        let times = self.allocate_symbol(MUL);
        let real_div = self.allocate_symbol(RDIV);
        let le = self.allocate_symbol(LE);
        let lt = self.allocate_symbol(LT);
        let ge = self.allocate_symbol(GE);
        let gt = self.allocate_symbol(GT);
        let one_or_more = Sig::VarLenFunc(real.clone(), 1, real.clone());
        let two_or_more = Sig::VarLenFunc(real.clone(), 2, real.clone());
        let bin_pred_sig = Sig::VarLenFunc(real.clone(), 2, self.bool_sort());
        let default_symbol_table = HashMap::from([
            builtin(minus, one_or_more.clone()),
            builtin(plus, two_or_more.clone()),
            builtin(times, two_or_more.clone()),
            builtin(real_div, two_or_more),
            builtin(le, bin_pred_sig.clone()),
            builtin(lt, bin_pred_sig.clone()),
            builtin(ge, bin_pred_sig.clone()),
            builtin(gt, bin_pred_sig.clone()),
        ]);
        self.touch_symbol_table();
        self.stack
            .builtins_mut()
            .symbol_table
            .extend(default_symbol_table);
    }

    fn extend_theory_real_ints(&mut self) {
        let int = self.int_sort();
        let real = self.real_sort();
        self.stack.builtins_mut().sorts.insert(
            self.arena.allocate_symbol(int.sort_name()),
            SortDef::Opaque(0),
        );
        self.stack.builtins_mut().sorts.insert(
            self.arena.allocate_symbol(real.sort_name()),
            SortDef::Opaque(0),
        );

        let divisible = self.allocate_symbol(DIVISIBLE);
        let minus = self.allocate_symbol(SUB);
        let plus = self.allocate_symbol(ADD);
        let times = self.allocate_symbol(MUL);
        let div = self.allocate_symbol(IDIV);
        let real_div = self.allocate_symbol(RDIV);
        let modd = self.allocate_symbol(MOD);
        let abs = self.allocate_symbol(ABS);
        let le = self.allocate_symbol(LE);
        let lt = self.allocate_symbol(LT);
        let ge = self.allocate_symbol(GE);
        let gt = self.allocate_symbol(GT);
        let to_real = self.allocate_symbol(TO_REAL);
        let to_int = self.allocate_symbol(TO_INT);
        let is_int = self.allocate_symbol(IS_INT);
        let unary_sig = Sig::func(vec![int.clone()], int.clone());
        let two_ints = Sig::func(vec![int.clone(), int.clone()], int.clone());
        let two_or_more_ints = Sig::VarLenFunc(int.clone(), 2, int.clone());
        let two_or_more_reals = Sig::VarLenFunc(real.clone(), 2, real.clone());
        let one_or_more = [
            Sig::VarLenFunc(int.clone(), 1, int.clone()),
            Sig::VarLenFunc(real.clone(), 1, real.clone()),
        ];
        let two_or_more = [
            Sig::VarLenFunc(int.clone(), 2, int.clone()),
            Sig::VarLenFunc(real.clone(), 2, real.clone()),
        ];
        let bin_pred_sig = [
            Sig::VarLenFunc(int.clone(), 2, self.bool_sort()),
            Sig::VarLenFunc(real.clone(), 2, self.bool_sort()),
        ];
        let default_symbol_table = HashMap::from([
            builtins(minus, one_or_more),
            builtins(plus, two_or_more.clone()),
            builtins(times, two_or_more.clone()),
            builtin(div, two_or_more_ints.clone()),
            builtin(real_div, two_or_more_reals.clone()),
            builtin(modd, two_ints.clone()),
            builtin(abs, unary_sig.clone()),
            builtins(le, bin_pred_sig.clone()),
            builtins(lt, bin_pred_sig.clone()),
            builtins(ge, bin_pred_sig.clone()),
            builtins(gt, bin_pred_sig.clone()),
            builtin(to_real, Sig::func(vec![int.clone()], real.clone())),
            builtin(to_int, Sig::func(vec![real.clone()], int.clone())),
            builtin(is_int, Sig::func(vec![real.clone()], self.bool_sort())),
            builtin(
                divisible,
                Sig::ParFunc(
                    vec![SigIndex::Positive],
                    vec![],
                    vec![int.clone()],
                    self.bool_sort(),
                ),
            ),
        ]);
        self.touch_symbol_table();
        self.stack
            .builtins_mut()
            .symbol_table
            .extend(default_symbol_table);
    }

    fn extend_theory_strings(&mut self) {
        let string = self.string_sort();
        let reglan = self.reglan_sort();
        let int = self.int_sort();
        let bool = self.bool_sort();

        self.stack.builtins_mut().sorts.insert(
            self.arena.allocate_symbol(string.sort_name()),
            SortDef::Opaque(0),
        );
        self.stack.builtins_mut().sorts.insert(
            self.arena.allocate_symbol(int.sort_name()),
            SortDef::Opaque(0),
        );
        let reglan_sym = self.allocate_symbol(REGLAN);
        self.stack.builtins_mut().sorts.insert(
            reglan_sym,
            SortDef::TransparentBuiltin {
                params: vec![],
                sort: reglan.clone(),
            },
        );

        let str_unary_sig = Sig::func(vec![string.clone()], int.clone());
        let str_binary_sig = Sig::VarLenFunc(string.clone(), 2, string.clone());
        let str_ternary_sig = Sig::func(
            vec![string.clone(), string.clone(), string.clone()],
            string.clone(),
        );
        let str_unary_pred = Sig::func(vec![string.clone()], bool.clone());
        let str_binary_more_pred = Sig::VarLenFunc(string.clone(), 2, bool.clone());
        let str_binary_pred = Sig::func(vec![string.clone(), string.clone()], bool.clone());
        let replace_sig = Sig::func(
            vec![string.clone(), reglan.clone(), string.clone()],
            string.clone(),
        );
        let re_unary_sig = Sig::func(vec![reglan.clone()], reglan.clone());
        let re_binary_sig = Sig::VarLenFunc(reglan.clone(), 2, reglan.clone());

        let char = self.allocate_symbol(CHAR);

        let str_pp = self.allocate_symbol(STR_CONCAT);
        let str_len = self.allocate_symbol(STR_LEN);
        let str_lt = self.allocate_symbol(STR_LT);
        let str_to_re = self.allocate_symbol(STR_TO_RE);
        let str_in_re = self.allocate_symbol(STR_IN_RE);
        let re_none = self.allocate_symbol(RE_NONE);
        let re_all = self.allocate_symbol(RE_ALL);
        let re_allchar = self.allocate_symbol(RE_ALLCHAR);
        let re_pp = self.allocate_symbol(RE_CONCAT);
        let re_union = self.allocate_symbol(RE_UNION);
        let re_inter = self.allocate_symbol(RE_INTER);
        let re_star = self.allocate_symbol(RE_STAR);

        // additional functions
        let str_le = self.allocate_symbol(STR_LE);
        let str_at = self.allocate_symbol(STR_AT);
        let str_substr = self.allocate_symbol(STR_SUBSTR);
        let str_prefixof = self.allocate_symbol(STR_PREFIXOF);
        let str_suffixof = self.allocate_symbol(STR_SUFFIXOF);
        let str_contains = self.allocate_symbol(STR_CONTAINS);
        let str_indexof = self.allocate_symbol(STR_INDEXOF);
        let str_replace = self.allocate_symbol(STR_REPLACE);
        let str_replace_all = self.allocate_symbol(STR_REPLACE_ALL);
        let str_replace_re = self.allocate_symbol(STR_REPLACE_RE);
        let str_replace_re_all = self.allocate_symbol(STR_REPLACE_RE_ALL);
        let re_comp = self.allocate_symbol(RE_COMP);
        let re_diff = self.allocate_symbol(RE_DIFF);
        let re_p = self.allocate_symbol(RE_ADD);
        let re_opt = self.allocate_symbol(RE_OPT);
        let re_range = self.allocate_symbol(RE_RANGE);
        let re_hat = self.allocate_symbol(RE_POWER);
        let re_loop = self.allocate_symbol(RE_LOOP);

        let str_is_digit = self.allocate_symbol(STR_IS_DIGIT);
        let str_to_code = self.allocate_symbol(STR_TO_CODE);
        let str_from_code = self.allocate_symbol(STR_FROM_CODE);
        let str_to_int = self.allocate_symbol(STR_TO_INT);
        let str_from_int = self.allocate_symbol(STR_FROM_INT);

        let default_symbol_table = HashMap::from([
            builtin(
                char,
                Self::unless_atslib(|| {
                    Sig::ParFunc(vec![SigIndex::CodePoint], vec![], vec![], string.clone())
                }),
            ),
            builtin(str_pp, str_binary_sig.clone()),
            builtin(str_len, str_unary_sig),
            builtin(str_lt, str_binary_more_pred.clone()),
            builtin(str_to_re, Sig::func(vec![string.clone()], reglan.clone())),
            builtin(
                str_in_re,
                Sig::func(vec![string.clone(), reglan.clone()], bool.clone()),
            ),
            builtin(re_none, Sig::sort(reglan.clone())),
            builtin(re_all, Sig::sort(reglan.clone())),
            builtin(re_allchar, Sig::sort(reglan.clone())),
            builtin(re_pp, re_binary_sig.clone()),
            builtin(re_union, re_binary_sig.clone()),
            builtin(re_inter, re_binary_sig.clone()),
            builtin(re_star, re_unary_sig.clone()),
            builtin(str_le, str_binary_more_pred.clone()),
            builtin(
                str_at,
                Sig::func(vec![string.clone(), int.clone()], string.clone()),
            ),
            builtin(
                str_substr,
                Sig::func(
                    vec![string.clone(), int.clone(), int.clone()],
                    string.clone(),
                ),
            ),
            builtin(str_prefixof, str_binary_pred.clone()),
            builtin(str_suffixof, str_binary_pred.clone()),
            builtin(str_contains, str_binary_pred.clone()),
            builtin(
                str_indexof,
                Sig::func(
                    vec![string.clone(), string.clone(), int.clone()],
                    int.clone(),
                ),
            ),
            builtin(str_replace, str_ternary_sig.clone()),
            builtin(
                str_replace_all,
                Self::unless_atslib(|| str_ternary_sig.clone()),
            ),
            builtin(str_replace_re, Self::unless_atslib(|| replace_sig.clone())),
            builtin(
                str_replace_re_all,
                Self::unless_atslib(|| replace_sig.clone()),
            ),
            builtin(re_comp, Sig::func(vec![reglan.clone()], reglan.clone())),
            builtin(re_diff, re_binary_sig.clone()),
            builtin(re_p, re_unary_sig.clone()),
            builtin(re_opt, re_unary_sig.clone()),
            builtin(
                re_range,
                Sig::func(vec![string.clone(), string.clone()], reglan.clone()),
            ),
            builtin(
                re_hat,
                Sig::ParFunc(
                    vec![SigIndex::Numeral],
                    vec![],
                    vec![reglan.clone()],
                    reglan.clone(),
                ),
            ),
            builtin(
                re_loop,
                Sig::ParFunc(
                    vec![SigIndex::Numeral, SigIndex::Numeral],
                    vec![],
                    vec![reglan.clone()],
                    reglan.clone(),
                ),
            ),
            builtin(str_is_digit, Self::unless_atslib(|| str_unary_pred.clone())),
            builtin(
                str_to_code,
                Self::unless_atslib(|| Sig::func(vec![string.clone()], int.clone())),
            ),
            builtin(
                str_from_code,
                Self::unless_atslib(|| Sig::func(vec![int.clone()], string.clone())),
            ),
            builtin(str_to_int, Sig::func(vec![string.clone()], int.clone())),
            builtin(str_from_int, Sig::func(vec![int.clone()], string.clone())),
        ]);
        self.touch_symbol_table();
        self.stack
            .builtins_mut()
            .symbol_table
            .extend(default_symbol_table);
    }

    fn extend_theory_array_ex(&mut self) {
        let array = self.allocate_symbol(ARRAY);
        self.stack
            .builtins_mut()
            .sorts
            .insert(array, SortDef::Opaque(2));

        let x = self.allocate_symbol("X");
        let y = self.allocate_symbol("Y");
        let vars = vec![x.clone(), y.clone()];
        let sort_x = self.arena.sort_var(x);
        let sort_y = self.arena.sort_var(y);
        let array_xy = self.array_sort(sort_x.clone(), sort_y.clone());
        #[cfg(feature = "const-array")]
        let vars_const = vars.clone();

        let select = self.allocate_symbol(SELECT);
        let store = self.allocate_symbol(STORE);

        #[allow(unused_mut)]
        let mut default_symbol_table = HashMap::from([
            builtin(
                select,
                Sig::ParFunc(
                    vec![],
                    vars.clone(),
                    vec![array_xy.clone(), sort_x.clone()],
                    sort_y.clone(),
                ),
            ),
            builtin(
                store,
                Sig::ParFunc(
                    vec![],
                    vars,
                    vec![array_xy.clone(), sort_x, sort_y.clone()],
                    array_xy.clone(),
                ),
            ),
        ]);
        // `((as const (Array X Y)) v)`, the array mapping every index to `v`: z3's and cvc5's, but
        // not ArraysEx's, so only with the `const-array` feature
        #[cfg(feature = "const-array")]
        {
            let const_ = self.allocate_symbol(CONST);
            let (k, v) = builtin(
                const_,
                Sig::ParFunc(vec![], vars_const, vec![sort_y], array_xy),
            );
            default_symbol_table.insert(k, v);
        }
        self.touch_symbol_table();
        self.stack
            .builtins_mut()
            .symbol_table
            .extend(default_symbol_table);
    }

    /// c.f. <https://smt-lib.org/logics-all.shtml#QF_BV> and <https://smt-lib.org/theories-FixedSizeBitVectors.shtml>
    fn extend_theory_bitvectors(&mut self) {
        let int = self.int_sort();
        let bool = self.bool_sort();
        let bv1 = self.bv_sort(UBig::from(1u8));

        let concat = self.allocate_symbol(BV_CONCAT);
        let extract = self.allocate_symbol(BV_EXTRACT);
        let bvnot = self.allocate_symbol(BV_NOT);
        let bvneg = self.allocate_symbol(BV_NEG);
        let bvand = self.allocate_symbol(BV_AND);
        let bvor = self.allocate_symbol(BV_OR);
        let bvadd = self.allocate_symbol(BV_ADD);
        let bvmul = self.allocate_symbol(BV_MUL);
        let bvudiv = self.allocate_symbol(BV_UDIV);
        let bvurem = self.allocate_symbol(BV_UREM);
        let bvshl = self.allocate_symbol(BV_SHL);
        let bvlshr = self.allocate_symbol(BV_LSHR);
        let bvult = self.allocate_symbol(BV_ULT);
        let bvnego = self.allocate_symbol(BV_NEGO);
        let bvuaddo = self.allocate_symbol(BV_UADDO);
        let bvsaddo = self.allocate_symbol(BV_SADDO);
        let bvumulo = self.allocate_symbol(BV_UMULO);
        let bvsmulo = self.allocate_symbol(BV_SMULO);

        let ubv_to_int = self.allocate_symbol(UBV_TO_INT);
        let sbv_to_int = self.allocate_symbol(SBV_TO_INT);
        let bv2nat = self.allocate_symbol(BV2NAT);
        let bv2int = self.allocate_symbol(BV2INT);
        let int_to_bv = self.allocate_symbol(INT_TO_BV);
        let nat2bv = self.allocate_symbol(NAT2BV);
        let int2bv = self.allocate_symbol(INT2BV);

        let bvnand = self.allocate_symbol(BV_NAND);
        let bvnor = self.allocate_symbol(BV_NOR);
        let bvxor = self.allocate_symbol(BV_XOR);
        let bvxnor = self.allocate_symbol(BV_XNOR);
        let bvcomp = self.allocate_symbol(BV_COMP);
        let bvsub = self.allocate_symbol(BV_SUB);
        let bvsdiv = self.allocate_symbol(BV_SDIV);
        let bvsrem = self.allocate_symbol(BV_SREM);
        let bvsmod = self.allocate_symbol(BV_SMOD);
        let bvashr = self.allocate_symbol(BV_ASHR);
        let bvusubo = self.allocate_symbol(BV_USUBO);
        let bvssubo = self.allocate_symbol(BV_SSUBO);
        let bvsdivo = self.allocate_symbol(BV_SDIVO);

        let repeat = self.allocate_symbol(BV_REPEAT);
        let zero_extend = self.allocate_symbol(BV_ZERO_EXTEND);
        let sign_extend = self.allocate_symbol(BV_SIGN_EXTEND);
        let rotate_left = self.allocate_symbol(BV_ROTATE_LEFT);
        let rotate_right = self.allocate_symbol(BV_ROTATE_RIGHT);

        let bvule = self.allocate_symbol(BV_ULE);
        let bvugt = self.allocate_symbol(BV_UGT);
        let bvuge = self.allocate_symbol(BV_UGE);
        let bvslt = self.allocate_symbol(BV_SLT);
        let bvsle = self.allocate_symbol(BV_SLE);
        let bvsgt = self.allocate_symbol(BV_SGT);
        let bvsge = self.allocate_symbol(BV_SGE);

        let opt1_sig = Sig::BvFunc(0, 1, false, vec![BvInSort::BitVec(0)], BvOutSort::bv_var(0));
        let opt2_sig = Sig::BvFunc(
            0,
            1,
            false,
            vec![BvInSort::BitVec(0), BvInSort::BitVec(0)],
            BvOutSort::bv_var(0),
        );
        let opt2_sig_lassoc = Sig::BvVarLenFunc(1, BvInSort::BitVec(0), 2, BvOutSort::bv_var(0));
        let un_pred_sig = Sig::BvFunc(
            0,
            1,
            false,
            vec![BvInSort::BitVec(0)],
            BvOutSort::Sort(bool.clone()),
        );
        let bin_pred_sig = Sig::BvFunc(
            0,
            1,
            false,
            vec![BvInSort::BitVec(0), BvInSort::BitVec(0)],
            BvOutSort::Sort(bool.clone()),
        );
        let to_int_sig = Sig::BvFunc(
            0,
            1,
            false,
            vec![BvInSort::BitVec(0)],
            BvOutSort::Sort(int.clone()),
        );
        let to_bv_sig = Sig::BvFunc(
            1,
            0,
            false,
            vec![BvInSort::Sort(int.clone())],
            BvOutSort::bv_var(0),
        );
        let extend_sig = Sig::BvFunc(
            1,
            1,
            false,
            vec![BvInSort::BitVec(1)],
            BvOutSort::BitVec(BvLenExpr::var(0) + BvLenExpr::var(1)),
        );
        let rotate_sig = Sig::BvFunc(
            1,
            1,
            false,
            vec![BvInSort::BitVec(1)],
            BvOutSort::BitVec(BvLenExpr::var(1)),
        );

        let default_symbol_table = HashMap::from([
            builtin(concat, Sig::BvConcat),
            builtin(
                extract,
                Sig::BvFunc(
                    2,
                    1,
                    true,
                    vec![BvInSort::BitVec(2)],
                    BvOutSort::BitVec(BvLenExpr::var(0) + BvLenExpr::fixed(1) - BvLenExpr::var(1)),
                ),
            ),
            builtin(bvnot, opt1_sig.clone()),
            builtin(bvneg, opt1_sig.clone()),
            // the spec only explicitly mention left associativity for the next five
            builtin(bvand, opt2_sig_lassoc.clone()),
            builtin(bvor, opt2_sig_lassoc.clone()),
            builtin(bvadd, opt2_sig_lassoc.clone()),
            builtin(bvmul, opt2_sig_lassoc.clone()),
            builtin(bvxor, Self::unless_atslib(|| opt2_sig_lassoc.clone())),
            builtin(bvudiv, opt2_sig.clone()),
            builtin(bvurem, opt2_sig.clone()),
            builtin(bvshl, opt2_sig.clone()),
            builtin(bvlshr, opt2_sig.clone()),
            builtin(bvult, bin_pred_sig.clone()),
            builtin(bvnego, un_pred_sig.clone()),
            builtin(bvuaddo, bin_pred_sig.clone()),
            builtin(bvsaddo, bin_pred_sig.clone()),
            builtin(bvumulo, bin_pred_sig.clone()),
            builtin(bvsmulo, bin_pred_sig.clone()),
            builtin(bvnand, Self::unless_atslib(|| opt2_sig.clone())),
            builtin(bvnor, Self::unless_atslib(|| opt2_sig.clone())),
            builtin(bvxnor, Self::unless_atslib(|| opt2_sig.clone())),
            builtin(
                bvcomp,
                Self::unless_atslib(|| {
                    Sig::BvFunc(
                        0,
                        1,
                        false,
                        vec![BvInSort::BitVec(0), BvInSort::BitVec(0)],
                        BvOutSort::Sort(bv1),
                    )
                }),
            ),
            builtin(bvsub, opt2_sig.clone()),
            builtin(bvsdiv, opt2_sig.clone()),
            builtin(bvsrem, opt2_sig.clone()),
            builtin(bvsmod, opt2_sig.clone()),
            builtin(bvashr, Self::unless_atslib(|| opt2_sig.clone())),
            builtin(bvusubo, Self::unless_atslib(|| bin_pred_sig.clone())),
            builtin(bvssubo, bin_pred_sig.clone()),
            builtin(bvsdivo, Self::unless_atslib(|| bin_pred_sig.clone())),
            builtin(
                repeat,
                Self::unless_atslib(|| {
                    Sig::BvFunc(
                        1,
                        1,
                        false,
                        vec![BvInSort::BitVec(1)],
                        BvOutSort::BitVec(BvLenExpr::var(0) * BvLenExpr::var(1)),
                    )
                }),
            ),
            builtin(zero_extend, extend_sig.clone()),
            builtin(sign_extend, Self::unless_atslib(|| extend_sig.clone())),
            builtin(rotate_left, Self::unless_atslib(|| rotate_sig.clone())),
            builtin(rotate_right, Self::unless_atslib(|| rotate_sig.clone())),
            builtin(bvule, bin_pred_sig.clone()),
            builtin(bvugt, bin_pred_sig.clone()),
            builtin(bvuge, bin_pred_sig.clone()),
            builtin(bvslt, bin_pred_sig.clone()),
            builtin(bvsle, bin_pred_sig.clone()),
            builtin(bvsgt, bin_pred_sig.clone()),
            builtin(bvsge, bin_pred_sig.clone()),
        ]);
        self.touch_symbol_table();
        self.stack
            .builtins_mut()
            .symbol_table
            .extend(default_symbol_table);

        if self.get_theories().iter().any(|t| t.has_int()) {
            let mut more_symbols = HashMap::from([
                builtin(ubv_to_int, to_int_sig.clone()),
                builtin(sbv_to_int, to_int_sig.clone()),
                builtin(bv2int, Self::unless_atslib(|| to_int_sig.clone())),
                builtin(int_to_bv, to_bv_sig.clone()),
            ]);
            // z3's names, only with `z3-bv-funs`; ATSLIB reserves them regardless
            for (name, sig) in [
                (bv2nat, to_int_sig.clone()),
                (nat2bv, to_bv_sig.clone()),
                (int2bv, to_bv_sig.clone()),
            ] {
                if cfg!(feature = "z3-bv-funs") {
                    let (k, v) = builtin(name, Self::unless_atslib(|| sig));
                    more_symbols.insert(k, v);
                } else if !D::ALL_OPERATORS {
                    let (k, v) = builtin(name, Sig::Rejected);
                    more_symbols.insert(k, v);
                }
            }

            self.touch_symbol_table();
            self.stack.builtins_mut().symbol_table.extend(more_symbols);
        }
    }

    #[cfg(feature = "finite-set")]
    fn extend_theory_finite_sets(&mut self) {
        let int = self.int_sort();
        let bool = self.bool_sort();
        let set_sym = self.allocate_symbol(SET);
        self.stack
            .builtins_mut()
            .sorts
            .insert(set_sym, SortDef::Opaque(1));

        let x = self.allocate_symbol("X");
        let vars = vec![x.clone()];
        let sort_x = self.arena.sort_var(x);
        let set_x = self.fset_sort(sort_x.clone());

        let union = self.allocate_symbol(SET_UNION);
        let inter = self.allocate_symbol(SET_INTER);
        let minus = self.allocate_symbol(SET_MINUS);
        let member = self.allocate_symbol(SET_MEMBER);
        let subset = self.allocate_symbol(SET_SUBSET);
        let empty = self.allocate_symbol(SET_EMPTY);
        let singleton = self.allocate_symbol(SET_SINGLETON);
        let card = self.allocate_symbol(SET_CARD);
        let complement = self.allocate_symbol(SET_COMPLEMENT);
        let universe = self.allocate_symbol(SET_UNIVERSE);

        // (Set X) × (Set X) → (Set X)
        let bin_set_sig = Sig::ParFunc(
            vec![],
            vars.clone(),
            vec![set_x.clone(), set_x.clone()],
            set_x.clone(),
        );
        // (Set X) → (Set X)
        let un_set_sig = Sig::ParFunc(vec![], vars.clone(), vec![set_x.clone()], set_x.clone());
        // X × (Set X) → Bool
        let member_sig = Sig::ParFunc(
            vec![],
            vars.clone(),
            vec![sort_x.clone(), set_x.clone()],
            bool.clone(),
        );
        // (Set X) × (Set X) → Bool
        let subset_sig = Sig::ParFunc(
            vec![],
            vars.clone(),
            vec![set_x.clone(), set_x.clone()],
            bool.clone(),
        );
        // → (Set X)
        let const_set_sig = Sig::ParFunc(vec![], vars.clone(), vec![], set_x.clone());
        // X → (Set X)
        let singleton_sig = Sig::ParFunc(vec![], vars.clone(), vec![sort_x.clone()], set_x.clone());
        // (Set X) → Int
        let card_sig = Sig::ParFunc(vec![], vars.clone(), vec![set_x.clone()], int.clone());
        let mut default_symbol_table = HashMap::from([
            builtin(union, bin_set_sig.clone()),
            builtin(inter, bin_set_sig.clone()),
            builtin(member, member_sig),
            builtin(subset, subset_sig),
            builtin(empty, const_set_sig.clone()),
            builtin(singleton, singleton_sig),
        ]);
        // ATSLIB's finite sets have the six operations above, and not these: they are left out,
        // rather than reserved, as nothing standard declares them (#182)
        if D::ALL_OPERATORS {
            default_symbol_table.extend([
                builtin(minus, bin_set_sig),
                builtin(complement, un_set_sig),
                builtin(universe, const_set_sig),
                builtin(card, card_sig),
            ]);
        }
        self.touch_symbol_table();
        self.stack
            .builtins_mut()
            .symbol_table
            .extend(default_symbol_table);
    }

    pub fn check_logic(&self) -> Result<(), String> {
        if self.meta.logic.is_none() {
            Err("logic is not set".into())
        } else {
            Ok(())
        }
    }

    pub fn check_support_theory(&self, theory: Theory) -> Result<(), String> {
        if self.get_theories().contains(&theory) {
            Ok(())
        } else {
            Err(format!(
                "TC: the current logic does not support the theory of {theory}!"
            ))
        }
    }

    /// set the current theory; error if current theory has been set
    pub fn set_ctx_logic(&mut self, s: &str) -> Result<&mut Self, String> {
        match &self.meta.logic {
            None if D::ONLY_LOGIC.is_some_and(|only| s != only) => Err(format!(
                "Logic {s} is not supported; ATSLIB only supports {ATSLIB_LOGIC}"
            )),
            None => match LOGICS.get(s) {
                None => Err(format!("Theory {} not defined", s)),
                Some(ts) => {
                    self.meta.logic = Some(s.to_string());
                    self.meta.theories = ts;
                    for t in ts {
                        match t {
                            Theory::Quantifiers => {}
                            Theory::Ints => self.extend_theory_ints(),
                            Theory::Reals => self.extend_theory_reals(),
                            Theory::RealInts => self.extend_theory_real_ints(),
                            Theory::Strings => self.extend_theory_strings(),
                            Theory::ArrayEx => self.extend_theory_array_ex(),
                            Theory::Bitvectors => self.extend_theory_bitvectors(),
                            Theory::Datatypes => {}
                            #[cfg(feature = "finite-set")]
                            Theory::FiniteSets => self.extend_theory_finite_sets(),
                        }
                    }
                    Ok(self)
                }
            },
            Some(l) => Err(format!("Current logic has been set to {}", l)),
        }
    }

    /// make sure logic is set; if not, set it to ALL
    pub fn ensure_logic(&mut self) {
        if self.meta.logic.is_none() {
            self.set_ctx_logic("ALL").unwrap();
        }
    }
}

#[cfg(test)]
mod arity {
    use crate::ast::ctx::{ALL_LOGICS, AtsLib, Context, Dialect, Sig, SmtLib};
    use crate::traits::Contains;

    /// The fewest arguments a variadic signature admits, if it is variadic.
    fn variadic_minimum(sig: &Sig) -> Option<usize> {
        match sig {
            Sig::VarLenFunc(_, n, _) | Sig::BvVarLenFunc(_, _, n, _) => Some(*n),
            // checked in `typed_app_sig`, which asks for two arguments at least
            Sig::BvConcat => Some(2),
            Sig::ParFunc(..) | Sig::BvFunc(..) | Sig::Rejected => None,
        }
    }

    /// Every variadic theory operator a logic installs takes two arguments at least (#168):
    /// `:left-assoc`, `:right-assoc`, `:chainable` and `:pairwise` alike. The one exception is `-`,
    /// whose one-argument form is negation. `and` and `or`, which take one argument up, are no
    /// theory symbols but core syntax, checked by the parser.
    fn check<D: Dialect>(logic: &str) {
        let mut context = Context::<D>::new_dialect();
        context.set_ctx_logic(logic).unwrap();
        let mut variadic = 0;
        for (name, sigs) in context.stack.symbols() {
            for (sig, _) in sigs {
                let Some(min) = variadic_minimum(sig) else {
                    continue;
                };
                variadic += 1;
                let least = if name.inner() == "-" { 1 } else { 2 };
                assert_eq!(
                    min,
                    least,
                    "{logic}: {} takes {min} argument(s) up",
                    name.inner()
                );
            }
        }
        assert!(
            logic != "ALL" || variadic > 0,
            "{logic}: no variadic operator was checked"
        );
    }

    #[test]
    fn variadic_theory_operators_take_two_arguments() {
        for logic in ALL_LOGICS.iter() {
            check::<SmtLib>(logic);
        }
        check::<AtsLib>("ALL");
    }
}
