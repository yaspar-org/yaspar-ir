// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! What the cvc5 1.3.x and 1.4.x translators share.

use std::fmt::Write;

/// The largest code point of cvc5's strings, as of the Unicode Strings theory: planes 0 to 2.
const MAX_STRING_CODE: u32 = 0x2FFFF;

/// A string constant's characters as the text that `mk_string(.., true)` reads back as them.
///
/// A [`Constant::String`](crate::ast::alg::Constant::String) holds its characters as they are,
/// but cvc5 reads its text one byte at a time and takes only printable ASCII, `' '` to `'~'`, as
/// itself: it refuses anything else, e.g. a tab or a byte of `é`'s UTF-8 ("Illegal string
/// character"). So every other character becomes a `\u{X}` escape, which cvc5 decodes. So does `\`,
/// so that no `\u{…}` in the text is decoded: in SMT-LIB, `"\u{e9}"` is six characters. A character
/// beyond U+2FFFF, where cvc5's alphabet ends, is an error.
pub(crate) fn string_literal(s: &str) -> Result<String, String> {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        let cp = u32::from(c);
        if (' '..='~').contains(&c) && c != '\\' {
            out.push(c);
        } else if cp > MAX_STRING_CODE {
            return Err(format!(
                "string character U+{cp:X} is beyond the largest code point of cvc5's strings, U+2FFFF"
            ));
        } else {
            write!(out, "\\u{{{cp:x}}}").unwrap();
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::string_literal;

    #[test]
    fn only_printable_ascii_but_backslash_stays_as_it_is() {
        assert_eq!(string_literal("a \"~").unwrap(), "a \"~");
        assert_eq!(string_literal("a\tb").unwrap(), "a\\u{9}b");
        assert_eq!(string_literal("é\u{7f}").unwrap(), "\\u{e9}\\u{7f}");
        assert_eq!(string_literal("\u{1F600}").unwrap(), "\\u{1f600}");
        assert_eq!(string_literal("\\u{e9}").unwrap(), "\\u{5c}u{e9}");
        assert_eq!(string_literal("\u{2FFFF}").unwrap(), "\\u{2ffff}");
        assert!(string_literal("\u{30000}").is_err());
    }
}
