//! Integer literal spellings for Rust sidecars. Suffixes fix a native type;
//! unsuffixed magnitudes remain specification integers for contextual typing.
use super::*;
use crate::kernel::{constant_i64, constant_u32, constant_u64};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum IntegerSuffix {
    I8,
    I16,
    I32,
    I64,
    Isize,
    U8,
    U16,
    U32,
    U64,
    Usize,
}

impl IntegerSuffix {
    fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "isize" => Self::Isize,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" => Self::U64,
            "usize" => Self::Usize,
            _ => return None,
        })
    }

    fn name(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::Isize => "isize",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::Usize => "usize",
        }
    }

    /// The suffix of the fixed-width integer type `interface_type`; plain `char`
    /// takes the byte type of its signedness.
    pub(super) fn of_c_type(interface_type: InterfaceType) -> Option<Self> {
        use crate::languages::c::syntax::PlainChar;
        Some(match interface_type {
            InterfaceType::Int8 | InterfaceType::Char(PlainChar::Signed) => Self::I8,
            InterfaceType::Int16 => Self::I16,
            InterfaceType::Int32 => Self::I32,
            InterfaceType::Int64(_) => Self::I64,
            InterfaceType::UInt8 | InterfaceType::Char(PlainChar::Unsigned) => Self::U8,
            InterfaceType::UInt16 => Self::U16,
            InterfaceType::UInt32 => Self::U32,
            InterfaceType::UInt64(_) => Self::U64,
            _ => return None,
        })
    }

    /// The least and greatest values of the type.
    pub(super) fn range(self) -> (i128, i128) {
        let format = self.machine_type().format();
        let width = format.bits();
        if format.is_signed() {
            (-(1i128 << (width - 1)), (1i128 << (width - 1)) - 1)
        } else {
            (0, (1i128 << width) - 1)
        }
    }

    fn machine_type(self) -> crate::kernel::MachineIntegerType {
        use crate::kernel::MachineIntegerType as M;
        match self {
            Self::I8 => M::Int8,
            Self::I16 => M::Int16,
            Self::I32 => M::Int32,
            Self::I64 | Self::Isize => M::Int64,
            Self::U8 => M::UInt8,
            Self::U16 => M::UInt16,
            Self::U32 => M::UInt32,
            Self::U64 | Self::Usize => M::UInt64,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct IntegerLiteral {
    pub(super) digits: String,
    pub(super) suffix: Option<IntegerSuffix>,
}

impl IntegerLiteral {
    pub(super) fn parse(spelling: &str) -> Result<Self, String> {
        let (radix, digits) = if let Some(digits) = spelling.strip_prefix("0x") {
            (16, digits)
        } else if let Some(digits) = spelling.strip_prefix("0o") {
            (8, digits)
        } else if let Some(digits) = spelling.strip_prefix("0b") {
            (2, digits)
        } else {
            (10, spelling)
        };
        let end = digits
            .find(|ch: char| {
                !(ch == '_'
                    || if radix == 16 {
                        ch.is_ascii_hexdigit()
                    } else {
                        ch.is_ascii_digit()
                    })
            })
            .unwrap_or(digits.len());
        let suffix = &digits[end..];
        let suffix = if suffix.is_empty() {
            None
        } else {
            Some(IntegerSuffix::parse(suffix).ok_or_else(|| {
                format!("unsupported integer literal suffix `{suffix}` in `{spelling}`")
            })?)
        };
        let digits = digits[..end].replace('_', "");
        if digits.is_empty() || !digits.chars().all(|ch| ch.is_digit(radix)) {
            return Err(format!("invalid base-{radix} integer literal `{spelling}`"));
        }
        let digits = if radix == 10 {
            let trimmed = digits.trim_start_matches('0');
            if trimmed.is_empty() {
                "0".into()
            } else {
                trimmed.into()
            }
        } else {
            // No machine-width truncation: unsuffixed literals can also denote
            // arbitrary-precision specification integers.
            num_bigint::BigUint::parse_bytes(digits.as_bytes(), radix)
                .expect("validated radix digits")
                .to_str_radix(10)
        };
        Ok(Self { digits, suffix })
    }

    pub(super) fn describe(&self) -> String {
        format!(
            "integer literal `{}{}`",
            self.digits,
            self.suffix.map_or("", IntegerSuffix::name)
        )
    }

    pub(super) fn checked_constant(
        &self,
        negative: bool,
    ) -> Result<crate::kernel::MachineIntegerConstant, String> {
        let suffix = self.suffix.expect("typed literal");
        let format = suffix.machine_type().format();
        let (signed, width) = (format.is_signed(), format.bits());
        if negative && !signed {
            return Err(format!(
                "cannot negate a `{}` integer literal",
                suffix.name()
            ));
        }
        let limit = if signed {
            (1u64 << (width - 1)) - u64::from(!negative)
        } else {
            u64::MAX >> (64 - width)
        };
        let value = self
            .digits
            .parse::<u64>()
            .ok()
            .filter(|value| *value <= limit)
            .ok_or_else(|| {
                format!(
                    "{}{} is out of range for `{}` (maximum magnitude {limit})",
                    if negative { "-" } else { "" },
                    self.digits,
                    suffix.name()
                )
            })?;
        let bits = if negative {
            0u64.wrapping_sub(value)
        } else {
            value
        };
        Ok(crate::kernel::MachineIntegerConstant::from_term_bits(
            format,
            u128::from(bits) & format.mask(),
        ))
    }

    pub(super) fn contract_expression(&self, negative: bool) -> Result<SyntaxTerm, String> {
        if self.suffix.is_some() {
            return Ok(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::checked_integer_literal(
                    self.checked_constant(negative)?,
                ),
            ));
        }
        let expression = SyntaxTerm::IntegerLiteral(self.digits.clone());
        Ok(if negative {
            SyntaxTerm::Negate(Box::new(expression))
        } else {
            expression
        })
    }

    pub(super) fn program_expression(&self, negative: bool) -> Result<CExpression, String> {
        let value = if self.suffix.is_some() {
            let constant = self.checked_constant(negative)?;
            let format = crate::kernel::MachineIntegerType::of_format(constant.format());
            if format == crate::kernel::MachineIntegerType::UInt64 {
                return Ok(CExpression::UInt64Literal(constant_u64(constant.bits())));
            }
            format
                .constant_value(constant)
                .expect("checked literal at its own format")
        } else {
            let magnitude = self
                .digits
                .parse::<u64>()
                .map_err(|_| "integer literal does not fit a native integer".to_string())?;
            if negative {
                if magnitude <= 1 << 31 {
                    ProgramValue::Int32(OldMachineTerm::constant(
                        0u32.wrapping_sub(magnitude as u32),
                    ))
                } else if magnitude <= 1 << 63 {
                    ProgramValue::Int64(OldMachineTerm::int64_constant(
                        0u64.wrapping_sub(magnitude) as i64,
                    ))
                } else {
                    return Err("negative integer literal does not fit i64".into());
                }
            } else if magnitude <= i32::MAX as u64 {
                ProgramValue::Int32(OldMachineTerm::constant(magnitude as u32))
            } else if magnitude <= i64::MAX as u64 {
                ProgramValue::Int64(OldMachineTerm::int64_constant(magnitude as i64))
            } else {
                return Ok(CExpression::UInt64Literal(magnitude));
            }
        };
        // A narrow value's constant is native; its literal reads its value.
        let value = match &value {
            ProgramValue::Int8(term)
            | ProgramValue::UInt8(term)
            | ProgramValue::Int16(term)
            | ProgramValue::UInt16(term) => {
                let ty = crate::kernel::MachineIntegerType::from_program_type(value.program_type())
                    .expect("a narrow integer type");
                let word = ty
                    .constant_from_term(term)
                    .and_then(crate::kernel::MachineIntegerConstant::to_i128)
                    .expect("literal constants") as i32 as u32;
                match value {
                    ProgramValue::Int8(_) => ProgramValue::Int8(OldMachineTerm::constant(word)),
                    ProgramValue::UInt8(_) => ProgramValue::UInt8(OldMachineTerm::constant(word)),
                    ProgramValue::Int16(_) => ProgramValue::Int16(OldMachineTerm::constant(word)),
                    _ => ProgramValue::UInt16(OldMachineTerm::constant(word)),
                }
            }
            _ => value,
        };
        Ok(match value {
            ProgramValue::Int32(literal_word)
                if let Some(bits) = literal_word.written_word32_bits() =>
            {
                CExpression::Int32Literal(constant_u32(bits))
            }
            ProgramValue::UInt8(literal_word)
                if let Some(bits) = literal_word.written_word32_bits() =>
            {
                CExpression::UInt8Literal(constant_u32(bits) as u8)
            }
            ProgramValue::UInt32(literal_word)
                if let Some(bits) = literal_word.written_word32_bits() =>
            {
                CExpression::UInt32Literal(constant_u32(bits))
            }
            ProgramValue::Int64(literal_word)
                if let Some((crate::kernel::MachineIntegerType::Int64, value)) =
                    literal_word.written_literal_bits() =>
            {
                CExpression::Int64Literal(constant_i64(value))
            }
            ProgramValue::Int8(ref word)
            | ProgramValue::Int16(ref word)
            | ProgramValue::UInt16(ref word)
                if let Some(bits) =
                    crate::kernel::MachineOperandView::from(word).written_word32() =>
            {
                CExpression::Cast {
                    interface_type: match value {
                        ProgramValue::Int8(_) => InterfaceType::Int8,
                        ProgramValue::Int16(_) => InterfaceType::Int16,
                        _ => InterfaceType::UInt16,
                    },
                    expression: Box::new(CExpression::Int32Literal(bits)),
                    struct_name: None,
                    struct_size: None,
                    pointee_volatile: false,
                    pointee_constant: false,
                    explicit_qualification: false,
                }
            }
            _ => unreachable!("literal constants"),
        })
    }
}

/// Normalize the old explicit suffixes too, so Rust has one range-checking
/// path regardless of whether a spelling was already supported by C sidecars.
pub(super) fn normalize_tokens(tokens: &mut [Token]) {
    for token in tokens {
        let (value, suffix) = match token {
            Token::UInt8Number(value) => (u64::from(*value), IntegerSuffix::U8),
            Token::UInt32Number(value) => (u64::from(*value), IntegerSuffix::U32),
            Token::UInt64Number(value) => (*value, IntegerSuffix::U64),
            Token::Int64Number(value) => (*value as u64, IntegerSuffix::I64),
            Token::Int64MinimumMagnitude => (1 << 63, IntegerSuffix::I64),
            _ => continue,
        };
        *token = Token::RustInteger(std::sync::Arc::new(IntegerLiteral {
            digits: value.to_string(),
            suffix: Some(suffix),
        }));
    }
}

impl Parser {
    /// Rust permits parentheses between unary minus and a minimum literal,
    /// but not an intervening operation that would first evaluate it positive.
    pub(super) fn negated_rust_literal(&self) -> Option<(std::sync::Arc<IntegerLiteral>, usize)> {
        let mut index = self.position + 1;
        let mut parentheses = 0;
        while self.tokens.get(index) == Some(&Token::LParen) {
            parentheses += 1;
            index += 1;
        }
        let Token::RustInteger(literal) = self.tokens.get(index)? else {
            return None;
        };
        index += 1;
        for _ in 0..parentheses {
            if self.tokens.get(index) != Some(&Token::RParen) {
                return None;
            }
            index += 1;
        }
        Some((literal.clone(), index))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_integer_literals_keep_native_fragment_and_selector_widths() {
        let parser = |expression: &str| {
            Parser::new(&format!("{expression}; verifying \"literals.rs\";")).unwrap()
        };
        assert_eq!(
            parser("-0x8000_0000i64").parse_ensure_expression().unwrap(),
            CExpression::Int64Literal(-2147483648)
        );
        assert_eq!(
            parser("-(0x8000_0000i32)")
                .parse_ensure_expression()
                .unwrap(),
            CExpression::Int32Literal(i32::MIN as u32)
        );
        for (source, format, bits) in [
            (
                "0xff_ffu16",
                crate::kernel::MachineIntegerType::UInt16,
                65535,
            ),
            ("-0x80i8", crate::kernel::MachineIntegerType::Int8, 128),
            ("0x10usize", crate::kernel::MachineIntegerType::UInt64, 16),
        ] {
            let SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) =
                parser(source).parse_contract_expression().unwrap()
            else {
                panic!("typed literal: {source}")
            };
            let root = value.root().expect("literal producer");
            assert_eq!(
                crate::kernel::MachineOperandView::Shared(root).written_leaf(),
                Some(crate::kernel::WrittenMachineLeaf::Literal(format, bits))
            );
            assert!(!root.has_cached_machine_leaf());
        }
        let expression = parser("0xff_ffu16").parse_ensure_expression().unwrap();
        assert!(matches!(
            expression,
            CExpression::Cast {
                interface_type: InterfaceType::UInt16,
                ..
            }
        ));
        assert_eq!(parser("0x10usize").expect_number("selector").unwrap(), 16);
        assert_eq!(
            parser("-0x8000_0000_0000_0000isize")
                .parse_ensure_expression()
                .unwrap(),
            CExpression::Int64Literal(i64::MIN)
        );
        for invalid in ["0x8000_0000i32", "-(0x8000_0000i32 + 0)", "65536u16"] {
            assert!(
                parser(invalid).parse_ensure_expression().is_err(),
                "{invalid}"
            );
        }
    }

    #[test]
    fn rust_uint64_fragments_keep_range_and_suffix_checks() {
        let parse = |literal: &str| {
            Parser::new(&format!("{literal}; verifying \"literals.rs\";"))
                .and_then(|mut parser| parser.parse_ensure_expression())
        };
        for (source, value) in [
            ("0u64", 0),
            ("0x8000_0000_0000_0000usize", 1 << 63),
            ("18446744073709551615u64", u64::MAX),
        ] {
            assert_eq!(parse(source).unwrap(), CExpression::UInt64Literal(value));
        }
        for (source, expected) in [
            ("9223372036854775807", CExpression::Int64Literal(i64::MAX)),
            ("9223372036854775808", CExpression::UInt64Literal(1 << 63)),
            ("18446744073709551615", CExpression::UInt64Literal(u64::MAX)),
        ] {
            assert_eq!(
                IntegerLiteral::parse(source)
                    .unwrap()
                    .program_expression(false)
                    .unwrap(),
                expected
            );
        }
        for source in ["18446744073709551616", "18446744073709551616u64", "-1usize"] {
            assert!(parse(source).is_err(), "{source}");
        }
    }
}
