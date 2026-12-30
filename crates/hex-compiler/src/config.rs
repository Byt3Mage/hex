//! Constants that a build gives a value (spec 14.1.9): those marked `#[config]`, by their
//! paths. The value is text, as the command line and a manifest have it, and the type of the
//! constant says how it is read.
//!
//! The value of a constant is looked for where it is computed (`eval::Machine::value`), and
//! nothing else knows of this. A constant with the attribute counts as one whose value code
//! computes, whether or not a build sets it, so its own value is checked in every build.

use std::collections::BTreeMap;

use crate::{
    db::Db,
    resolve::{DefId, DefKind},
    types::{
        items::ConstKind,
        ty::{TyId, TyKind},
        values::{self, Kind},
    },
};

/// The text for each constant, by its path, as `game::sound::VOICES`
pub type Settings = BTreeMap<String, String>;

/// Why a setting is wrong.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SettingError {
    #[error("there is no constant `{0}`")]
    NoConstant(String),
    #[error("`{0}` is not marked `#[config]`")]
    NotMarked(String),
    #[error("`{0}` is declared as `{1}`, and is set by that name")]
    OtherName(String, String),
    #[error("`{text}` is not a value of `{ty}`, the type of `{name}`{}", of_variants(.variants))]
    NotAValue {
        name: String,
        text: String,
        ty: String,
        /// Those of a union
        variants: Vec<String>,
    },
}

fn of_variants(variants: &[String]) -> String {
    match variants {
        [] => String::new(),
        _ => format!("; it has `{}`", variants.join("`, `")),
    }
}

/// A value for a constant, as its type has it
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Setting<'a> {
    /// The bits of a number, a `bool`, a `char`, or the tag of a union
    Number(u64),
    Text(&'a str),
}

impl Db {
    /// Whether the type `ty` is one that a constant marked `#[config]` may have.
    pub(crate) fn is_settable(&mut self, ty: TyId) -> bool {
        self.is_text(ty) || self.is_float(ty) || values::kind_of(self, ty).is_some()
    }

    fn is_text(&self, ty: TyId) -> bool {
        matches!(self.types.kind(ty), TyKind::Ref { mutable: false, to, .. } if self.types.kind(to) == TyKind::Str)
    }

    fn is_float(&self, ty: TyId) -> bool {
        matches!(self.types.kind(ty), TyKind::Float { .. })
    }

    /// The text that the build gives for the constant `def`.
    pub(crate) fn setting(&mut self, def: DefId) -> Option<String> {
        if self.settings.is_empty() || !self.has_attr(def, "config") {
            return None;
        }
        self.settings.get(&self.path(def)).cloned()
    }

    /// `text` as a value of the type `ty`
    pub(crate) fn read_setting<'a>(&mut self, text: &'a str, ty: TyId) -> Option<Setting<'a>> {
        if self.is_text(ty) {
            return Some(Setting::Text(text));
        }
        if let TyKind::Float { bits } = self.types.kind(ty) {
            return float(text, bits).map(Setting::Number);
        }
        let number = match values::kind_of(self, ty)? {
            Kind::Int { least, most } => int(text).filter(|value| (least..=most).contains(value))?,
            Kind::Bool => text.parse::<bool>().ok()?.into(),
            Kind::Char => u32::from(text.parse::<char>().ok()?).into(),
            Kind::Tag => {
                let tags = values::tags(self, ty)?;
                tags.into_iter().find(|tag| self.text(tag.name) == text)?.value
            }
        };
        Some(Setting::Number(number as u64))
    }

    /// What is wrong with the settings. This comes after every package is there.
    pub fn check_settings(&mut self) -> Vec<SettingError> {
        let settings = self.settings.clone();
        let wrong = settings
            .iter()
            .filter_map(|(name, text)| self.check_setting(name, text).err());
        wrong.collect()
    }

    fn check_setting(&mut self, name: &str, text: &str) -> Result<(), SettingError> {
        let owned = || name.to_string();
        let def = self
            .constant_at(name)
            .ok_or_else(|| SettingError::NoConstant(owned()))?;
        if !self.has_attr(def, "config") {
            return Err(SettingError::NotMarked(owned()));
        }
        if self.path(def) != name {
            return Err(SettingError::OtherName(owned(), self.path(def)));
        }
        // One of any other kind has an error where it is declared.
        let ConstKind::Value { ty, .. } = self.const_item(def).kind else { return Ok(()) };
        if !self.is_settable(ty) || self.read_setting(text, ty).is_some() {
            return Ok(());
        }
        let tags = values::tags(self, ty).unwrap_or_default();
        Err(SettingError::NotAValue {
            name: owned(),
            text: text.to_string(),
            ty: self.show(ty),
            variants: tags.iter().map(|tag| self.text(tag.name).to_string()).collect(),
        })
    }

    fn constant_at(&mut self, path: &str) -> Option<DefId> {
        let (package, rest) = path.split_once("::")?;
        let package = self.package_named(package)?;
        let def = self.declared_at(package, rest.split("::"))?;
        (self.def(def).kind == DefKind::Const).then_some(def)
    }
}

/// The integer that `text` is in the source: with a sign, a base, and `_` between its digits
fn int(text: &str) -> Option<i128> {
    let (sign, digits) = match text.strip_prefix('-') {
        Some(digits) => (-1, digits),
        None => (1, text),
    };
    let (base, digits) = match digits.get(..2) {
        Some("0x") => (16, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        _ => (10, digits),
    };
    let value = i128::from_str_radix(&joined(digits, base)?, base).ok()?;
    Some(sign * value)
}

/// `number` without what separates its digits, of which one starts each part of it. It has no
/// sign, which `parse` would take.
fn joined(number: &str, base: u32) -> Option<String> {
    let mut parts = number.split(['_', '.']);
    let is_right = parts.all(|part| part.starts_with(|first: char| first.is_digit(base)));
    is_right.then(|| number.replace('_', ""))
}

/// The bits of the float that `text` is in the source, with a sign
fn float(text: &str, bits: u8) -> Option<u64> {
    let (sign, digits) = match text.strip_prefix('-') {
        Some(digits) => ("-", digits),
        None => ("", text),
    };
    let text = format!("{sign}{}", joined(digits, 10)?);
    // Each is the nearest to what is written, and not to another float.
    match bits {
        32 => text
            .parse::<f32>()
            .ok()
            .filter(|x| x.is_finite())
            .map(|x| x.to_bits().into()),
        _ => text.parse::<f64>().ok().filter(|x| x.is_finite()).map(f64::to_bits),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bodies::tests::file;

    const SOURCE: &str = "
        pub union(u8) Mode { slow = 3, fast = 7 }
        #[config] pub const THREADS: u32 = 4;
        #[config] const LESS: i8 = 0;
        #[config] const MOST: u64 = 0;
        #[config] const IS_ON: bool = false;
        #[config] const LETTER: char = 'a';
        #[config] const NAME: &str = \"none\";
        #[config] const MODE: Mode = .slow;
        #[config] const SCALE: f32 = 1.5;
        #[config] const KEY: i32 = @panic(\"it is needed\");
        const PLAIN: i32 = 1;
        pub use package::sound::VOICES;
        mod sound { #[config] pub const VOICES: u16 = 32; }
        const SLOTS: usize = (THREADS as usize) * 2;
        struct Pool { slots: [u8; THREADS as usize] }";

    /// The errors of `SOURCE` with `more` after it, once these are set.
    fn errors(settings: &[(&str, &str)], more: &str) -> Vec<String> {
        let mut p = file(&format!("{SOURCE}\n{more}"));
        p.db.settings = settings
            .iter()
            .map(|(name, text)| (format!("app::{name}"), text.to_string()))
            .collect();
        let wrong = p.db.check_settings();
        let found =
            p.db.diagnostics(p.app)
                .iter()
                .map(|error| error.kind.to_string())
                .collect::<Vec<_>>();
        wrong.iter().map(SettingError::to_string).chain(found).collect()
    }

    // rule: 4.6.30, 14.1.9, 14.1.10
    #[test]
    fn constants_are_what_the_build_says() {
        let own = "comptime {
            @assert((THREADS == 4) and (SLOTS == 8) and (sizeof(Pool) == 4) and not IS_ON and (SCALE == 1.5));
            @assert((MODE == .slow) and (sound::VOICES == 32));
        } impl Eq for Mode { fn eq(a: &Self, b: &Self): bool { @tag(a) == @tag(b) } }";
        assert_eq!(errors(&[], own), ["panic: it is needed"]);
        let settings = [
            ("THREADS", "1_6"),
            ("LESS", "-0x80"),
            ("MOST", "18446744073709551615"),
            ("IS_ON", "true"),
            ("LETTER", "é"),
            ("NAME", " a=\"b\" "),
            ("MODE", "fast"),
            ("SCALE", "-2.5e1"),
            ("KEY", "0b101"),
            ("sound::VOICES", "64"),
        ];
        let set = "comptime {
            @assert((THREADS == 16) and (SLOTS == 32) and (sizeof(Pool) == 16) and IS_ON and (SCALE == -25.0));
            @assert((MODE == .fast) and (VOICES == 64) and (LESS == -128) and (MOST == u64::MAX) and (KEY == 5));
            @assert((LETTER == 'é') and (NAME == \" a=\\\"b\\\" \"));
            comptime if IS_ON {} else { @panic(\"it is on\"); }
            match 16u32 { THREADS => {} _ => @panic(\"it is a pattern\"), }
        } impl Eq for Mode { fn eq(a: &Self, b: &Self): bool { @tag(a) == @tag(b) } }";
        assert_eq!(errors(&settings, set), [""; 0]);
    }

    // rule: 14.1.9, 14.1.10
    #[test]
    fn settings_that_are_wrong() {
        let not =
            |name: &str, text: &str, ty: &str| format!("`{text}` is not a value of `{ty}`, the type of `app::{name}`");
        for (name, text, wrong) in [
            ("NONE", "1", "there is no constant `app::NONE`".to_string()),
            ("Mode", "1", "there is no constant `app::Mode`".to_string()),
            ("PLAIN", "1", "`app::PLAIN` is not marked `#[config]`".to_string()),
            (
                "VOICES",
                "1",
                "`app::VOICES` is declared as `app::sound::VOICES`, and is set by that name".to_string(),
            ),
            ("THREADS", "-1", not("THREADS", "-1", "u32")),
            ("THREADS", "4294967296", not("THREADS", "4294967296", "u32")),
            ("THREADS", "", not("THREADS", "", "u32")),
            ("THREADS", "+1", not("THREADS", "+1", "u32")),
            ("THREADS", "1_", not("THREADS", "1_", "u32")),
            ("THREADS", "0x", not("THREADS", "0x", "u32")),
            ("THREADS", "1.0", not("THREADS", "1.0", "u32")),
            ("THREADS", "é", not("THREADS", "é", "u32")),
            ("LESS", "--1", not("LESS", "--1", "i8")),
            ("IS_ON", "1", not("IS_ON", "1", "bool")),
            ("LETTER", "ab", not("LETTER", "ab", "char")),
            ("SCALE", "1.", not("SCALE", "1.", "f32")),
            ("SCALE", "inf", not("SCALE", "inf", "f32")),
            ("SCALE", "1e39", not("SCALE", "1e39", "f32")),
            ("MODE", "7", not("MODE", "7", "Mode") + "; it has `slow`, `fast`"),
        ] {
            assert_eq!(errors(&[("KEY", "1"), (name, text)], "")[0], wrong, "{name}={text}");
        }
    }

    // rule: 4.6.30
    #[test]
    fn constants_that_no_build_sets() {
        let mut p = file(
            "#[config] const A(N: u32): u32 = N;\n#[config] static B: u32 = 1;\nstruct S {}\n\
             impl S { #[config] const C: u32 = 1; }\n#[config] const D = 4;\n#[config] const E: type = i32;\n\
             #[config] const F: ?i32 = 1;\n#[config] const G: Missing = 1;\n#[config] const H: u8 = 300;",
        );
        let here = "`config` goes on a constant of a module, without parameters, so that a build can name it";
        let kind = "`config` goes on a constant whose type is written and is an integer, a float, `bool`, \
                    `char`, `&str`, or a union without values";
        let found: Vec<String> =
            p.db.diagnostics(p.app)
                .iter()
                .map(|error| error.kind.to_string())
                .collect();
        assert_eq!(
            found,
            [
                here,
                "`config` goes on a constant",
                here,
                "cannot find `Missing` in this scope",
                kind,
                kind,
                kind,
                "`300` does not fit `u8`",
            ]
        );
    }
}
