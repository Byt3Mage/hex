//! The VM's ABI: the contract every language and host follows to
//! exchange values with code on the VM. It is independent of any language
//! and of any runtime.
//!
//! # Types
//!
//! [`Ty`] is the ABI's whole vocabulary: integers, floats, addresses, and
//! structs, unions and arrays of them. A language lowers its own types to
//! it; a name, given with [`Ty::Named`], is how a language differentiates
//! two types of the same structure.
//!
//! # Layout
//!
//! Values in memory are laid out by C's rules:
//!
//! - an integer or float has its natural size and alignment; an address is
//!   8 bytes;
//! - a struct keeps its fields in order, each at the next offset aligned for
//!   it, and rounds its size up to its alignment, the largest of its
//!   fields'; a struct with no fields has size 0;
//! - an array is its elements back to back;
//! - a union is a `u32` tag at offset 0, the position of the active variant,
//!   then the payload at the first offset after the tag aligned for every
//!   variant, and is aligned to at least 4.
//!
//! # Calling convention
//!
//! `CALL a` makes the callee's register 0 the caller's register `a`.
//! Arguments fill registers from 0 in order, each in its *register form*;
//! results come back in registers from 0.
//!
//! - A scalar takes one register: an integer extended to 64 bits by its
//!   signedness, an `f32` as its bits zero-extended, an `f64` or an address
//!   as itself.
//! - A struct takes its fields' registers in order; an array its elements';
//!   a union the tag's register, then the active variant's registers.
//!   Registers past the active variant are unspecified.
//! - A value of size 0 takes no register.
//! - A value whose register form would take more than [`MAX_WORDS`]
//!   registers is passed in memory: its register holds the address of a copy
//!   the caller owns, which the callee may read and write during the call
//!   and must not keep.
//! - A result passed in memory is written by the callee to an address the
//!   caller passes in register 0, before every argument; no result comes
//!   back in registers.
//!
//! # Tags
//!
//! An import links to an export only if their signature tags are equal. A
//! function's tag ([`Signature`]) hashes [`ABI_VERSION`] and the description
//! of every parameter and the result. A [`Ty::Named`] type is hashed by its
//! name alone, so differently named types never match, and a recursive type
//! is hashed in finite time provided the recursion passes through a name.
//!
//! # Building blocks
//!
//! The rules are written once, as builders that combine the results of a
//! type's parts: [`Form`] for scalars and arrays, [`Fields`] for structs,
//! [`Variants`] for unions, and [`Tag`] for descriptions. The functions over
//! a whole [`Ty`] are walks that call them, and a compiler that already
//! holds its types' parts calls them directly.
//!
//! Everything here is `const` and allocates nothing.

/// Changes whenever any rule here changes, so modules built against
/// different rules do not link.
pub const ABI_VERSION: u32 = 1;

/// The most registers a value is passed in; a wider value is passed in
/// memory.
pub const MAX_WORDS: u8 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Int {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Float {
    F32,
    F64,
}

/// A type as the ABI sees it. `'a` is `'static` for constant descriptions,
/// and the lifetime of whatever holds them otherwise.
#[derive(Clone, Copy)]
pub enum Ty<'a> {
    Int(Int),
    Float(Float),
    /// An address of a value of the pointee. The pointee matters only to
    /// tags.
    Addr(&'a Ty<'a>),
    /// Fields in order. `Struct(&[])` has size 0, and is the payload of a
    /// union variant that carries none.
    Struct(&'a [Ty<'a>]),
    /// Each variant's payload, in tag order.
    Union(&'a [Ty<'a>]),
    Array(&'a Ty<'a>, u64),
    /// Values of the element type, as many as something else says. It has
    /// no layout of its own and appears only as the pointee of an `Addr`.
    Unsized(&'a Ty<'a>),
    /// A type with a name, which tags hash instead of the structure.
    Named(&'a str, &'a Ty<'a>),
}

/// The payload of a union variant that carries none.
pub const VOID: Ty<'static> = Ty::Struct(&[]);

/// A named type prints as its name, as tags hash it, so a recursive type
/// prints in finite time.
impl core::fmt::Debug for Ty<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Ty::Int(int) => write!(f, "{int:?}"),
            Ty::Float(float) => write!(f, "{float:?}"),
            Ty::Addr(to) => write!(f, "Addr({to:?})"),
            Ty::Struct(fields) => f.debug_tuple("Struct").field(fields).finish(),
            Ty::Union(variants) => f.debug_tuple("Union").field(variants).finish(),
            Ty::Array(elem, len) => write!(f, "Array({elem:?}, {len})"),
            Ty::Unsized(elem) => write!(f, "Unsized({elem:?})"),
            Ty::Named(name, _) => write!(f, "Named({name:?})"),
        }
    }
}

impl Int {
    /// Size in bytes, which is also the alignment.
    pub const fn size(self) -> u64 {
        match self {
            Int::I8 | Int::U8 => 1,
            Int::I16 | Int::U16 => 2,
            Int::I32 | Int::U32 => 4,
            Int::I64 | Int::U64 => 8,
        }
    }

    pub const fn signed(self) -> bool {
        matches!(self, Int::I8 | Int::I16 | Int::I32 | Int::I64)
    }

    /// The register holding `raw`, the integer's bytes read
    /// little-endian into the low bytes: sign-extended when signed,
    /// zero-extended otherwise.
    pub const fn extend(self, raw: u64) -> u64 {
        let shift = 64 - (self.size() * 8);
        if self.signed() { (((raw << shift) as i64) >> shift) as u64 } else { (raw << shift) >> shift }
    }
}

impl Float {
    /// Size in bytes, which is also the alignment.
    pub const fn size(self) -> u64 {
        match self {
            Float::F32 => 4,
            Float::F64 => 8,
        }
    }
}

/// Where a value's bytes go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// In bytes; a multiple of `align`.
    pub size: u64,
    pub align: u64,
}

/// `offset` rounded up to a multiple of `align`, a power of two. Like
/// every size and offset here, it saturates instead of wrapping: a type
/// too large for the compiler's limit is never taken for a small one.
pub const fn align_to(offset: u64, align: u64) -> u64 {
    offset.saturating_add(align - 1) & !(align - 1)
}

const fn max(a: u64, b: u64) -> u64 {
    if a > b { a } else { b }
}

/// Everything the ABI says about a value of a type: its bytes, and its
/// registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    pub layout: Layout,
    /// How many registers the value is passed in, or `None` when it is
    /// passed in memory.
    pub words: Option<u8>,
}

impl Form {
    /// No bytes and no registers.
    pub const VOID: Form = Form {
        layout: Layout { size: 0, align: 1 },
        words: Some(0),
    };

    /// An address.
    pub const ADDR: Form = Form::scalar(8);

    pub const fn int(int: Int) -> Form {
        Form::scalar(int.size())
    }

    pub const fn float(float: Float) -> Form {
        Form::scalar(float.size())
    }

    /// One register, aligned to its size.
    const fn scalar(size: u64) -> Form {
        Form {
            layout: Layout { size, align: size },
            words: Some(1),
        }
    }

    /// `len` of these back to back.
    pub const fn array(self, len: u64) -> Form {
        let layout = Layout {
            size: self.layout.size.saturating_mul(len),
            align: self.layout.align,
        };
        let words = match self.words {
            Some(words) if len <= (MAX_WORDS as u64) => Some((words as u64) * len),
            _ => None,
        };
        Form::new(layout, words)
    }

    /// `layout` with `words` registers: none when it has no bytes, and in
    /// memory past `MAX_WORDS`.
    const fn new(layout: Layout, words: Option<u64>) -> Form {
        let words = match words {
            _ if layout.size == 0 => Some(0),
            Some(words) if words <= (MAX_WORDS as u64) => Some(words as u8),
            _ => None,
        };
        Form { layout, words }
    }
}

/// A struct, built a field at a time.
#[derive(Clone, Copy, Debug)]
pub struct Fields {
    /// The end of the last field.
    offset: u64,
    align: u64,
    /// The registers of the fields so far; `None` once any is passed in
    /// memory or they pass `MAX_WORDS`.
    words: Option<u8>,
}

impl Fields {
    pub const fn new() -> Fields {
        Fields { offset: 0, align: 1, words: Some(0) }
    }

    /// Adds the next field, and returns its offset and its first register.
    /// The register means something only if the finished struct is passed
    /// in registers.
    pub const fn add(&mut self, field: Form) -> (u64, u8) {
        let offset = align_to(self.offset, field.layout.align);
        self.offset = offset.saturating_add(field.layout.size);
        self.align = max(self.align, field.layout.align);
        let word = match self.words {
            Some(word) => word,
            None => 0,
        };
        self.words = match (self.words, field.words) {
            (Some(sum), Some(words)) if ((sum as u64) + (words as u64)) <= (MAX_WORDS as u64) => Some(sum + words),
            _ => None,
        };
        (offset, word)
    }

    pub const fn finish(self) -> Form {
        let layout = Layout {
            size: align_to(self.offset, self.align),
            align: self.align,
        };
        let words = match self.words {
            Some(words) => Some(words as u64),
            None => None,
        };
        Form::new(layout, words)
    }
}

impl Default for Fields {
    fn default() -> Fields {
        Fields::new()
    }
}

/// A union, built a variant at a time.
#[derive(Clone, Copy, Debug)]
pub struct Variants {
    /// The largest payload so far, and its alignment.
    size: u64,
    align: u64,
    /// The registers of the widest payload so far; `None` once any is
    /// passed in memory.
    words: Option<u8>,
}

impl Variants {
    pub const fn new() -> Variants {
        Variants { size: 0, align: 1, words: Some(0) }
    }

    /// Adds the payload of the next variant.
    pub const fn add(&mut self, payload: Form) {
        self.size = max(self.size, payload.layout.size);
        self.align = max(self.align, payload.layout.align);
        self.words = match (self.words, payload.words) {
            (Some(widest), Some(words)) => Some(if words > widest { words } else { widest }),
            _ => None,
        };
    }

    /// The union, and the offset of its payload.
    pub const fn finish(self) -> (Form, u64) {
        let payload = align_to(4, self.align);
        let align = max(self.align, 4);
        let layout = Layout {
            size: align_to(payload.saturating_add(self.size), align),
            align,
        };
        // The tag's register, then the widest payload's.
        let words = match self.words {
            Some(words) => Some(1 + (words as u64)),
            None => None,
        };
        (Form::new(layout, words), payload)
    }
}

impl Default for Variants {
    fn default() -> Variants {
        Variants::new()
    }
}

/// The type `ty` describes once its names are looked through.
pub const fn unnamed<'t, 'a>(mut ty: &'t Ty<'a>) -> &'t Ty<'a> {
    while let Ty::Named(_, inner) = ty {
        ty = *inner;
    }
    ty
}

/// The form of `ty`. Panics for `Unsized`, which has none.
pub const fn form(ty: &Ty) -> Form {
    match unnamed(ty) {
        Ty::Int(int) => Form::int(*int),
        Ty::Float(float) => Form::float(*float),
        Ty::Addr(_) => Form::ADDR,
        Ty::Struct(fields) => {
            let mut built = Fields::new();
            let mut index = 0;
            while index < fields.len() {
                built.add(form(&fields[index]));
                index += 1;
            }
            built.finish()
        }
        Ty::Union(variants) => union(variants).0,
        Ty::Array(elem, len) => form(elem).array(*len),
        Ty::Unsized(_) => panic!("an unsized type has no form"),
        Ty::Named(..) => unreachable!(),
    }
}

/// The union of `variants`, and the offset of its payload.
const fn union(variants: &[Ty]) -> (Form, u64) {
    let mut built = Variants::new();
    let mut index = 0;
    while index < variants.len() {
        built.add(form(&variants[index]));
        index += 1;
    }
    built.finish()
}

pub const fn layout(ty: &Ty) -> Layout {
    form(ty).layout
}

pub const fn size(ty: &Ty) -> u64 {
    form(ty).layout.size
}

pub const fn align(ty: &Ty) -> u64 {
    form(ty).layout.align
}

/// How many registers a value of `ty` is passed in, or `None` when it is
/// passed in memory.
pub const fn words(ty: &Ty) -> Option<u8> {
    form(ty).words
}

/// The offset and first register of field `index` of the struct `ty`, as
/// [`Fields::add`] returns them. Panics if `ty` is not a struct with that
/// field.
pub const fn field(ty: &Ty, index: usize) -> (u64, u8) {
    let Ty::Struct(fields) = unnamed(ty) else { panic!("only a struct has fields") };
    assert!(index < fields.len(), "no such field");
    let mut built = Fields::new();
    let mut at = 0;
    while at < index {
        built.add(form(&fields[at]));
        at += 1;
    }
    built.add(form(&fields[index]))
}

/// The offset of the payload of the union `ty`; the tag is at 0. Panics if
/// `ty` is not a union.
pub const fn payload_offset(ty: &Ty) -> u64 {
    let Ty::Union(variants) = unnamed(ty) else { panic!("only a union has a payload") };
    union(variants).1
}

/// A description hashed as it is written: FNV-1a over a letter for each
/// kind of type, then what tells two of that kind apart, parts in prefix
/// order.
///
/// Names may be written in pieces through `core::fmt::Write`, between
/// `begin_name` and `end_name`; a name ends with `0xFF`, a byte UTF-8 never
/// holds, so `"ab"` then `"c"` differs from `"a"` then `"bc"`.
#[derive(Clone, Copy, Debug)]
pub struct Tag(u64);

impl Tag {
    /// A description under the current `ABI_VERSION`.
    pub const fn new() -> Tag {
        let mut tag = Tag(0xcbf2_9ce4_8422_2325);
        tag.u64(ABI_VERSION as u64);
        tag
    }

    pub const fn value(&self) -> u64 {
        self.0
    }

    pub const fn int(&mut self, int: Int) -> &mut Tag {
        self.byte(b'i').byte(int as u8)
    }

    pub const fn float(&mut self, float: Float) -> &mut Tag {
        self.byte(b'f').byte(float as u8)
    }

    /// An address; the pointee follows.
    pub const fn addr_of(&mut self) -> &mut Tag {
        self.byte(b'a')
    }

    /// A struct; its `fields` follow.
    pub const fn struct_of(&mut self, fields: usize) -> &mut Tag {
        self.byte(b's').u64(fields as u64)
    }

    /// A union; its `variants`' payloads follow.
    pub const fn union_of(&mut self, variants: usize) -> &mut Tag {
        self.byte(b'u').u64(variants as u64)
    }

    /// `len` elements; the element follows.
    pub const fn array_of(&mut self, len: u64) -> &mut Tag {
        self.byte(b'r').u64(len)
    }

    /// Unsized elements; the element follows.
    pub const fn unsized_of(&mut self) -> &mut Tag {
        self.byte(b'z')
    }

    /// A named type, which ends its description.
    pub const fn named(&mut self, name: &str) -> &mut Tag {
        self.begin_name().bytes(name.as_bytes()).end_name()
    }

    /// Starts a name, written next through `core::fmt::Write`.
    pub const fn begin_name(&mut self) -> &mut Tag {
        self.byte(b'n')
    }

    pub const fn end_name(&mut self) -> &mut Tag {
        self.byte(0xFF)
    }

    /// The whole of `ty`.
    pub const fn ty(&mut self, ty: &Ty) -> &mut Tag {
        match ty {
            Ty::Int(int) => self.int(*int),
            Ty::Float(float) => self.float(*float),
            Ty::Addr(to) => self.addr_of().ty(to),
            Ty::Struct(fields) => self.struct_of(fields.len()).list(fields),
            Ty::Union(variants) => self.union_of(variants.len()).list(variants),
            Ty::Array(elem, len) => self.array_of(*len).ty(elem),
            Ty::Unsized(elem) => self.unsized_of().ty(elem),
            Ty::Named(name, _) => self.named(name),
        }
    }

    const fn list(&mut self, tys: &[Ty]) -> &mut Tag {
        let mut index = 0;
        while index < tys.len() {
            self.ty(&tys[index]);
            index += 1;
        }
        self
    }

    const fn byte(&mut self, byte: u8) -> &mut Tag {
        self.0 = (self.0 ^ (byte as u64)).wrapping_mul(0x0000_0100_0000_01b3);
        self
    }

    const fn bytes(&mut self, bytes: &[u8]) -> &mut Tag {
        let mut index = 0;
        while index < bytes.len() {
            self.byte(bytes[index]);
            index += 1;
        }
        self
    }

    const fn u64(&mut self, value: u64) -> &mut Tag {
        self.bytes(&value.to_le_bytes())
    }
}

impl Default for Tag {
    fn default() -> Tag {
        Tag::new()
    }
}

impl core::fmt::Write for Tag {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        self.bytes(text.as_bytes());
        Ok(())
    }
}

/// The tag of the type `ty` on its own.
pub const fn tag(ty: &Ty) -> u64 {
    Tag::new().ty(ty).value()
}

/// A function's signature tag, written a parameter at a time, then the
/// result:
///
/// ```text
/// let mut sig = Signature::new();
/// sig.param().ty(&A);
/// sig.result().ty(&R);
/// let tag = sig.finish();
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Signature {
    tag: Tag,
    params: u64,
}

impl Signature {
    pub const fn new() -> Signature {
        let mut tag = Tag::new();
        tag.byte(b'F');
        Signature { tag, params: 0 }
    }

    /// The next parameter, to be described.
    pub const fn param(&mut self) -> &mut Tag {
        self.params += 1;
        self.tag.byte(b'p')
    }

    /// The result, to be described after every parameter.
    pub const fn result(&mut self) -> &mut Tag {
        self.tag.byte(b'R').u64(self.params)
    }

    pub const fn finish(self) -> u64 {
        self.tag.value()
    }
}

impl Default for Signature {
    fn default() -> Signature {
        Signature::new()
    }
}
