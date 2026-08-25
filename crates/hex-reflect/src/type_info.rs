#[derive(Debug, Clone, Copy)]
pub enum TypeInfo {
    Int { bits: IntBits, sign: Signedness },
    Float { bits: FloatBits },
    Struct(StructInfo),
    Enum(EnumInfo),
    Array(ArrayInfo),
}

pub trait ReflectType {
    const INFO: &'static TypeInfo;
}

#[derive(Debug, Clone, Copy)]
pub enum IntBits {
    B8,
    B16,
    B32,
    B64,
    B128,
}

#[derive(Debug, Clone, Copy)]
pub enum Signedness {
    Signed,
    Unsigned,
}

#[derive(Debug, Clone, Copy)]
pub enum FloatBits {
    B32,
    B64,
}

#[derive(Debug, Clone, Copy)]
pub struct StructInfo {
    pub fields: Fields,
}

#[derive(Debug, Clone, Copy)]
pub struct EnumInfo {
    pub variants: &'static [Variant],
}

#[derive(Debug, Clone, Copy)]
pub struct Variant {
    pub name: &'static str,
    pub fields: Fields,
}

#[derive(Debug, Clone, Copy)]
pub enum Fields {
    Unit,
    Named(&'static [NamedField]),
    Tuple(&'static [TupleField]),
}

#[derive(Debug, Clone, Copy)]
pub struct NamedField {
    pub name: &'static str,
    pub type_: &'static TypeInfo,
}

impl NamedField {
    #[inline(always)]
    pub const fn new<T: ReflectType>(name: &'static str) -> Self {
        Self { name, type_: T::INFO }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct TupleField {
    pub type_: &'static TypeInfo,
}

impl TupleField {
    #[inline(always)]
    pub const fn new<T: ReflectType>() -> Self {
        Self { type_: T::INFO }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ArrayInfo {
    pub item_type: &'static TypeInfo,
    pub capacity: usize,
}

impl ArrayInfo {
    #[inline(always)]
    pub const fn new<T: ReflectType, const N: usize>() -> Self {
        Self { item_type: T::INFO, capacity: N }
    }
}

impl<T: ReflectType, const N: usize> ReflectType for [T; N] {
    const INFO: &'static TypeInfo = &TypeInfo::Array(ArrayInfo::new::<T, N>());
}

macro_rules! info {
    ($($T:ty => $info: expr),+ $(,)?) => {
        $(
            impl ReflectType for $T {
                const INFO: &'static TypeInfo = &$info;
            }
        )+
    };
}
info! {
    i8 => TypeInfo::Int{ bits: IntBits::B8, sign: Signedness::Signed },
    i16 => TypeInfo::Int{ bits: IntBits::B16, sign: Signedness::Signed },
    i32 => TypeInfo::Int{ bits: IntBits::B32, sign: Signedness::Signed },
    i64 => TypeInfo::Int{ bits: IntBits::B64, sign: Signedness::Signed },
    u8 => TypeInfo::Int{ bits: IntBits::B8, sign: Signedness::Unsigned },
    u16 => TypeInfo::Int{ bits: IntBits::B16, sign: Signedness::Unsigned },
    u32 => TypeInfo::Int{ bits: IntBits::B32, sign: Signedness::Unsigned },
    u64 => TypeInfo::Int{ bits: IntBits::B64, sign: Signedness::Unsigned },
    f32 => TypeInfo::Float{ bits: FloatBits::B32 },
    f64 => TypeInfo::Float{ bits: FloatBits::B64 },
}
