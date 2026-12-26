//! What the checks of the MIR report, with their messages.

use thiserror::Error;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum MirErrorKind {
    // Moves (spec 10.2, 10.4).
    #[error("`{what}` cannot be moved out of {from}")]
    CannotMove { what: String, from: Stays },
    #[error("`{name}` was moved on line {line}")]
    Moved { name: String, line: u32 },
    #[error("`{name}` was moved on line {line}, on some of the ways here")]
    MaybeMoved { name: String, line: u32 },
    #[error("`{name}` is moved here, and is not there when the loop comes round again")]
    MovedInLoop { name: String },
    #[error("`{whole}` is used here, and `{part}` was moved out of it on line {line}")]
    PartMoved { whole: String, part: String, line: u32 },
    #[error("`{name}` has no value yet")]
    NoValue { name: String },
    #[error("`{name}` has no value on some of the ways here")]
    MaybeNoValue { name: String },
    #[error("`{name}` may have been given a value already, and is not `mut`")]
    AssignedTwice { name: String },
    #[error("the field list of `{param}` leaves out `{name}`")]
    Unlisted { param: String, name: String },
    #[error("`{param}` is used whole, and its field list names only some of its fields")]
    UsedWhole { param: String },

    // Borrows (spec 10.11).
    #[error(
        "`{what}` is {access} here, while {} borrow of `{name}` on line {line} {}",
        if *mutable { "the `&mut`" } else { "the" },
        match used { Some(used) => format!("is still used on line {used}"), None => "may still be used".to_string() }
    )]
    Borrowed {
        what: String,
        access: Accessed,
        name: String,
        mutable: bool,
        line: u32,
        used: Option<u32>,
    },
    #[error("`{name}` does not live long enough: it ends on line {ends}, and this borrow of it is used on line {used}")]
    EndsBorrowed { name: String, ends: u32, used: u32 },
    #[error("this borrows a value that has no name, and is used after that value ends; give it a name first")]
    TempEnds,
    #[error("`{name}` does not live long enough: this borrow of it goes to what lasts longer")]
    Leaves { name: String },
    #[error("what `{inner}` borrows goes to `{outer}` here, and nothing states that `{inner}: {outer}`")]
    NotOutlived { inner: String, outer: String },
    #[error("what `{inner}` borrows must last for the whole program here, and nothing states that it does")]
    NotStatic { inner: String },
    #[error("nothing is known here of how long a borrow in a type argument lasts, and this one goes to {to}")]
    HiddenOutlived { to: String },
    #[error(
        "{what} leads to itself with ever larger arguments: more than {longest} times, or in types more than {deepest} \
         deeper than here"
    )]
    Endless {
        what: String,
        longest: usize,
        deepest: usize,
    },
    #[error("a value of the type `{ty}` takes more bytes than an `isize` can count")]
    TooLarge { ty: String },
    #[error("there is no code for {what}")]
    NoCode { what: String },
    #[error("what this gives borrows `{name}`, where a function has to give what is right for every call of it")]
    NotForAnyCall { name: String },
    #[error("this keeps what it is called with, which lasts only as long as the call")]
    KeptFromCall,
}

/// What is done to a place that is borrowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum Accessed {
    #[error("read")]
    Read,
    #[error("borrowed")]
    Borrowed,
    #[error("borrowed `&mut`")]
    BorrowedMut,
    #[error("moved")]
    Moved,
    #[error("assigned")]
    Assigned,
    #[error("dropped")]
    Dropped,
}

/// Where a value stays (spec 10.4.2, 10.5.6).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum Stays {
    #[error("what a reference points at; borrow it, or exchange it with `@take` or `@replace`")]
    Reference,
    #[error("what a raw pointer points at; `ptr::read` copies its bytes out")]
    RawPointer,
    #[error(
        "an array by an index; borrow it, exchange it with `@take` or `@replace`, or take the array apart by a pattern"
    )]
    Index,
    #[error("a static")]
    Static,
    #[error("a `{ty}`, whose `drop` needs it; `@destruct` ends one without its `drop`")]
    Whole { ty: String },
}
