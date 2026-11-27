pub mod sema;
pub mod syntax;

///
/// ```
/// // Implicit context variable that is used for allocation.
/// // Allocated memory is automatically freed at end of scope.
/// fn main() {
///     let a: sint = -5; //signed integer
///     let b: uint = 6; // unsigned integer
///     let s: str = "bob" // string literal.
///
///     let c = "hello" // type inference
///     var d = true // let/var for mutability.
///
///     // Structs can be named or anonymous
///     struct Point {
///         coords: struct {x: float, y: float}
///         normal: struct {x: int, y: int}
///     }
///
///     // Unions are always tagged
///     // Generics/templates are supported
///     union Result<T: type, E: type> {
///         ok: T,
///         err: E
///     }
///
///     enum Direction {
///         North,
///         South,
///         East,
///         West,
///     }
/// }
/// ```
fn random() {}
