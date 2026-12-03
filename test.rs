#[host] fn print(x: f32);

const PI = 3.14159;

union Shape {
    circle: f32,
    rect: struct { w: f32, h: f32 }
}

fn area(s: Shape): f32 {
    match s {
        .{ circle: rad } => PI * rad * rad,
        .{ rect } => rect.w * rect.h,
    }
}

fn total(T: type(Copy), items: &[T], f: fn(T): f32): f32 {
    var sum = 0.0;
    for x in items { sum += f(*x); }
    sum
}

trait Shape {
    fn area(&self): f32;
}

struct Circle{radius: f32}
impl Shape for Circle {..}

struct Rect {w: f32, h: f32}
impl Shape for Rect {..}

fn main() {
    let shapes: &[&any(Shape)] = @alloc([
        @alloc(Circle{radius: 5.5})
        @alloc(Rect{w: 5.5, h: 7.8})
    ]);

    let sum = total(struct {x: f32, y: f32}, &[6, 7, 8], area)

    var sum = 0.0;

    for s in shapes {
        // Allowed because we have specified
        // the trait.
        sum += s.area();
    }
}

component Position {
    data: struct {x: f32, y: f32, z: f32}
    repr: Vec3,
}
