// What every program starts with: the names of the basic types, and the few
// operations that no expression of C says. It needs gcc or clang, and no header.
#pragma STDC FP_CONTRACT OFF
#define static_assert _Static_assert
#define NEVER __attribute__((noreturn, cold))
#define UNLIKELY(x) __builtin_expect(!!(x), 0)

typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef signed char i8;
typedef short i16;
typedef int i32;
typedef long long i64;
typedef float f32;
typedef double f64;
// Four floats in one register.
typedef f32 F4 __attribute__((vector_size(16)));

// An integer as large as a pointer, whose size comes before this.
#if WORD_BYTES == 4
typedef u32 W;
#else
typedef u64 W;
#endif
// Every pointer, and every function as a value.
typedef void *P;
// A value that takes no memory.
typedef struct {} Z;
// A pointer to a slice or a `str`, and how many elements it has.
typedef struct { P p; W n; } S;
// The first words of a vtable. The methods come after the id, which has 64 bits everywhere.
enum { DROP, SIZE, ALIGN, TYPE_ID };
// A name as the linker has it.
#define TEXT_(x) #x
#define TEXT(x) TEXT_(x)
#define SYMBOL(name) __asm__(TEXT(__USER_LABEL_PREFIX__) name)
// Where a check that may fail is written.
typedef struct { S file; u32 line, column; } Place;

// These call what the program declares for them: its trap handler, and its global
// allocator.
static NEVER void trap_with(u32 code, S message, const Place *at);
static inline P heap_alloc(W size, W align);
static inline void heap_free(P block, W size, W align);
static inline P heap_resize(P block, W size, W align, W new_size);

static NEVER void trap(u32 code, const Place *at) {
#define MESSAGE(text) {(P)text, sizeof text - 1}
    static const S messages[] = {
        MESSAGE("trap"), MESSAGE("integer overflow"), MESSAGE("division by zero"), MESSAGE("index out of range"),
        MESSAGE("`str` cut inside a character"), MESSAGE("out of memory"),
    };
    trap_with(code, messages[(code < 6) ? code : 0], at);
}

static_assert(sizeof(P) == WORD_BYTES, "a pointer is as large as on the target");
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "the lowest byte comes first");

// The value after `p`, which has the type `T`, and whose pointer `p` is not 0. It is called `own_`.
#ifdef __OPTIMIZE__
#define NOT_0(T, p, ...) ({ T own_ = (__VA_ARGS__); if (!(p)) __builtin_unreachable(); own_; })
#else
#define NOT_0(T, p, ...) (__VA_ARGS__)
#endif

// The bytes of `x` as a value of the type `T`, which is as large.
#define BITS(T, x) ({ __typeof__(x) from_ = (x); T to_; __builtin_memcpy(&to_, &from_, sizeof to_); to_; })
#define AT(T, p, at) (*(T *)((u8 *)(p) + (at)))
// The word `index` of the vtable `table`.
#define WORD(table, index) (((const W *)(table))[index])
#define ID(table) (*(const u64 __attribute__((aligned(sizeof(W)))) *)&WORD(table, TYPE_ID))

// A float as an integer: 0 for a NaN, and else the nearest. `least` and `past`
// are the least value and the one after the largest.
#define TO_INT(T, x, least, past, low, high) ({ \
    __typeof__(x) x_ = (x); \
    (x_ != x_) ? (T)0 : (x_ <= (least)) ? (low) : (x_ >= (past)) ? (high) : (T)x_; })

// The upper half of a product.
static inline u64 upper_half(u64 a, u64 b) {
#ifdef __SIZEOF_INT128__
    return (u64)(((unsigned __int128)a * b) >> 64);
#else
    u64 low = (u64)(u32)a * (u32)b;
    u64 first = ((a >> 32) * (u32)b) + (low >> 32);
    u64 second = ((u64)(u32)a * (b >> 32)) + (u32)first;
    return ((a >> 32) * (b >> 32)) + (first >> 32) + (second >> 32);
#endif
}

static inline u64 reverse_bits(u64 x) {
    x = ((x >> 1) & 0x5555555555555555ull) | ((x & 0x5555555555555555ull) << 1);
    x = ((x >> 2) & 0x3333333333333333ull) | ((x & 0x3333333333333333ull) << 2);
    x = ((x >> 4) & 0x0f0f0f0f0f0f0f0full) | ((x & 0x0f0f0f0f0f0f0f0full) << 4);
    return __builtin_bswap64(x);
}
