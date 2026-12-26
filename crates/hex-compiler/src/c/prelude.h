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
typedef unsigned __int128 u128;
typedef signed char i8;
typedef short i16;
typedef int i32;
typedef long long i64;
typedef __int128 i128;
typedef float f32;
typedef double f64;

// Every pointer, and every function as a value.
typedef void *P;
// A value that takes no memory.
typedef struct {} Z;
// A pointer to a slice or a `str`, and how many elements it has.
typedef struct { P p; u64 n; } S;
// The words of a vtable before the methods.
enum { DROP, SIZE, ALIGN, TYPE_ID, METHODS };
// A name as the linker has it.
#define TEXT_(x) #x
#define TEXT(x) TEXT_(x)
#define SYMBOL(name) __asm__(TEXT(__USER_LABEL_PREFIX__) name)
// Where a check that may fail is written.
typedef struct { S file; u32 line, column; } Place;

// These call what the program declares for them: its trap handler, and its global
// allocator.
static NEVER void trap_with(u32 code, S message, const Place *at);
static inline P heap_alloc(u64 size, u64 align);
static inline void heap_free(P block, u64 size, u64 align);
static inline P heap_resize(P block, u64 size, u64 align, u64 new_size);

static NEVER void trap(u32 code, const Place *at) {
#define MESSAGE(text) {(P)text, sizeof text - 1}
    static const S messages[] = {
        MESSAGE("trap"), MESSAGE("integer overflow"), MESSAGE("no value"), MESSAGE("index out of range"),
        MESSAGE("`str` cut inside a character"), MESSAGE("out of memory"), MESSAGE("division by zero"),
    };
    trap_with(code, messages[(code < 7) ? code : 0], at);
}

static_assert(sizeof(P) == 8, "a pointer has 8 bytes");
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "the lowest byte comes first");

// The bytes of `x` as a value of the type `T`, which is as large.
#define BITS(T, x) ({ __typeof__(x) from_ = (x); T to_; __builtin_memcpy(&to_, &from_, sizeof to_); to_; })
#define AT(T, p, at) (*(T *)((u8 *)(p) + (at)))
// The word `index` of the vtable `table`.
#define WORD(table, index) (((const u64 *)(table))[index])

// A float as an integer: 0 for a NaN, and else the nearest. `least` and `past`
// are the least value and the one after the largest.
#define TO_INT(T, x, least, past, low, high) ({ \
    __typeof__(x) x_ = (x); \
    (x_ != x_) ? (T)0 : (x_ <= (least)) ? (low) : (x_ >= (past)) ? (high) : (T)x_; })

static inline u64 reverse_bits(u64 x) {
    x = ((x >> 1) & 0x5555555555555555ull) | ((x & 0x5555555555555555ull) << 1);
    x = ((x >> 2) & 0x3333333333333333ull) | ((x & 0x3333333333333333ull) << 2);
    x = ((x >> 4) & 0x0f0f0f0f0f0f0f0full) | ((x & 0x0f0f0f0f0f0f0f0full) << 4);
    return __builtin_bswap64(x);
}
