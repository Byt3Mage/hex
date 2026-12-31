
// What the functions for vectors need beside: the types that the compilers' own functions take, by
// how many bytes they have, and what each compiler has under a name of its own.
typedef u64 Q16 __attribute__((vector_size(16)));
typedef i8 S16 __attribute__((vector_size(16)));
#ifdef __x86_64__
typedef char C16 __attribute__((vector_size(16)));
typedef short H16 __attribute__((vector_size(16)));
typedef float F16 __attribute__((vector_size(16)));
typedef double D16 __attribute__((vector_size(16)));
typedef char C32 __attribute__((vector_size(32)));
typedef float F32 __attribute__((vector_size(32)));
typedef double D32 __attribute__((vector_size(32)));
typedef char C64 __attribute__((vector_size(64)));
#endif

// What gcc has under a name of its own, and what clang finds or calls otherwise
#ifdef __clang__
#define OF_GCC(gcc, clang) clang
#define TABLE_64(table, from) __builtin_ia32_pshufb512(table, from)
#define TABLE_16(table, from) \
    (__typeof__(from))__builtin_neon_vqtbl1q_v((S16)(table), (S16)(from), 48)
// The sums of bytes without a sign, or the largest byte where one is larger
#define ADD_16(x, y) __builtin_elementwise_add_sat(x, y)
#define ADD_32(x, y) __builtin_elementwise_add_sat(x, y)
#define ADD_64(x, y) __builtin_elementwise_add_sat(x, y)
#else
#define OF_GCC(gcc, clang) gcc
#define TABLE_64(table, from) __builtin_ia32_pshufb512_mask(table, from, (C64){}, -1)
#define TABLE_16(table, from) __builtin_aarch64_qtbl1v16qi_uuu(table, from)
#define ADD_16(x, y) __builtin_ia32_paddusb128((C16)(x), (C16)(y))
#define ADD_32(x, y) __builtin_ia32_paddusb256((C32)(x), (C32)(y))
#define ADD_64(x, y) __builtin_ia32_paddusb512_mask((C64)(x), (C64)(y), (C64){}, -1)
#endif

#define ANY_16(flags) ({ Q16 all_ = (Q16)(flags); (all_[0] | all_[1]) != 0; })
// The lowest bit of each of eight bytes, which have all bits or none, as eight bits
#define BITS_OF_8(bytes) ((((bytes) & 0x8040201008040201ull) * 0x0101010101010101ull) >> 56)

// `(x * y) + z`, rounded once. `name` is what gcc calls it.
#if __has_builtin(__builtin_elementwise_fma)
#define FMA(name, x, y, z) __builtin_elementwise_fma(x, y, z)
#else
#define FMA(name, x, y, z) name(x, y, z)
#endif
#define FMA_PS512(x, y, z) __builtin_ia32_vfmaddps512_mask(x, y, z, -1, 4)
#define FMA_PD512(x, y, z) __builtin_ia32_vfmaddpd512_mask(x, y, z, -1, 4)

