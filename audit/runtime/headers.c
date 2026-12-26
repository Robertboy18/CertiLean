// HeaderBodies.lean emits scalar functions from the actual Clight terms and
// instantiates COMPARE. For wider words include each sign and shift boundary.
#include <lean/lean.h>
#include <stdio.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdint.h>

static unsigned bodies;
static unsigned long long checks;

static uint64_t sample(unsigned width, unsigned i) {
    if (width <= 8) return i;
    static const uint64_t edges[] = {
        0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65,
        INT8_MAX, INT16_MAX, INT32_MAX, INT64_MAX, UINT64_MAX
    };
    if (i < 3 * (sizeof(edges) / sizeof(*edges))) return edges[i / 3] + (i % 3) - 1;
    return UINT64_C(0x9e3779b97f4a7c15) * i;
}

#define COMPARE(name, arity, bits, args) do {                                  \
    _Static_assert(__builtin_types_compatible_p(__typeof__(&name),             \
        __typeof__(&model_##name)), #name " signature mismatch");              \
    ++bodies;                                                                  \
    unsigned count = (bits) <= 8 ? 256u : 96u;                                 \
    for (unsigned i = 0; i < count; ++i)                                       \
        for (unsigned j = 0; j < ((arity) == 1 ? 1u : count); ++j) {           \
            uint64_t x = sample(bits, i), y = sample(bits, j);                 \
            uint64_t actual = name args, model = model_##name args;            \
            ++checks;                                                          \
            if (actual != model) {                                             \
                fprintf(stderr, "%s(%llu,%llu) header %llu, model %llu\n",     \
                    #name, (unsigned long long)x, (unsigned long long)y,       \
                    (unsigned long long)actual, (unsigned long long)model);    \
                return 1;                                                      \
            }                                                                  \
        }                                                                      \
} while (0)

// Give each word a distinct value so that reading the wrong member is observable.
#define MEMBER(type, tag, field, offset, accessor) do {                       \
    _Static_assert(offsetof(type, field) == (offset), #field " offset");      \
    type *value = calloc(1, sizeof(type) + 128);                              \
    if (!value) return 2;                                                     \
    lean_object *obj = (lean_object *)value;                                  \
    lean_set_st_header(obj, tag, (tag) == LeanScalarArray);                   \
    value->m_size = 3;                                                       \
    value->m_capacity = 6;                                                   \
    if ((tag) == LeanString) ((lean_string_object *)obj)->m_length = 2;       \
    ++bodies;                                                                \
    ++checks;                                                                \
    if (accessor(obj) != value->field) {                                     \
        fprintf(stderr, "%s read the wrong field\n", #accessor);              \
        return 1;                                                            \
    }                                                                        \
    free(value);                                                             \
} while (0)

#include "header-generated.c"
