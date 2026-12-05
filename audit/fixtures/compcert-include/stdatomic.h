#ifndef LEANCODEGEN_COMPCERT_STDATOMIC_H
#define LEANCODEGEN_COMPCERT_STDATOMIC_H

/*
 * CompCert 3.18 defines __STDC_NO_ATOMICS__ and does not parse the GCC
 * stdatomic.h implementation.  Lean 4.35.0 nevertheless uses the C11
 * spelling in lean.h.  Keep the object representation visible to CompCert
 * and expose the only operation used by that pinned header as a named
 * external semantic boundary.  The sequentially consistent accesses in the
 * lean_internal_*_rc helpers are compiled only when LEAN_TSAN is defined,
 * which never happens outside ThreadSanitizer builds.
 */
#define _Atomic(type) type

typedef enum {
  memory_order_relaxed = 0
} memory_order;

extern int leancodegen_compcert_atomic_fetch_sub_int(
    volatile int *object,
    int operand,
    memory_order order);

#define atomic_fetch_sub_explicit(object, operand, order) \
  leancodegen_compcert_atomic_fetch_sub_int(                   \
      (volatile int *)(object), (int)(operand), (order))

#endif
