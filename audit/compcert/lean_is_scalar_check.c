/*
  Target-machine check of the two transitions of IsScalarRuntimeLayer.Call
  with objects from the real Lean runtime: every boxed scalar is odd and the
  helper returns 1; every constructor, string and large array from the Lean
  allocators sits at a multiple of 8 and the helper returns 0.

  With a Lean 4.35.0 toolchain whose include/lean/lean.h carries
  lean_is_scalar_adapted.patch:

    cc -fPIC -DLEAN_COMPCERT -I <toolchain>/include -c \
      lean_is_scalar_compcert.c lean_is_scalar_check.c
    <toolchain>/bin/leanc lean_is_scalar_check.o lean_is_scalar_compcert.o \
      -o lean_is_scalar_check
    ./lean_is_scalar_check
*/
#include <lean/lean.h>
#include <stdio.h>

void lean_initialize_runtime_module(void);

int main(void) {
    lean_initialize_runtime_module();
    unsigned long bad = 0, objects = 0, scalars = 0;
    for (size_t n = 0; n < 100000; n++) {
        lean_object * s = lean_box(n);
        if (lean_is_scalar(s) != 1 || ((size_t)s & 1) != 1) bad++;
        scalars++;
    }
    if (lean_is_scalar(lean_box(LEAN_MAX_SMALL_NAT)) != 1) bad++;
    scalars++;
    for (unsigned k = 0; k < 64; k++) {
        for (unsigned fields = 0; fields < 12; fields++) {
            lean_object * c = lean_alloc_ctor(k % 200, fields, (k * 8) % 64);
            for (unsigned i = 0; i < fields; i++) lean_ctor_set(c, i, lean_box(i));
            if (lean_is_scalar(c) != 0 || ((size_t)c % 8) != 0) bad++;
            objects++;
            lean_object * str = lean_mk_string("adapted header");
            if (lean_is_scalar(str) != 0 || ((size_t)str % 8) != 0) bad++;
            objects++;
            lean_object * big = lean_alloc_array(0, 4096 + 512 * fields);
            if (lean_is_scalar(big) != 0 || ((size_t)big % 8) != 0) bad++;
            objects++;
            lean_dec(c);
            lean_dec(str);
            lean_dec(big);
        }
    }
    printf("scalars=%lu objects=%lu bad=%lu\n", scalars, objects, bad);
    return bad != 0;
}
