/*
  Out-of-line lean_is_scalar for programs whose lean.h is compiled with
  -DLEAN_COMPCERT (lean_is_scalar_adapted.patch).

  Compile this file with the system C compiler, not with CompCert, and link
  the object with the CompCert-compiled program. CompCert sees only the
  declaration in lean.h and treats every call as the external function
  EF_external "lean_is_scalar". The relation that call is assumed to satisfy
  is IsScalarRuntimeLayer.Call in the Lean development: an odd integer
  returns 1, a pointer at an even offset returns 0, memory is unchanged.
*/
#include <lean/lean.h>

#ifndef LEAN_COMPCERT
#error "compile with -DLEAN_COMPCERT so that lean.h declares lean_is_scalar"
#endif

uint8_t lean_is_scalar(lean_object * o) {
    return ((size_t)(o) & 1) == 1;
}
