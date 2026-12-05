/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A program whose C file has a literal object: `main : IO UInt32 := pure (size greeting)`

The fixture of `audit/bridge/frontend/c7.sh` for `lake exe certify --compcert`. Lean 4.35
extracts the closed term `size greeting` of `main` (`main._closed_0`), whose initializer reads
`greeting._closed_0`, the string `"LeanCodegen"` as a simple ground declaration; the recording
of `main` holds both, and the transparent emitter writes the string as a static
`lean_string_object` with its text in the flexible array `m_data`. The initializer uses it, so
ccomp 3.18 rejects the C file and `--compcert` stops with the reason `literal outside ccomp's C`
(`LeanCodegenCertify.Literals.refuse?`). Without closed-term extraction the string is built at
run time (`lean_mk_string_unchecked`) and the C file has no literal object. The module imports
nothing, as `LeanCodegenTest.CompCert.Twice`.
-/

/-- A string, emitted as a static object. -/
def greeting : String := "LeanCodegen"

/-- The number of bytes of `s`; not inlined, so the generated C calls it. -/
@[noinline] def size (s : String) : UInt32 := s.utf8ByteSize.toUInt32

/-- The process entry point: the exit code is `size greeting = 11`. -/
def main : IO UInt32 := pure (size greeting)
