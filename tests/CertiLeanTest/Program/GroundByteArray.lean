/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Ground

/-!
# The ground route on byte array constants

A byte array constant is a simple ground declaration whose global points to a static byte array
object (`lean_sarray_object`) with `m_rc = 0`, `m_other = 1`, the scalar array tag, `m_size` and
`m_capacity` the number of bytes, and the bytes of `m_data`, padded to a multiple of 8. The reader
`ToClight.pointerGroundValue?` reads it as `GroundValue.byteArray`, and `certify_ground` adds
`x.certified.ground` (`GroundRepresents.byteArray`: the memory of the program holds that byte array
object). The proofs behind it (`Certificate.groundValue?_represents`,
`Certificate.groundByteArrayObject_readback`) hold for every byte array object the reader reads;
the constants here are examples: three bytes up to 255, and nine bytes, whose padding is 7 bytes.

`ToClight.groundOf?` reads the byte array from the body of such a constant (an empty array, the
pushes of the boxed bytes and `ByteArray.mk`; `ToClight.groundPushes?`), and every run of the body
in the source model, whose step of `ByteArray.mk` allocates the byte array object
(`Source.Model.ByteArrayMkStep`), returns it, so the route also adds `x.certified.groundSource` and
`x.certified.groundRefines`.
-/

namespace CertiLeanTest.Program.GroundByteArray

open CertiLean.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram)

/-- Three bytes, the last one 255. -/
def bytes : ByteArray := ⟨#[1, 2, 255]⟩

/-- Nine bytes: the tail padding of `m_data` is 7 bytes. -/
def nineBytes : ByteArray := ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8]⟩

certify_ground bytes nineBytes

/-- The statement of `bytes.certified.ground`. -/
example : ∃ memory,
    initialMemory bytes.certified.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram bytes.certified.groundCertificate.program).findSymbol
            (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_GroundByteArray_bytes") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory (ofProgram bytes.certified.groundCertificate.program)
          word (.byteArray [1, 2, 255]) :=
  bytes.certified.ground

example : ∃ memory,
    initialMemory bytes.certified.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram bytes.certified.groundCertificate.program).findSymbol
            (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_GroundByteArray_nineBytes") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory (ofProgram bytes.certified.groundCertificate.program)
          word (.byteArray [0, 1, 2, 3, 4, 5, 6, 7, 8]) :=
  nineBytes.certified.ground

/-! The source reader reads both byte arrays: the route adds their `groundSource` and
`groundRefines`. -/

run_meta do
  let env ← Lean.getEnv
  for name in [`CertiLeanTest.Program.GroundByteArray.bytes.certified.groundSource,
      `CertiLeanTest.Program.GroundByteArray.nineBytes.certified.groundSource,
      `CertiLeanTest.Program.GroundByteArray.bytes.certified.groundRefines,
      `CertiLeanTest.Program.GroundByteArray.nineBytes.certified.groundRefines] do
    unless env.contains name do
      throwError "certify_ground bytes nineBytes: {name} is missing"

end CertiLeanTest.Program.GroundByteArray
