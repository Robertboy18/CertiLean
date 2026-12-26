import CertiLean.EndToEnd.Closing.Route.CellReplay

/-! # Scalar exports and boxed values during initializer replay -/

namespace CertiLeanTest.Certify.CellScalar

open CertiLean.EndToEnd.CellReplay CertiLean.Runtime Lean.Compiler.LCNF

-- The row accepts a 64-bit argument and returns a scalar in the same state.
example (s : State) :
    externalCall ``Float.ofBits [.scalar (.uint64 0x3ff0000000000000)] s =
      some (s, .scalar (.floatBits 0x3ff0000000000000)) := by rfl

example (s : State) :
    externalCall ``Float32.ofBits [.scalar (.uint64 0)] s = none := by rfl

-- Two hashes of one width have a mix. Words of different widths have none.
example (s : State) (a b : UInt64) :
    externalCall ``mixHash [.scalar (.uint64 a), .scalar (.uint64 b)] s =
      some (s, .scalar (.uint64 (CertiLean.EmitC.ToClight.mixHash64 a b))) := by rfl

example (s : State) (a b : UInt32) :
    externalCall ``mixHash32 [.scalar (.uint32 a), .scalar (.uint32 b)] s =
      some (s, .scalar (.uint32 (CertiLean.EmitC.ToClight.mixHash32 a b))) := by rfl

example (s : State) (a : UInt64) (b : UInt32) :
    externalCall ``mixHash [.scalar (.uint64 a), .scalar (.uint32 b)] s = none := by rfl

example (s : State) (a b : UInt64) :
    externalCall ``mixHash32 [.scalar (.uint64 a), .scalar (.uint64 b)] s = none := by rfl

example (s : State) :
    box ImpureType.float32 (.scalar (.float32Bits 1)) s =
      some (s.allocate (.initialBoxedScalar .little (.float32Bits 1))) := by rfl

example (s : State) :
    box ImpureType.float (.scalar (.float32Bits 1)) s = none := by rfl

end CertiLeanTest.Certify.CellScalar
