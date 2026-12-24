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

example (s : State) :
    box ImpureType.float32 (.scalar (.float32Bits 1)) s =
      some (s.allocate (.initialBoxedScalar .little (.float32Bits 1))) := by rfl

example (s : State) :
    box ImpureType.float (.scalar (.float32Bits 1)) s = none := by rfl

end CertiLeanTest.Certify.CellScalar
