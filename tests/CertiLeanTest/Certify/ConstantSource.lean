/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-! # Imported scalar and array constants -/

namespace CertiLeanTest.Certify.FilledConstants

/-- An ordinary scalar global defined in another module. -/
@[noinline] def importedWord : UInt64 := 9

/-- Recompilation includes the static array and its pointer global. -/
@[noinline] def importedArray : Array Nat := #[]

end CertiLeanTest.Certify.FilledConstants
