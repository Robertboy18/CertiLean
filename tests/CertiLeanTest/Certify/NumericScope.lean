/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Info
import Init.Data.String
import Lean.Data.PersistentArray
import Std.Http.Protocol.H1.Reader
import Std.Sync.StreamMap
import Std.Time.Internal.Bounded

/-!
# Numerical scopes retain the original argument positions

An unused type, proof or ordinary argument can precede or follow a used
argument. Display the checked input representations in original order,
even when the helper is called in the opposite order.
-/

namespace CertiLean.Tactic.Certify

open Lean Elab Command EndToEnd

-- A parameter used as the second header operand can come first in the source.
#guard Direct.inputScope 4 [(2, .natural), (1, .shiftExponent)] ==
  [.ignored, .shiftExponent, .natural, .ignored]

private def checkNumericInputs (n : Name) (expected : List TotalRepresentation) :
    CommandElabM Unit := do
  let env ← getEnv
  try
    let (c, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    let some scope := c.totalScope? | throwError "missing scope for {n}"
    unless scope.inputs == expected do
      throwError "unexpected input scope for {n}: {repr scope.inputs}"
  finally
    setEnv env

#guard_msgs in
run_cmd do
  checkNumericInputs `Std.Time.Internal.Bounded.LE.succ
    [.ignored, .ignored, .storedInteger, .ignored]
  checkNumericInputs `Std.Time.Internal.Bounded.LE.max
    [.ignored, .ignored, .integer, .integer]
  checkNumericInputs `Std.Http.Protocol.H1.Reader.remainingBytes [.ignored, .measuredFields]
  checkNumericInputs `Lean.PersistentArray.isEmpty [.ignored, .naturalField]
  checkNumericInputs `Std.StreamMap.isEmpty [.ignored, .ignored, .boxedCount]
  checkNumericInputs `String.Slice.Pos.ofStr [.naturalField, .natural, .ignored, .ignored]
  checkNumericInputs `String.Pos.Splits.rotateRight
    [.ignored, .natural, .ignored, .boxedCount, .ignored, .ignored]

end CertiLean.Tactic.Certify
