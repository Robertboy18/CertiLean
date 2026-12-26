/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Main
import CertiLeanTest.Certify.Elaboration

/-!
# certify proves the total correctness of a loop

certify decides a function in an environment of its own, into which it copies the function from the
module. The constant alone is not enough for a loop, a well-founded recursion whose calls are self
tail calls: the call route needs the mark of a definition by recursion and the unfold equation,
which Lean notes beside the constant. When the copy left them out, certify gave no
`f.certified.total` for a loop, nor for a function that calls one, and named a wrong reason (the
loop `is not defined by recursion`), while `certilean f` in the module proved the theorem.

Each check elaborates the text of a module as certify does (`elaborateText`) and decides its functions
one after the other as certify does (`generateVerdict` in `certifyingEnvironment`). In the second
text, a `module`, the unfold equation and the decreasing theorem of `sumDown` have private names, since
the module does not export the body of the loop. `drain` has no decreasing theorem of its own in either
text: its proof is the application of a lemma, which Lean leaves in the recursion.
-/

namespace CertiLeanTest.Certify.CopiedLoops

open Lean Elab CertiLeanCertify CertiLean.Tactic.Certify

/-- A loop, a function that calls it and a second loop, as the text of a module that begins with `header`
and declares them with the modifier `modifier`. -/
def loopText (header modifier : String) : String := s!"{header}

namespace Loops

/-- The sum of `acc` and the numbers from `1` to `x`. -/
@[noinline] {modifier}def sumDown (x acc : UInt8) : UInt8 :=
  if _h : x = 0 then acc else sumDown (x - 1) (acc + x)
termination_by x.toNat
decreasing_by
  have : x.toNat ≠ 0 := fun e => _h (UInt8.toNat_inj.mp (by simpa using e))
  rw [UInt8.toNat_sub_of_le] <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

/-- The loop from `1`. -/
{modifier}def sumFrom (x : UInt8) : UInt8 := sumDown x 1

/-- The number before `x`, which is not zero, is smaller. -/
{modifier}theorem pred_lt \{x : UInt8} (h : x ≠ 0) : (x - 1).toNat < x.toNat := by
  have : x.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.mp (by simpa using e))
  rw [UInt8.toNat_sub_of_le] <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

/-- A loop that ends by a lemma. -/
@[noinline] {modifier}def drain (x : UInt8) : UInt8 :=
  if h : x = 0 then 7 else drain (x - 1)
termination_by x.toNat
decreasing_by exact pred_lt h

end Loops
"

/-- Check that certify proves the total correctness of the functions of `loopText header modifier`, from no
axiom beyond the three standard ones, and that `equation` is the unfold equation of the loop in the
module. -/
unsafe def checkLoops (header modifier : String) (equation : Name) : IO Unit := do
  let text := loopText header modifier
  let elaborated ← Elaboration.elaborateText commandLineOptions text
  let moduleEnv := elaborated.state.env
  unless moduleEnv.contains equation do
    throw <| IO.userError s!"the unfold equation of the loop is not {equation}"
  let context : CertiLeanCertify.Context :=
    { fileName := "<text>", fileMap := text.toFileMap, options := Elab.async.set {} false }
  let copied ← IO.mkRef {}
  let adapted ← IO.mkRef {}
  let mut certifying ← certifyingEnvironment moduleEnv.header context.options
  for name in [`Loops.sumDown, `Loops.sumFrom, `Loops.drain] do
    let (verdict, env?) ← generateVerdict context moduleEnv { controlled := elaborated.controlled }
      (some certifying) copied adapted name (stage := .whole)
    let .certified certified := verdict | throw <| IO.userError s!"{name} is not certified"
    let some total := certified.total?
      | throw <| IO.userError s!"no total correctness of {name}: {certified.totalReason?}"
    let some env := env? | throw <| IO.userError "no environment after the decision"
    let (axioms, _) ← context.run env (collectAxioms total)
    unless axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throw <| IO.userError s!"{total} depends on {axioms}"
    certifying := env

run_cmd Command.liftCoreM do
  checkLoops "import Init" "" `Loops.sumDown.eq_def

run_cmd Command.liftCoreM do
  checkLoops "module\n\npublic import Init" "public " <|
    mkPrivateNameCore `Text `Loops.sumDown.eq_def

end CertiLeanTest.Certify.CopiedLoops
