/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.Source.Negative
import CertiLeanExamples.Source.Corpus.Arith
import CertiLeanExamples.Source.Corpus.IsEven
import CertiLeanExamples.Source.Corpus.EvenM
import CertiLeanExamples.Source.Corpus.JpEx
import CertiLeanExamples.Source.Corpus.Pow3

/-!
# Tests for the top-half guard and the pinned certificates

The guard is kernel-evaluable (`by decide`), rejects duplicate names, externs outside the primNames
and declarations named like a modeled extern, reads the bodies of join points, rejects a join point
whose body jumps to itself and a jump to an unbound join point, and accepts the recorded corpus
programs. The pinned-ABI regression (`negAbi_check`) is a `Check` against a different ABI, and
`v2_rejects_check` refutes the same proposition at the pinned ABI. The top half of each corpus
certificate (`Model.Certificate.topHalf` at it) is an example: a closed run of the recorded root
on `lean_box(0)` from the empty state that returns `boolVal (decide p)`.
-/

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Source

namespace CertiLeanTest.Source

/-- Duplicate declaration names are rejected. -/
example : Guard.check ⟨[Negative.retDecl, Negative.retDecl], []⟩ = false := by decide

/-- A primitive outside `Source.primNames` is rejected. -/
example : Guard.check ⟨[Negative.retDecl], [``Nat.pow]⟩ = false := by decide

/-- A declaration named like a modeled extern is rejected, even when `prims` is empty. -/
example : Guard.check Negative.clashProgram = false := by decide

/-- The same declaration under a name outside `Source.primNames` is accepted: the rejection above
comes from the name alone. -/
example : Guard.check ⟨[{ Negative.clashDecl with name := `addLike }], []⟩ = true := by decide

/-- A declaration named like an extern that the program lists is rejected. -/
example : Guard.check ⟨[Negative.clashDecl], [``UInt32.add]⟩ = false := by decide

/-- The recorded `jpEx 7 = 3` program, whose `Nat.mul` calls occur only in the body of its join
point, is rejected when `Nat.mul` is not among its externs: the guard reads join-point bodies. -/
example : Guard.check ⟨Corpus.JpExCheck.programJpEx7.decls,
    [``Nat.add, ``Nat.sub, ``Nat.decLt, ``Nat.decEq]⟩ = false := by decide

/-- With `Nat.mul` among its externs the same program passes the guard. -/
example : Guard.check Corpus.JpExCheck.programJpEx7 = true := Corpus.JpExCheck.programJpEx7_guard

/-- A one-declaration program whose body binds the join point `_uniq.2` with parameter `_uniq.3`
and body `jpBody`, then jumps to it with the parameter `_uniq.1`. -/
def jpProgram (jpBody : Code .impure) : Program :=
  ⟨[{ name := `jpRoot
      levelParams := []
      type := .const ``UInt8 []
      params := #[⟨uniqFVarId 1, `u, .const ``UInt8 [], false⟩]
      value := .code (.jp
        (.mk (uniqFVarId 2) `jp #[⟨uniqFVarId 3, `y, .const ``UInt8 [], false⟩] (.const ``UInt8 [])
          jpBody)
        (.jmp (uniqFVarId 2) #[.fvar (uniqFVarId 1)]))
      inlineAttr? := none }], []⟩

/-- A join point whose body jumps to itself is rejected (`JoinScoped`). -/
example : Guard.check (jpProgram (.jmp (uniqFVarId 2) #[.fvar (uniqFVarId 3)])) = false := by decide

/-- The same join point with a body that returns its parameter is accepted: the rejection above
comes from the self-jump alone. -/
example : Guard.check (jpProgram (.return (uniqFVarId 3))) = true := by decide

/-- A jump to a join point that no enclosing `jp` binds is rejected. -/
example : Guard.check ⟨[{ Negative.retDecl with value := .code (.jmp (uniqFVarId 9) #[]) }], []⟩ =
    false := by decide

/-- The recorded `isEven 10` program passes the guard. -/
example : Guard.check Corpus.IsEvenCheck.program10 = true := Corpus.IsEvenCheck.program10_guard

/-- A program that passes the guard is well formed and in the fragment. -/
example : Corpus.IsEvenCheck.program10.WF ∧ Corpus.IsEvenCheck.program10.InFragment :=
  Guard.check_sound Corpus.IsEvenCheck.program10_guard

/-- The regression test of the pinned ABI: a check of `False` exists at a different ABI. -/
example : Check Model.frame Model.prim Negative.negAbi Negative.retProgram Negative.retDecl False :=
  Negative.negAbi_check

/-- At the pinned ABI no check of `False` exists for `retProgram`. -/
example (K : Check Model.frame Model.prim Model.abi Negative.retProgram Negative.retDecl False) :
    False :=
  Negative.v2_rejects_check K

/-- The top half for `isEven 10`: the compiled root returns `decide (isEven 10 = true)`. -/
example : ∃ r s', closedCall Corpus.IsEvenCheck.program10.decls Model.prim Model.enter
    Model.leave Corpus.rootIsEven10.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.isEven 10 = true)) :=
  Corpus.IsEvenCheck.certificate10.topHalf

/-- The top half for `isEven 7` returns `false`: a certificate of a false proposition is a
translation certificate, not a proof of it. -/
example : ∃ r s', closedCall Corpus.IsEvenCheck.program7.decls Model.prim Model.enter Model.leave
    Corpus.rootIsEven7.impure.name [.tagged 0] Runtime.State.empty s' r ∧ r = Model.boolVal false :=
  Corpus.IsEvenCheck.certificate7.topHalf

/-- The top half for `count 10`: the compiled root returns `decide (count 10 = 10)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programCount10.decls Model.prim Model.enter
    Model.leave Corpus.rootCount10.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.count 10 = 10)) :=
  Corpus.ArithCheck.certificateCount10.topHalf

/-- The top half for `count 0`: the compiled root returns `decide (count 0 = 0)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programCount0.decls Model.prim Model.enter
    Model.leave Corpus.rootCount0.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.count 0 = 0)) :=
  Corpus.ArithCheck.certificateCount0.topHalf

/-- The top half for `sumTo 100`: the compiled root returns `decide (sumTo 100 = 5050)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programSumTo100.decls Model.prim Model.enter
    Model.leave Corpus.rootSumTo100.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.sumTo 100 = 5050)) :=
  Corpus.ArithCheck.certificateSumTo100.topHalf

/-- The top half for the bounds of `count 3`: the compiled root returns
`decide (2 ≤ count 3 ∧ count 3 < 5)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programCountBounds.decls Model.prim Model.enter
    Model.leave Corpus.rootCountBounds.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (2 ≤ Corpus.count 3 ∧ Corpus.count 3 < 5)) :=
  Corpus.ArithCheck.certificateCountBounds.topHalf

/-- The top half for `subOne (addOne (2 ^ 64))`: the compiled root, whose literal
`18446744073709551616` is evaluated by the MPZ rule, returns
`decide (subOne (addOne (2 ^ 64)) = 2 ^ 64)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programSubOneAddOne.decls Model.prim Model.enter
    Model.leave Corpus.rootSubOneAddOne.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.subOne (Corpus.addOne (2 ^ 64)) = 2 ^ 64)) :=
  Corpus.ArithCheck.certificateSubOneAddOne.topHalf

/-- The top half for the mutually recursive `evenM 7`: the compiled root returns
`decide (evenM 7 = false)`. -/
example : ∃ r s', closedCall Corpus.EvenMCheck.programEvenM7.decls Model.prim Model.enter
    Model.leave Corpus.rootEvenM7.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.evenM 7 = false)) :=
  Corpus.EvenMCheck.certificateEvenM7.topHalf

/-- The top half for `jpEx 7`, through a join point: the compiled root returns
`decide (jpEx 7 = 3)`. -/
example : ∃ r s', closedCall Corpus.JpExCheck.programJpEx7.decls Model.prim Model.enter
    Model.leave Corpus.rootJpEx7.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.jpEx 7 = 3)) :=
  Corpus.JpExCheck.certificateJpEx7.topHalf

/-- The top half for `pow3 5`: the compiled root returns `decide (pow3 5 = 243)`. -/
example : ∃ r s', closedCall Corpus.Pow3Check.programPow3.decls Model.prim Model.enter
    Model.leave Corpus.rootPow3.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.pow3 5 = 243)) :=
  Corpus.Pow3Check.certificatePow3.topHalf

/-- A guard-accepted corpus program satisfies the fragment predicate. -/
example : Corpus.ArithCheck.programCount10.InFragment :=
  (Guard.check_sound Corpus.ArithCheck.programCount10_guard).2

end CertiLeanTest.Source
