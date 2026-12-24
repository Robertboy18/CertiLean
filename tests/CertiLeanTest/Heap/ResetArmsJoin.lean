/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck
import CertiLeanTest.Heap.ScalarCasesJoins

/-!
# Reset blocks with two local join points

Lean 4.35 compiles `flipXor` below, on the reference `Ref` of
`CertiLeanTest.Heap.ScalarCasesJoins`, a structure update whose new scalar field depends on the
old one and on an argument, to a reset block whose body declares two join points before byte
`cases` arms: `jp resetjp _x isShared := (jp keep := (let _x.5 := 1; jp reusejp z := (sset
z[1, 0] := _x.5; return z); cases isShared ...); jp delete := (let _x.10 := 0; let a := ctor gate;
sset a[1, 0] := _x.10; return a); cases invert | false => cases inv (false => del _x; goto delete
| true => goto keep) | true => ...)`, after the field reads `let gate := r.0; let invert :=
sproj[1, 0] r`.

`armsVerdict` is one kernel evaluation (`decide +kernel`) of `checkResetArmsBlock` on the first
join point of the recorded impure body, after its field reads of the first parameter, with the
other owned parameters, no calls and fuel 64. `flipXor` passes it with budget 1 (the increment of
the slow arm) and not with budget 0: the arms pass `checkResetArms`, the body of `keep` passes
`checkResetBlock` at `resetCalls = true` and the fresh body of `delete` passes `checkCoveredBody`.
`checkResetArmsBlock_sound` makes such a block `CoveredJoinsReadyWith` through the constructor
`resetArms`, for every program.

The validator runs `checkResetArmsBlock` after the scalar field reads of a reset prefix at
`resetCalls = true` and `arms = true`: `scalarVerdictWith true`, the evaluation of
`checkScalarJoinsWith` at `resetCalls = true` and `arms = true`, accepts `flipXor` with budget 1
and rejects it with budget 0, and at `resetCalls = false` it rejects `flipXor` with every budget
shown. certify takes `flipXor` by the
covered route with the scalar join check (before, it rejected it at the reset block). These
verdicts are examples; the soundness theorems hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.CoveredResetScalar (scalarVerdictWith)
open CertiLeanTest.Heap.ScalarCasesJoins (Ref refLayouts)

namespace CertiLeanTest.Heap.ResetArmsJoin

/-- The reference `r` with its inversion flipped by `inv`. -/
def flipXor (r : Ref) (inv : Bool) : Ref := { r with invert := inv ^^ r.invert }

/-- The first join point of `code` and its continuation, after `let`s, with the object field reads
of `x` among them, the last one first, as `checkResetPrefix` collects them. -/
def resetBlockOf (x : FVarId) :
    Code .impure → List (FVarId × Nat) →
      Option (List (FVarId × Nat) × FunDecl .impure × Code .impure)
  | .let declaration next, reads =>
      match declaration.value with
      | .oproj index objectId =>
          resetBlockOf x next
            (if objectId == x then (declaration.fvarId, index) :: reads else reads)
      | _ => resetBlockOf x next reads
  | .jp decl next, reads => some (reads, decl, next)
  | _, _ => none

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkResetArmsBlock` on the first join point of the first body of the recording
`r`, in its emitter context, with no calls, fuel 64 and the budget `budget`, for its first parameter
`x`, the other owned parameters and the field reads of `x` before the join point, with no field
left unread. -/
def armsVerdict (r : Recording) (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, CertiLeanTest.Heap.CoveredJoinsCheck.contextOf r d, d.params.toList with
      | .code code, some context, parameter :: _ =>
          let params := d.params.toList
          let x := parameter.fvarId
          let owned :=
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
              (params.map (·.fvarId))).erase x
          match resetBlockOf x code [] with
          | some (reads, decl, next) =>
              checkResetArmsBlock context (fun _ _ => none) budget 64 x owned (reads.map Prod.fst)
                (reads.map Prod.snd) [] decl next
          | none => false
      | _, _, _ => false

example : armsVerdict (recording_of% flipXor) 1 = true := by decide +kernel

example : armsVerdict (recording_of% flipXor) 0 = false := by decide +kernel

example : scalarVerdictWith true (recording_of% flipXor) [some refLayouts, none] 1 = true := by
  decide +kernel

example : scalarVerdictWith true (recording_of% flipXor) [some refLayouts, none] 0 = false := by
  decide +kernel

example : scalarVerdictWith false (recording_of% flipXor) [some refLayouts, none] 4 = false := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flipXor

/-- `refines` of `flipXor` is the claim of the covered route with the scalar join check, at budget
1 and the layouts of `Ref` at `r`. -/
example : CoveredScalarJoinsEntryRefines
    (flipXor.certified.input.headerProgram flipXor.certified.inline_closure)
    (flipXor.certified.input.headerRuntime flipXor.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [flipXor.certified.input.declaration]))
    [flipXor.certified.input.declaration] flipXor.certified.input.declaration
    flipXor.certified.input.function 1 flipXor.certified.layouts :=
  flipXor.certified.refines

end CertiLeanTest.Heap.ResetArmsJoin
