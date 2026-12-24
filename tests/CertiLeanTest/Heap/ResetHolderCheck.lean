/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck
import CertiLean.Simulation.Concrete.Body.Covered.ScalarCasesCheck
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLeanTest.Heap.ResetNestedCheck

/-!
# `checkResetHolder` on a reset block whose body reads two fields of a field local

Lean 4.35 compiles `setA o x := { o with i := { o.i with a := x } }`, with `i` of three object
fields, to two field reads `let i := o.0; let c := o.1` before a reset block of `o` whose body
reads `let b := i.1; let d := i.2` and declares the reset block of `i`: its reuse switch on `i`
holds the reuse switch on `o`, and `return` follows.

Each example below is one kernel evaluation (`decide +kernel`) on the recorded impure body
(`recording_of%`), in the emitter context of the declaration, with no calls and fuel 64:
* `checkResetHolder` on the reset block of `o` (held fields `c` and `i` at positions `1` and `0`,
  the layouts shown at `i`) passes with budget 4 (the increments of `c`, `i`, `d` and `b` on the
  slow arms) and not with budget 3, so `checkResetHolder_sound` gives `CoveredJoinsReadyWith`
  for the block, through the constructor `resetReuseNestedHeld` (no held step);
* with layouts of two object fields at `i`, it does not pass: the reads and the released field do
  not cover the fields of `i`;
* `checkResetNested` (one read of `i` only) does not pass on the same block, but
  `checkCoveredJoinsOn` passes on the whole body at budget 8 (the field layouts of `i` given at
  `o`), as its reset prefix calls `checkResetHolder` at `resetCalls = true`;
* `setFirst`, the same update of a record whose outer structure also has a `Bool` field, is
  rejected by `checkScalarCasesWith` at every budget up to 8: the scalar route takes no field
  layouts, so no nested reset block passes there.

These are two accepted examples and four rejected ones; `checkResetHolder_sound` holds for every
program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.ResetNestedCheck (contextOf verdict)

namespace CertiLeanTest.Heap.ResetHolderCheck

/-- Three lists. -/
structure Inner where
  /-- The first list. -/
  a : List Nat
  /-- The second list. -/
  b : List Nat
  /-- The third list. -/
  d : List Nat

/-- Three lists and a list. -/
structure Outer where
  /-- The three lists. -/
  i : Inner
  /-- The list. -/
  c : List Nat

/-- `o` with the first list `x` in its three lists. -/
def setA (o : Outer) (x : List Nat) : Outer := { o with i := { o.i with a := x } }

/-- The layouts of `Inner`: one constructor with three object fields. -/
def innerLayouts : List ConstructorLayout := [⟨0, 3, 0, 0⟩]

/-- One constructor with two object fields (the layouts of `Outer`). -/
def pairLayouts : List ConstructorLayout := [⟨0, 2, 0, 0⟩]

/-- Two lists and a flag. -/
structure Flagged where
  /-- The two lists. -/
  i : CertiLeanTest.Heap.ResetNestedCheck.Inner
  /-- The list. -/
  c : List Nat
  /-- The flag. -/
  flag : Bool

/-- `o` with the first list `x` in its two lists. -/
def setFirst (o : Flagged) (x : List Nat) : Flagged := { o with i := { o.i with a := x } }

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkScalarCasesWith` with `resetCalls = true` and `arms = true` on the first
body of the recording `r`, in its emitter context, with the layouts `layouts` of its parameters in
order, no calls, fuel 64 and the budget `budget`, at the parameters and the owned parameters. -/
def scalarVerdict (r : Recording) (layouts : List (Option (List ConstructorLayout)))
    (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d with
      | .code code, some context =>
          let params := d.params.toList
          checkScalarCasesWith context (fun _ _ => none) true budget (params.map (·.fvarId))
            (fun x => ((params.zip layouts).find? (·.1.fvarId == x)).bind (·.2))
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
            [] 64 code true
      | _, _ => false

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkResetHolder` (`nested = false`) or `checkResetNested` (`nested = true`)
on the reset block of the first body of the recording `r` after its two field reads, in its
emitter context, with no calls, fuel 64, the budget `budget`, the owned parameters other than
the first, the held fields `c` and `i` at positions `1` and `0`, and the layouts `layouts` at
`i`. -/
def holderVerdict (nested : Bool) (r : Recording) (layouts : List ConstructorLayout)
    (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d, d.params.toList with
      | .code (.let i (.let c (.jp decl next))), some context, o :: _ =>
          let params := d.params.toList
          let owned := (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
            (params.map (·.fvarId))).erase o.fvarId
          if nested then
            checkResetNested context (fun _ _ => none) budget 64 o.fvarId owned
              [c.fvarId, i.fvarId] [1, 0] [] [(i.fvarId, layouts)] decl next
          else
            checkResetHolder context (fun _ _ => none) budget 64 o.fvarId owned
              [c.fvarId, i.fvarId] [1, 0] [] [(i.fvarId, layouts)] decl next
      | _, _, _ => false

example : holderVerdict false (recording_of% setA) innerLayouts 4 = true := by decide +kernel

example : holderVerdict false (recording_of% setA) innerLayouts 3 = false := by decide +kernel

example : holderVerdict false (recording_of% setA) pairLayouts 4 = false := by decide +kernel

example : holderVerdict true (recording_of% setA) innerLayouts 8 = false := by decide +kernel

example : verdict (recording_of% setA) [some pairLayouts, none]
    [some [(0, innerLayouts)], none] 8 = true := by decide +kernel

example : (List.range 9).all (fun budget =>
    !scalarVerdict (recording_of% setFirst) [some [⟨0, 2, 0, 1⟩], none] budget) = true := by
  decide +kernel

end CertiLeanTest.Heap.ResetHolderCheck
