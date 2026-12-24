/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation

/-!
# `checkCoveredJoinsOn` on a reset block whose body resets a field local

Lean 4.35 compiles `setA o x := { o with i := { o.i with a := x } }` to two field reads `let i :=
o.0; let c := o.1` before a reset block of `o` whose body reads `let b := i.1` and declares the
reset block of `i`: its reuse switch on `i` holds the reuse switch on `o`, `return` follows, and
the `isShared i` switch comes before the `isShared o` switch (`checkResetNested`).

Each example below is one kernel evaluation (`decide +kernel`) of `checkCoveredJoinsOn` with
`resetCalls = true` and `whole = true` on the recorded impure body (`recording_of%`), in the
emitter context of the declaration, with the layouts of `Outer` at `o`, no calls, fuel 64, the
field layouts shown and the budget shown:
* with the layouts of `Inner` at the field `0` of `o`, it passes with budget 3 (the increments of
  `c`, `i` and `b` on the slow arms) and not with budget 2, so `CoveredJoinsReady.of_checkOn`
  gives `CoveredJoinsReadyWith` for the body, through the constructor `resetNested`;
* with no field layouts, the case of `checkCoveredJoins`, it does not pass: the layouts of `i`
  are not known.

These are one accepted example and two rejected ones; `checkResetNested_sound` and
`CoveredJoinsReady.of_checkOn` hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.ResetNestedCheck

/-- Two lists. -/
structure Inner where
  /-- The first list. -/
  a : List Nat
  /-- The second list. -/
  b : List Nat

/-- A pair of lists and a list. -/
structure Outer where
  /-- The pair of lists. -/
  i : Inner
  /-- The list. -/
  c : List Nat

/-- `o` with the first list `x` in its pair. -/
def setA (o : Outer) (x : List Nat) : Outer := { o with i := { o.i with a := x } }

/-- The layouts of `Outer` and `Inner`: one constructor with two object fields. -/
def pairLayouts : List ConstructorLayout := [⟨0, 2, 0, 0⟩]

/-- The emitter context of the declaration `d` of the recording `r`, when its function table
resolves. -/
def contextOf (r : Recording) (d : Decl .impure) : Option Direct.Context :=
  match resolved : Resolve.resolveFunctionTable r.emitEnvironment r.internalized.declarations
      r.otherModuleDeclarations with
  | .error _ => none
  | .ok functions =>
      some (FunctionContext.forDeclaration
        ((r.functionSection functions resolved).context r.runtime) d)

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkCoveredJoinsOn` with `resetCalls = true` and `whole = true` on the first
body of the recording `r`, in its emitter context, with the layouts `layouts` and the field
layouts `fields` of its parameters in order, no calls, fuel 64 and the budget `budget`, at the
parameters and the owned parameters. -/
def verdict (r : Recording) (layouts : List (Option (List ConstructorLayout)))
    (fields : List (Option (List (Nat × List ConstructorLayout)))) (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d with
      | .code code, some context =>
          let params := d.params.toList
          checkCoveredJoinsOn context (fun _ _ => none) true true budget (params.map (·.fvarId))
            (fun x => ((params.zip layouts).find? (·.1.fvarId == x)).bind (·.2))
            (fun x => ((params.zip fields).find? (·.1.fvarId == x)).bind (·.2))
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
            [] 64 code
      | _, _ => false

example : verdict (recording_of% setA) [some pairLayouts, none] [some [(0, pairLayouts)], none] 3 =
    true := by decide +kernel

example : verdict (recording_of% setA) [some pairLayouts, none] [some [(0, pairLayouts)], none] 2 =
    false := by decide +kernel

example : verdict (recording_of% setA) [some pairLayouts, none] [none, none] 3 = false := by
  decide +kernel

end CertiLeanTest.Heap.ResetNestedCheck
