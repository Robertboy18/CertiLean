/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Heap.ResetNestedCheck

/-!
# Reset blocks with a scalar literal after a boxed scalar

Lean 4.35 compiles a structure update that writes a nullary constructor to an object field and a
constant to a scalar field, as `close` below (`{ s with output := [], closed := true }`), to a reset
block whose body binds the boxed scalar `[]`, then the scalar literal, before the reuse join point:
`jp resetjp _x isShared := (let n := []; let b := 1; jp reusejp z := (sset z[2, 0] := b;
return z); cases isShared | false => oset _x [1] := n; goto reusejp _x | true =>
let c := ctor input n; goto reusejp c)`. The constructor and literal `let`s at the head of the
body (`resetLets`) stop at the boxed scalar; `resetHeldSteps` takes the boxed scalar and then the
scalar literal (`ResetHeldReady.scalarLiteral`: an unboxed scalar literal whose local none of the
owned locals, the token, the flag and the masked locals names; the local is not owned), so the
block is the constructor `CoveredJoinsReadyWith.resetReuseHeld`.

`verdict` (of `CertiLeanTest.Heap.ResetNestedCheck`, one kernel evaluation of
`checkCoveredJoinsOn` at `resetCalls = true`) takes `close` with budget 1 (the increment of the
slow arm) and not with budget 0. Since `close` stores a scalar field, certify takes it by the
scalar joins route at that budget: `f.certified.refines` is `CoveredScalarJoinsEntryRefines` in the
module of `close`, the claim of the covered route with reset blocks plus the scalar fields of the
heap in the world of the boundary; it holds for every program the route takes, and `close` is one
example of it.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.ResetNestedCheck (verdict)

namespace CertiLeanTest.Heap.ResetHeldLiteral

/-- A session: the bytes not yet read, the bytes not yet sent and whether it is closed. -/
structure Session where
  /-- The bytes not yet read. -/
  input : List Nat
  /-- The bytes not yet sent. -/
  output : List Nat
  /-- Whether the session is closed. -/
  closed : Bool

/-- The layouts of `Session`: two object fields and one scalar byte. -/
def sessionLayouts : List ConstructorLayout := [⟨0, 2, 0, 1⟩]

/-- The session `s` with nothing to send, closed. -/
def close (s : Session) : Session := { s with output := [], closed := true }

example : verdict (recording_of% close) [some sessionLayouts] [none] 1 = true := by
  decide +kernel

example : verdict (recording_of% close) [some sessionLayouts] [none] 0 = false := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean close

/-- `refines` of `close` is the claim of the scalar joins route in the module of `close`, at budget
1 and the layouts of `Session` at `s`. -/
example : CoveredScalarJoinsEntryRefines
    (close.certified.input.headerProgram close.certified.inline_closure)
    (close.certified.input.headerRuntime close.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [close.certified.input.declaration]))
    [close.certified.input.declaration] close.certified.input.declaration
    close.certified.input.function 1 close.certified.layouts :=
  close.certified.refines

end CertiLeanTest.Heap.ResetHeldLiteral
