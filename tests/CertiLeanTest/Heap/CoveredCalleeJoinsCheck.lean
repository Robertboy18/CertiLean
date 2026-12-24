/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Covered.CalleeJoinsCheck
import CertiLean.EndToEnd.Closing.Scalar.Shaped
import CertiLean.Source.Ownership.EnterJoin
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLeanTest.Heap.CoveredJoinsCheck

/-!
# `CoveredCalleeJoinsReady.check` on bodies with join points

Lean compiles `twoFlags` to a join point whose body is an `if` on a `Bool` with a scalar literal
before one `return`, after an `if` on another `Bool` whose arms bind scalar literals and jump to it.
`joinInc` declares a join point on borrowed parameters whose body increments them before its
returns.

The examples are each one kernel evaluation (`decide +kernel`) of `CoveredCalleeJoinsReady.check`
on the recorded impure body (`recording_of%`) in the emitter context of the declaration, with no
call and no contract call, the owned parameters of the head join points (`ownedParams`), one room
at every join point and final headroom 0, from the owned parameters of the declaration:
* `twoFlags` passes it with no room;
* `joinInc` passes it with room 1 at the join point and room 1 at the entry, and fails with no room
  at the join point (its increments) or no room at the entry (its join declaration and jumps need
  the room of the join point).

The last example is the soundness of the check at these premises for every body and every offset of
the rooms: with no call and no contract call, `CoveredCalleeJoinsReady.of_check` needs the ownership
header certificate and the refined calls, which hold at the closed calls of every module over
header-row links (`Header.closedCallsRefineAt_externLinks`). These are examples; `of_check` holds
for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.CoveredCalleeJoinsCheck

/-- `3` or `5` by `a`, then that value or `7` by `b`. -/
def twoFlags (a b : Bool) : UInt8 :=
  let y : UInt8 := if a then 3 else 5
  if b then y else 7

/-- `x` or `y` by `a`, then that array or `y` by `c` if `b`, else `x` or that array by `c`. -/
def joinInc (x y : @& Array Nat) (a b c : Bool) : Array Nat :=
  let z := if a then x else y
  if b then (if c then z else y) else (if c then x else z)

/-- The owned parameters of the join point `j` among the join declarations at the head of `code`,
the locals compared by the UTF-8 bytes of their names. -/
def ownedParams (code : Code .impure) (j : FVarId) : List FVarId :=
  letI := CertiLean.EmitC.Utf8.FVarId.bytesBEq
  match (Source.Ownership.Invariant.joinDecls code).find? (·.fvarId == j) with
  | some d =>
      CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
        (d.params.toList.map (·.fvarId))
  | none => []

/-- The verdict of `CoveredCalleeJoinsReady.check` on the first body of the recording `r`, in its
emitter context, with no call and no contract call, the owned parameters of the head join points
(`ownedParams`), the room `joinRoom` at every join point, final headroom 0 and the room `room`,
from the owned parameters of the declaration. -/
def verdict (r : Recording) (joinRoom room : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, CoveredJoinsCheck.contextOf r d with
      | .code code, some context =>
          CoveredCalleeJoinsReady.check context (fun _ _ => none) (fun _ _ => false)
            (ownedParams code) (fun _ => joinRoom) 0 room
            (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
              (d.params.toList.map (·.fvarId)))
            code
      | _, _ => false

example : verdict (recording_of% twoFlags) 0 0 = true := by decide +kernel

example : verdict (recording_of% joinInc) 1 1 = true := by decide +kernel

example : verdict (recording_of% joinInc) 0 1 = false := by decide +kernel

example : verdict (recording_of% joinInc) 1 0 = false := by decide +kernel

/-- With no call and no contract call, a body that `CoveredCalleeJoinsReady.check` accepts is
`CoveredCalleeJoinsReady` at the closed calls of a module `P` with no modeled extern name over a
list of header-row links, with every room raised by every `offset` that keeps the room below the
largest count, for every program, frame, map of owned locals, map of rooms, room, offset and body.
-/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (header :
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Decl .impure)} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (directContext : Direct.Context) (function : Clight.Function)
    (frame : List CertiLean.Runtime.Value) (ownedAt : FVarId → List FVarId)
    (roomAt : FVarId → Nat) (finalHeadroom room offset : Nat) (owned : List FVarId)
    (code : Code .impure)
    (checked :
      CoveredCalleeJoinsReady.check directContext (fun _ _ => none) (fun _ _ => false) ownedAt
        roomAt finalHeadroom room owned code = true)
    (fits : 1 + (offset + room) < 2 ^ 31) :
    CoveredCalleeJoinsReady certified program projectionIds (Source.Model.prims.closeCalls P) P
      signatures directContext function frame ownedAt (fun j => offset + roomAt j)
      (offset + finalHeadroom) (CalleeJoinsReady.spineFree code) JoinEnv.empty (offset + room) owned
      code :=
  CoveredCalleeJoinsReady.of_check offset header CoveredCallsChecked.none
    (fun _ _ =>
      Header.closedCallsRefineAt_externLinks certified program checkedProgramInput literalHeader
        runtime projectionIds linked undeclared
        fun _ _ _ _ _ _ relation both extension preserved =>
          ⟨both.1.preserveTarget relation extension preserved, both.2⟩)
    (fun _ _ (accepted : false = true) => nomatch accepted) checked fits

end CertiLeanTest.Heap.CoveredCalleeJoinsCheck
