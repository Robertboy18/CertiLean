/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredJoinsCheck
import CertiLeanTest.Heap.ResetHolderCheck

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.ResetNestedCheck (contextOf)
open CertiLeanTest.Heap.ResetHolderCheck (Outer innerLayouts pairLayouts)

/-!
# `resetChain?` and `checkResetChain` on a chain of two reset blocks

Lean 4.35 compiles `setD o x := { o with i := { o.i with d := x } }`, with `i` of three object
fields, to two field reads `let i := o.0; let c := o.1` before a reset block of `o` whose body
reads two fields of `i` and declares the reset block of `i`, whose reuse switch holds the reuse
switch of `o`.

Each example below is one kernel evaluation (`decide +kernel`) on the recorded impure body
(`recording_of%`), in the emitter context of the declaration, with fuel 64: `resetChain?` passes
on the reset block of `o` at depth 2 (spending the headroom 4), so `resetChain?_sound` gives
`NestedResetReady` for it at every headroom of its reuse body; it does not pass at depth 1, with
the positions of the masked locals of `o` swapped, or with two object fields at `i`.
`checkResetChain` on the same block (field locals `c` and `i` at positions `1` and `0`) passes with
budget 4 (the headroom of the chain) and not with budget 3, nor with two object fields at `i`, so
`checkResetChain_sound` gives `CoveredJoinsReadyWith` for the block through the constructor
`resetReuseNestedChain`. These are two accepted examples and five rejected ones;
`resetChain?_sound` and `checkResetChain_sound` hold for every program.
-/

namespace CertiLeanTest.Heap.ResetChainCheck

/-- `o` with the third list `x` in its three lists. -/
def setD (o : Outer) (x : List Nat) : Outer := { o with i := { o.i with d := x } }

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `resetChain?` at depth `depth` on the reset block of the first body of the
recording `r` after its two field reads, in its emitter context, with fuel 64, the outer token and
flag `outer.token` and `outer.flag` of no block, no outer masked local, the owned parameters other
than the first as the guarded and the owned locals, the positions `indices` of the masked locals,
and the layouts `layouts` at the first field read: the masked and the released locals of the
block, the headroom it spends, the owned locals of its reuse body and its holders. -/
def chainVerdict (r : Recording) (layouts : List ConstructorLayout) (depth : Nat)
    (indices : List Nat) : Option (List FVarId × List FVarId × Nat × List FVarId × List FVarId) :=
  match r.internalized.declarations[0]? with
  | none => none
  | some d =>
      match d.value, contextOf r d, d.params.toList with
      | .code (.let i (.let _ (.jp decl next))), some context, o :: _ =>
          let params := d.params.toList
          let owned := (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
            (params.map (·.fvarId))).erase o.fvarId
          (resetChain? context 64 depth ⟨`outer.token⟩ ⟨`outer.flag⟩ [] owned indices owned
            [(i.fvarId, layouts)] (.jp decl next)).map
            fun (sw, total, held, _, holders) =>
              (sw.masked, sw.released.map (·.1), total, held, holders)
      | _, _, _ => none

/-- `setD`'s chain at depth 2, with the positions `1` and `0` of `c` and `i` in `o`, passes and
spends the headroom 4 (the two masked locals of each block). -/
example : (chainVerdict (recording_of% setD) innerLayouts 2 [1, 0]).map (·.2.2.1) = some 4 := by
  decide +kernel

/-- The chain of `setD` is two blocks deep: at depth 1 it does not pass. -/
example : chainVerdict (recording_of% setD) innerLayouts 1 [1, 0] = none := by decide +kernel

/-- With the positions swapped, the reuse switch of `o` does not store `c` and `i` at their
positions, so the chain does not pass. -/
example : chainVerdict (recording_of% setD) innerLayouts 2 [0, 1] = none := by decide +kernel

/-- With layouts of two object fields at `i`, the reads of `i` and the field it releases do not
cover its fields, so the chain does not pass. -/
example : chainVerdict (recording_of% setD) pairLayouts 2 [1, 0] = none := by decide +kernel

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkResetChain` on the reset block of the first body of the recording `r`
after its two field reads `i` and `c`, in its emitter context, with no calls, fuel 64, the budget
`budget`, the owned parameters other than the first, the field locals `c` and `i` at positions `1`
and `0`, no released position and the layouts `layouts` at `i`. -/
def topVerdict (r : Recording) (layouts : List ConstructorLayout) (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d, d.params.toList with
      | .code (.let i (.let c (.jp decl next))), some context, o :: _ =>
          let params := d.params.toList
          let owned := (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
            (params.map (·.fvarId))).erase o.fvarId
          checkResetChain context (fun _ _ => none) budget 64 o.fvarId owned
            [c.fvarId, i.fvarId] [1, 0] [] [(i.fvarId, layouts)] decl next
      | _, _, _ => false

example : topVerdict (recording_of% setD) innerLayouts 4 = true := by decide +kernel

example : topVerdict (recording_of% setD) innerLayouts 3 = false := by decide +kernel

example : topVerdict (recording_of% setD) pairLayouts 4 = false := by decide +kernel

end CertiLeanTest.Heap.ResetChainCheck
