/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck
import CertiLeanTest.Heap.ResetHolderCheck

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.ResetNestedCheck (contextOf)
open CertiLeanTest.Heap.ResetHolderCheck (Outer innerLayouts pairLayouts)

/-!
# `resetChainWith?` and `checkResetChainWith` on a chain of two reset blocks

Lean 4.35 compiles `setD o x := { o with i := { o.i with d := x } }`, with `i` of three object
fields, to two field reads `let i := o.0; let c := o.1` before a reset block of `o` whose body
reads two fields of `i` and declares the reset block of `i`, whose reuse switch holds the reuse
switch of `o`.

Each example below is one kernel evaluation (`decide +kernel`) on the recorded impure body
(`recording_of%`), in the emitter context of the declaration, with fuel 64, at `scalar = false`:
`resetChainWith?` passes on the reset block of `o` at depth 2 (spending the headroom 4), so
`resetChainWith?_sound` gives `NestedResetReady` for it at every headroom of its reuse body; it
does not pass at depth 1, with the positions of the masked locals of `o` swapped, or with two
object fields at `i`. `checkResetChainWith` on the same block (field locals `c` and `i` at
positions `1` and `0`) passes with budget 4 (the headroom of the chain) and not with budget 3, nor
with two object fields at `i`, so `checkResetChainWith_sound` gives `CoveredJoinsReadyWith` for the
block through the constructor `resetReuseNestedChain`; at `scalar = true` it passes as well.
`setTagged`, the same update of a record whose inner structure also has a `UInt8` field, reads that
byte (`sproj`) at the holder: `checkResetChainWith` passes on its block at `scalar = true` with
budget 4, so `checkResetChainWith_sound` gives `CoveredScalarJoinsReadyWith` for it through the
constructor `resetNestedChain`, and does not pass at `scalar = false` or with budget 3. `setLeaf`
updates a field three structures deep: its body reads and increments the two holders before the
outermost block, and `checkResetChainWith` passes on its three nested blocks at `scalar = true`
with budget 3 when both holders have their layouts in `shapes`, and not with budget 2 or without
the layouts of the innermost holder. These are five accepted examples and nine rejected ones;
`resetChainWith?_sound` and `checkResetChainWith_sound` hold for every program.
-/

namespace CertiLeanTest.Heap.ResetChainCheck

/-- `o` with the third list `x` in its three lists. -/
def setD (o : Outer) (x : List Nat) : Outer := { o with i := { o.i with d := x } }

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `resetChainWith? … false` at depth `depth` on the reset block of the first body
of the recording `r` after its two field reads, in its emitter context, with fuel 64, the outer
token and flag `outer.token` and `outer.flag` of no block, no outer masked local, the owned
parameters other than the first as the guarded and the owned locals, the positions `indices` of
the masked locals, and the layouts `layouts` at the first field read: the masked and the released
locals of the block, the headroom it spends, the owned locals of its reuse body and its holders. -/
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
          (resetChainWith? context 64 false depth ⟨`outer.token⟩ ⟨`outer.flag⟩ [] owned indices
            owned [(i.fvarId, layouts)] (.jp decl next)).map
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
/-- The verdict of `checkResetChainWith … scalar …` on the reset block of the first body of the
recording `r` after its two field reads `i` and `c`, in its emitter context, with no calls, fuel
64, the budget `budget`, the owned parameters other than the first, the field locals `c` and `i`
at positions `1` and `0`, no released position and the layouts `layouts` at `i`. -/
def topVerdict (scalar : Bool) (r : Recording) (layouts : List ConstructorLayout) (budget : Nat) :
    Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d, d.params.toList with
      | .code (.let i (.let c (.jp decl next))), some context, o :: _ =>
          let params := d.params.toList
          let owned := (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
            (params.map (·.fvarId))).erase o.fvarId
          checkResetChainWith context (fun _ _ => none) scalar budget 64 o.fvarId owned
            [c.fvarId, i.fvarId] [1, 0] [] [(i.fvarId, layouts)] decl next
      | _, _, _ => false

example : topVerdict false (recording_of% setD) innerLayouts 4 = true := by decide +kernel

example : topVerdict false (recording_of% setD) innerLayouts 3 = false := by decide +kernel

example : topVerdict false (recording_of% setD) pairLayouts 4 = false := by decide +kernel

/-- At `scalar = true` the chain of `setD`, whose holder reads object fields only, passes too. -/
example : topVerdict true (recording_of% setD) innerLayouts 4 = true := by decide +kernel

/-- Three lists and a byte. -/
structure Tagged where
  /-- The first list. -/
  a : List Nat
  /-- The second list. -/
  b : List Nat
  /-- The third list. -/
  d : List Nat
  /-- The byte. -/
  u : UInt8

/-- Three lists and a byte, and a list. -/
structure TaggedOuter where
  /-- The three lists and the byte. -/
  i : Tagged
  /-- The list. -/
  c : List Nat

/-- `o` with the third list `x` in its three lists and byte. -/
def setTagged (o : TaggedOuter) (x : List Nat) : TaggedOuter := { o with i := { o.i with d := x } }

/-- The layouts of `Tagged`: one constructor with three object fields and one scalar byte. -/
def taggedLayouts : List ConstructorLayout := [⟨0, 3, 0, 1⟩]

/-- The holder `i` of `setTagged` also reads its byte (`sproj`): the chain passes at
`scalar = true` with budget 4, so `checkResetChainWith_sound` gives `CoveredScalarJoinsReadyWith`
for the block through the constructor `resetNestedChain`. -/
example : topVerdict true (recording_of% setTagged) taggedLayouts 4 = true := by decide +kernel

/-- At `scalar = false` the scalar read of the holder is rejected (`holderReadsChecked`). -/
example : topVerdict false (recording_of% setTagged) taggedLayouts 4 = false := by decide +kernel

/-- Within budget 3 the chain of `setTagged` does not pass at `scalar = true` either. -/
example : topVerdict true (recording_of% setTagged) taggedLayouts 3 = false := by decide +kernel

/-- A natural, a byte and a natural. -/
structure Leaf where
  /-- The byte. -/
  a : UInt8
  /-- The first natural. -/
  b : Nat
  /-- The second natural. -/
  c : Nat

/-- A leaf, a byte and a natural. -/
structure Branch where
  /-- The leaf. -/
  leaf : Leaf
  /-- The byte. -/
  s : UInt8
  /-- The natural. -/
  o : Nat

/-- A branch and a natural. -/
structure Root where
  /-- The branch. -/
  branch : Branch
  /-- The natural. -/
  x : Nat

/-- `t` with the natural `b` of its leaf replaced by `v`: three nested reset blocks. -/
def setLeaf (t : Root) (v : Nat) : Root :=
  { t with branch := { t.branch with leaf := { t.branch.leaf with b := v } } }

/-- The layouts of `Branch` and of `Leaf`: one constructor with two object fields and one byte. -/
def byteLayouts : List ConstructorLayout := [⟨0, 2, 0, 1⟩]

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkResetChainWith … true …` on the reset block of `t` in `setLeaf`, whose
body reads `branch := t.0`, increments it, reads `leaf := branch.0`, increments it and reads
`x := t.1` before the block: in its emitter context, with no calls, fuel 64, the budget `budget`,
the owned locals `branch`, `leaf` and the owned parameters other than `t`, the field local `x` at
position `1`, the released position `0`, and the layouts `byteLayouts` at `branch` and, when
`leafShaped`, at `leaf`. -/
def deepVerdict (r : Recording) (leafShaped : Bool) (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d, d.params.toList with
      | .code (.let branch (.inc _ _ _ _ (.let leaf (.inc _ _ _ _ (.let x (.jp decl next)))))),
          some context, t :: _ =>
          let params := d.params.toList
          let owned := branch.fvarId :: leaf.fvarId ::
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
              (params.map (·.fvarId))).erase t.fvarId
          let shapes := (branch.fvarId, byteLayouts) ::
            cond leafShaped [(leaf.fvarId, byteLayouts)] []
          checkResetChainWith context (fun _ _ => none) true budget 64 t.fvarId owned [x.fvarId]
            [1] [0] shapes decl next
      | _, _, _ => false

/-- The three nested blocks of `setLeaf`, whose two inner holders read a byte each, pass at
`scalar = true` with budget 3 (one masked local per block) when both holders have their layouts. -/
example : deepVerdict (recording_of% setLeaf) true 3 = true := by decide +kernel

/-- Within budget 2 they do not pass. -/
example : deepVerdict (recording_of% setLeaf) true 2 = false := by decide +kernel

/-- Without the layouts of the innermost holder `leaf` they do not pass. -/
example : deepVerdict (recording_of% setLeaf) false 3 = false := by decide +kernel

end CertiLeanTest.Heap.ResetChainCheck
