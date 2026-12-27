/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.Mark

import all CertiLean.CompCert.V318.Concrete.Model

/-! # Checked persistence of freshly initialized objects

Follow the worklist of the memory semantics. A fresh constructor, closure, array,
scalar array, string or big number is marked before its children are visited, so
repeated references terminate at the zero-count case. The walk may read an already
persistent global but may never write to one.
-/

public section

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Every symbol introduced by a fold occupies a block below its final frontier.
No uniqueness condition on the symbol names is needed. -/
private theorem symbolsBelow (defs : List (Clight.Ident × Clight.GlobDef))
    (env : Global.Environment) (id : Clight.Ident) (b : Block)
    (old : env.findSymbol id = some b → b.toNat < env.nextBlock.toNat)
    (found : (defs.foldl Global.Environment.add env).findSymbol id = some b) :
    b.toNat < (defs.foldl Global.Environment.add env).nextBlock.toNat := by
  induction defs generalizing env with
  | nil => exact old found
  | cons d ds ih =>
    apply ih (env.add d) _ found
    intro lookup
    change b.toNat < (FrontendHelpers.positiveSucc env.nextBlock).toNat
    rw [FrontendHelpers.positiveSucc_toNat]
    by_cases h : id = d.1
    · rw [h, Global.add_findSymbol_self] at lookup
      cases lookup
      exact Nat.lt_succ_self _
    · rw [Global.add_findSymbol_of_ne _ _ _ h] at lookup
      exact Nat.lt_succ_of_lt (old lookup)

/-- Read the object fields in increasing index order. The certificate indexes the
original loads, independently of the reversed push order of the worklist. -/
private def markFields (m : Memory.State) (b : Block) (start : Nat) : (count : Nat) →
    Option { xs : List Value // xs.length = count ∧ ∀ i child, xs[i]? = some child →
      m.loadPointer .int64 b (Layout.constructorObjectFieldOffset (start + i)) = some child }
  | 0 => some ⟨[], rfl, by simp⟩
  | count + 1 => do
    let ⟨v, read⟩ ← (m.loadPointer .int64 b (Layout.constructorObjectFieldOffset start)).attach
    let ⟨xs, len, reads⟩ ← markFields m b (start + 1) count
    return ⟨v :: xs, congrArg Nat.succ len, by
      intro i child h
      cases i with
      | zero => cases h; exact read
      | succ i =>
        rw [show start + i.succ = start + 1 + i by omega]
        exact reads i child h⟩

/-- Replay a persistence worklist with a fixed step budget. A failed load,
unsupported tag, nonzero offset or exhausted budget yields no certificate. -/
def markWorklist (input : Clight.ProgramInput) : Nat → (m : Memory.State) →
    (todo : List Value) → Option { out // MarkPersistentMemoryRun input todo m [] out }
  | _, m, [] => some ⟨m, .refl _ _⟩
  | 0, _, _ :: _ => none
  | n+1, m, .long w :: todo => do
    if odd : w.toNat % 2 = 1 then
      let ⟨out, rest⟩ ← markWorklist input n m todo
      return ⟨out, .tail (.scalar odd) rest⟩
    else none
  | n+1, m, .pointer b o :: todo => do
    if z : o = Offset.zero then
      let ⟨.int rc, count⟩ ← (m.load .int32 b 0).attach | none
      if zero : rc = 0 then
        let ⟨out, rest⟩ ← markWorklist input n m todo
        return ⟨out, by subst o rc; exact .tail (.persistent count) rest⟩
      else
        if heap : (Global.ofProgram input).nextBlock.toNat ≤ b.toNat then
          have outside : ∀ id, (Global.ofProgram input).findSymbol id ≠ some b :=
            fun id found => Nat.not_lt_of_le heap (symbolsBelow input.definitions
              (Global.empty input.publicNames) id b (by simp) found)
          let ⟨.int header, read⟩ ← (m.load .int32 b 4).attach | none
          let ⟨marked, store⟩ ← (m.store .int32 b 0 (.int 0)).attach
          if constructor : (Memory.extractBitfield .i32 .unsigned 24 8 header).toNat < 244 then
            let size := (Memory.extractBitfield .i32 .unsigned 16 8 header).toNat
            let ⟨xs, len, fields⟩ ← markFields m b 0 size
            let ⟨out, rest⟩ ← markWorklist input n marked (xs.reverse ++ todo)
            return ⟨out, by
              subst o
              refine .tail (.mark count zero outside read constructor len ?_ store) rest
              simpa only [Nat.zero_add] using fields⟩
          else if closure : (Memory.extractBitfield .i32 .unsigned 24 8 header).toNat = 245 then
            let ⟨next, push⟩ ← (pushClosureChildren marked b todo).attach
            let ⟨out, rest⟩ ← markWorklist input n marked next
            return ⟨out, by
              subst o; exact .tail (.closure count zero outside read closure store push) rest⟩
          else if array : (Memory.extractBitfield .i32 .unsigned 24 8 header).toNat = 246 then
            let ⟨next, push⟩ ← (pushArrayChildren marked b todo).attach
            let ⟨out, rest⟩ ← markWorklist input n marked next
            return ⟨out, by
              subst o; exact .tail (.array count zero outside read array store push) rest⟩
          else if atom : AtomTag header then
            let ⟨out, rest⟩ ← markWorklist input n marked todo
            return ⟨out, by subst o; exact .tail (.atom count zero outside read atom store) rest⟩
          else none
        else none
    else none
  | _, _, _ => none

end CertiLean.EndToEnd.Replay
