/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Pack.Path

/-! Extend a publication path with a persistent array push. -/

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall
open PersistentPush Contract CertiLean.Source.Claim

variable {input source : Input} {read : input.ObjectColdRead} {child : source.ObjectColdRead}
  {ps ptrs : Pointers} {cs : Cells} {empty : Name} {init : Input} {members : List Input}
  {path : Path} {capacity : Option Nat}

/-- A copy can use either the last array result or the immutable empty
array that is available to every initializer in the sequence. -/
def capacityAt (array prior empty : Name) (capacity : Option Nat) : Option Nat :=
  if array = prior then capacity else if array = empty then some 0 else none

/-- Execute a copy from a static or published array, then expose the
expanded array to the following stage. -/
theorem Prefix.push (priorRun : Prefix child ps cs empty capacity path)
    (same : source.program = input.program)
    {table : PersistentPush.Table init.program} {item array : Name}
    (stage : PushStage input init read table item array)
    (cells : table.cells = [child.entry])
    (slot : read.entry ∈ cs) (prior : child.entry ∈ cs)
    (sub : ∀ p ∈ table.statics, p ∈ ps)
    (checked : Input.tableObjectsCheck [init] table.statics = true)
    (object : Direct.ofImpureType child.declaration.type = .ok .leanObjectPointer)
    (cap : Nat) (found : capacityAt array child.name empty capacity = some cap)
    (fits : arrayDataOffset + 8 * expandedCapacity cap < UInt64.size)
    (ghost : MpzGhost) :
    Prefix read ps cs empty (some (expandedCapacity cap))
      (path.thenRun read (pushRuntime input.program ghost)) := by
  unfold Prefix at priorRun
  rw [same] at priorRun
  obtain ⟨address, reserved, initial, initialized, run⟩ := priorRun
  refine ⟨address, reserved, initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, a, world, prev, shape⟩
  let v := values address child.name a
  have args : Inputs input init read table.statics table.cells v reserved w s m := by
    rw [cells]
    exact world.toWorld.consume (read := read) slot prior sub checked object prev
  -- The capacity check identifies which of the two array images supplies the copy.
  have sourceArray : ∃ b vs, v array = .heap b ∧ Image w s m b cap vs := by
    unfold capacityAt at found
    split at found
    · rename_i eq
      rw [found] at shape
      obtain ⟨vs, image⟩ := shape
      exact ⟨a, vs, by simp [v, values, eq], image⟩
    · rename_i ne
      split at found
      · rename_i eq
        cases found
        exact ⟨address empty, [], by simp [v, values, ne, ← eq], world.image⟩
      · contradiction
  obtain ⟨b, vs, target, image⟩ := sourceArray
  have next := stage v _ _ _ _ _ b cap vs initialized world.access args target image fits ghost
  refine (Path.one read (pushRuntime input.program ghost)).mono next ?_
  rintro n ⟨u, rel, counts, valid, all, change, hot, result⟩
  refine ⟨u, _, s.next, world.advance slot change valid rel counts all, ⟨?_, hot⟩, ?_⟩
  · intro addr eq
    cases eq
    exact ⟨_, result.source, rfl⟩
  · exact ⟨_, result⟩

end CertiLean.EndToEnd.Closing.Pack
