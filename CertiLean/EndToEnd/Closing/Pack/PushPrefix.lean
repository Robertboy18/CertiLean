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

variable {program : CheckedProgram} {ps : Pointers} {cs : Cells} {empty : Option Name}
  {done : List (Name × Clight.Ident × Clight.Ident)} {arrays : List (Name × Nat)} {init : Input}
  {path : Path}

/-- A copy can use an array published in the current run of pushes or the immutable empty
array that is available to every initializer in the sequence. -/
def capacityAt (array : Name) (arrays : List (Name × Nat)) (empty : Option Name) : Option Nat :=
  match arrays.find? fun e => decide (e.1 = array) with
  | some e => some e.2
  | none => if empty = some array then some 0 else none

/-- Execute a copy from an array of the current run or the static empty array, with any earlier
published cells and static pointers as its other inputs, then expose the expanded array, with the
arrays of the run, to the following stage. -/
theorem Prefix.push {input : Input} {read : input.ObjectColdRead}
    (priorRun : Prefix program ps cs empty done arrays path)
    (same : input.program = program)
    {table : PersistentPush.Table init.program} {item array : Name}
    (stage : PushStage input init read table item array)
    (slot : read.entry ∈ cs) (sub : ∀ p ∈ table.statics, p ∈ ps)
    (earlier : consumedCheck table.cells done = true)
    (fresh : apartCheck done (read.name, read.slot, read.cell) = true)
    (checked : Input.tableObjectsCheck [init] table.statics = true)
    (others : (arrays.all fun e => decide (e.1 ≠ read.name)) = true)
    (cap : Nat) (found : capacityAt array arrays empty = some cap)
    (fits : arrayDataOffset + 8 * expandedCapacity cap < UInt64.size)
    (ghost : MpzGhost) :
    Prefix program ps cs empty ((read.name, read.slot, read.cell) :: done)
      ((read.name, expandedCapacity cap) :: arrays)
      (path.thenRun read (pushRuntime input.program ghost)) := by
  subst same
  obtain ⟨address, reserved, initial, initialized, run⟩ := priorRun
  refine ⟨address, reserved, initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, addr, world, prior, images⟩
  have args : Inputs input init read table.statics table.cells (fun n => .heap (addr n))
      reserved w s m :=
    world.toWorld.inputs slot sub checked _ (fun p h => by rw [prior.agree p (sub p h)])
      (fun e h => .heap _ _ (of_consumedCheck earlier e h).2) (prior.present earlier) (prior.warm earlier)
  -- The capacity check identifies which array image supplies the copy.
  have sourceArray : ∃ vs, Image w s m (addr array) cap vs := by
    unfold capacityAt at found
    split at found
    · rename_i e listed
      cases found
      have named := List.find?_some (p := fun e : Name × Nat => decide (e.1 = array)) listed
      rw [← of_decide_eq_true named]
      exact images e (List.mem_of_find?_eq_some listed)
    · split at found
      · rename_i eq
        cases found
        obtain ⟨id, mem⟩ := world.pointer array (Option.mem_def.mpr eq)
        have static : addr array = address array := prior.agree _ mem
        rw [static]
        exact ⟨[], world.image array (Option.mem_def.mpr eq)⟩
      · contradiction
  obtain ⟨vs, image⟩ := sourceArray
  have next := stage (fun n => .heap (addr n)) reserved w s initial m (addr array) cap vs
    initialized world.access args rfl image fits ghost
  refine (Path.one read (pushRuntime input.program ghost)).mono next ?_
  rintro n ⟨u, rel, counts, valid, all, change, hot, result, kept⟩
  have self : assign addr read.name s.next read.name = s.next := ite_eq_left rfl
  refine ⟨u, _, assign addr read.name s.next, world.advance slot change valid rel counts all,
    prior.advance change (fun p h => (world.separate _ slot p h).1) fresh ?_ hot, ?_⟩
  · intro a eq
    cases eq
    exact ⟨_, result.source, rfl⟩
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · show ∃ vs, Image _ _ _ (assign addr read.name s.next read.name) _ vs
      rw [self]
      exact ⟨_, result⟩
    · obtain ⟨us, earlier⟩ := images e mem
      have apart : assign addr read.name s.next e.1 = addr e.1 :=
        ite_eq_right (of_decide_eq_true (List.all_eq_true.mp others e mem))
      rw [apart]
      exact ⟨us, kept _ _ _ earlier⟩

end CertiLean.EndToEnd.Closing.Pack
