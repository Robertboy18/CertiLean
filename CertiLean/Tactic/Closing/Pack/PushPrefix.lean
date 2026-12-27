/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Closing.Pack.Path

/-! Extend a publication path with a persistent array push. -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall
open PersistentPush Contract CertiLean.Source.Claim

variable {program : CheckedProgram} {ps globals : Pointers} {cs : Cells} {empty : Option Name}
  {done : List (Name × Clight.Ident × Clight.Ident)} {arrays : List (Name × Nat × Nat)}
  {init : Input} {path : Path}

/-- The size and the capacity of the array that a push copies: an array published in the current
run of pushes, or the immutable empty array that is available to every initializer in the
sequence. The capacity of the copy depends on both (`pushCapacity`). -/
def extentAt (array : Name) (arrays : List (Name × Nat × Nat)) (empty : Option Name) :
    Option (Nat × Nat) :=
  match arrays.find? fun e => decide (e.1 = array) with
  | some e => some e.2
  | none => if empty = some array then some (0, 0) else none

/-- Execute a copy from an array of the current run or the static empty array, with any earlier
published cells and static pointers as its other inputs, then expose the copied array, with the
arrays of the run, to the following stage. -/
theorem Prefix.push {input : Input} {read : input.ObjectColdRead}
    (priorRun : Prefix program ps cs empty done globals arrays path)
    (same : input.program = program)
    {table : PersistentPush.Table init.program} {item array : Name}
    (stage : PushStage input init read table item array)
    (slot : read.entry ∈ cs) (sub : ∀ p ∈ table.statics, p ∈ ps ++ globals)
    (earlier : consumedCheck table.cells done = true)
    (fresh : apartCheck (done ++ entries globals) (read.name, read.slot, read.cell) = true)
    (checked : Input.tableObjectsCheck [init] table.statics = true)
    (others : (arrays.all fun e => decide (e.1 ≠ read.name)) = true)
    (size cap : Nat) (found : extentAt array arrays empty = some (size, cap))
    (fits : arrayDataOffset + 8 * pushCapacity size cap < UInt64.size)
    (ghost : MpzGhost) :
    Prefix program ps cs empty ((read.name, read.slot, read.cell) :: done) globals
      ((read.name, size + 1, pushCapacity size cap) :: arrays)
      (path.thenRun read (pushRuntime input.program ghost)) := by
  subst same
  obtain ⟨address, reserved, initial, initialized, run⟩ := priorRun
  refine ⟨address, reserved, initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, addr, world, prior, images⟩
  have slots := world.toWorld.slots slot
  have args : Inputs input init read table.statics table.cells (fun n => .heap (addr n))
      reserved w s m :=
    ⟨slots.1, slots.2, prior.inputs world.toWorld sub checked earlier⟩
  -- The check of the size and the capacity identifies which array image supplies the copy.
  have sourceArray : ∃ vs, vs.length = size ∧ Image w s m (addr array) cap vs := by
    unfold extentAt at found
    split at found
    · rename_i e listed
      obtain ⟨name, extent⟩ := e
      cases found
      have named := List.find?_some (p := fun e : Name × Nat × Nat => decide (e.1 = array)) listed
      rw [← of_decide_eq_true named]
      exact images _ (List.mem_of_find?_eq_some listed)
    · split at found
      · rename_i eq
        cases found
        obtain ⟨id, mem⟩ := world.pointer array (Option.mem_def.mpr eq)
        have static : addr array = address array := prior.agree _ mem
        rw [static]
        exact ⟨[], rfl, world.image array (Option.mem_def.mpr eq)⟩
      · contradiction
  obtain ⟨vs, rfl, image⟩ := sourceArray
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
    · show ∃ us, us.length = vs.length + 1 ∧
        Image _ _ _ (assign addr read.name s.next read.name) _ us
      rw [self]
      exact ⟨_, by simp, result⟩
    · obtain ⟨us, length, earlier⟩ := images e mem
      have apart : assign addr read.name s.next e.1 = addr e.1 :=
        ite_eq_right (of_decide_eq_true (List.all_eq_true.mp others e mem))
      rw [apart]
      exact ⟨us, length, kept _ _ _ earlier⟩

end CertiLean.EndToEnd.Closing.Pack
