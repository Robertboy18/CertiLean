/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Union
public import CertiLean.Tactic.Certify.Debug.PrintEndpoint

/-!
# Linking a trace site with its checked stderr implementation

The two separate recordings can be combined when the linker accepts their
overlap and the merged definition table retains the debug and getter signatures.
Both sides use one mapping from closure names to code addresses.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug.Print

open Lean CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.ToClight
open CertiLean.EndToEnd
open CertiLean.Source.Model (StreamChannel)

/-- A pair of complete files accepted by the inline-header linker. -/
structure Pair (input io : Closing.Input) : Prop where
  inline : input.inlineClosure = true
  output : io.inlineClosure = true
  first : input.whole = input.file
  second : io.whole = io.file
  compatible : input.agreeCheck io = true

namespace Pair

variable {input io : Closing.Input} (pair : Pair input io)

include pair

local notation "merged" => input.file.merge io.file

/-- The declaration tables agree on all shared names. -/
theorem agree : input.file.Agree io.file :=
  Closing.Input.agree_of_agreeCheck pair.inline pair.output pair.compatible

/-- The merge keeps the reader's code and globals. -/
theorem reader : (merged).Contains input.whole := by
  rw [pair.first]
  exact Clight.ProgramInput.merge_contains_left pair.agree input.file_names_nodup io.file_names_nodup

/-- The same merge keeps the writer's code and globals. -/
theorem writer : (merged).Contains io.whole := by
  rw [pair.second]
  exact Clight.ProgramInput.merge_contains_right pair.agree input.file_names_nodup io.file_names_nodup

/-- Every initial value in the merged file comes from one of the checked files. -/
theorem starts : ∃ m, Global.initialMemory merged = some m := by
  have left := pair.reader
  have right := pair.writer
  rw [pair.first] at left
  rw [pair.second] at right
  refine Global.initialMemory_exists merged (.of_files left.nodup fun _ member => ?_)
  rcases Clight.ProgramInput.mem_of_mem_merge pair.agree io.file_names_nodup member with h | h
  · exact ⟨_, input.file_initialMemoryReady pair.inline, h, fun _ mem =>
      left.name_mem (List.mem_map_of_mem mem)⟩
  · exact ⟨_, io.file_initialMemoryReady pair.output, h, fun _ mem =>
      right.name_mem (List.mem_map_of_mem mem)⟩

/-- The program viewed from the writer, with the same checked LP64 layout. -/
noncomputable abbrev program := (io.within merged pair.writer pair.starts).program

/-- A merged external table that matches the checked writer's getters is
valid at every slot assignment. Only the type of each getter is inspected. -/
theorem linked
    (check : StdStream.channels.map (CheckedTable.definition pair.program StreamChannel.symbol) =
      StdStream.channels.map (StdStream.bindings (fun _ => .one)
        (StdStream.enabled io.program)).fundef) :
    ∀ slots, StdStream.Linked pair.program slots (StdStream.enabled io.program) :=
  fun slots => CheckedTable.linked_of_check (symbol := StreamChannel.symbol)
    (entry := StdStream.entry slots) (used := StdStream.enabled io.program) StdStream.all check

/-- Construct the actual link from checked declarations, including its common code map. -/
theorem exists_link
    (request : declaration ∈ (merged).definitions)
    (getters : ∀ slots, StdStream.Linked pair.program slots (StdStream.enabled io.program)) :
    ∃ link : Link input io, link.whole = merged := by
  have names := Closing.Input.sameNames_of_check (Bool.and_eq_true_iff.mp pair.compatible).2
  obtain ⟨codes, pointed⟩ := exists_codePointers pair.program
    [input.resolved.context input.runtime, io.resolved.context io.runtime]
    (List.pairwise_cons.mpr ⟨fun _ member => by
      obtain rfl := List.mem_singleton.mp member
      exact names, List.pairwise_singleton _ _⟩)
  exact ⟨⟨_, pair.reader, pair.writer, pair.starts, request,
    getters, codes, pointed _ List.mem_cons_self,
    pointed _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩, rfl⟩

end Pair

variable {input io : Closing.Input} {file : CheckedTable.File input}
  {stderr : CheckedTable.File io}

/-- A reader and writer with the exact merged program and its run theorem.
The writer body, erased parameters and prototype are all checked. -/
structure MergedRuns (file : CheckedTable.File input) (stderr : CheckedTable.File io) : Prop where
  reader : ProgramRuns file input
  output : Stderr stderr
  compatible : stderr.need = file.need
  merged : ∃ link : Link input io, link.whole = input.file.merge io.file ∧
    LinkedAt file input stderr link

/-- The checked writer can also run in any larger compatible program. -/
theorem MergedRuns.atLink (runs : MergedRuns file stderr) (link : Link input io) :
    LinkedAt file input stderr link :=
  runs.reader.2 stderr runs.output runs.compatible link

/-- The two checked proofs and definition-map tests supply the merged endpoint. -/
theorem mergedRuns (reader : ProgramRuns file input) (writer : Stderr stderr)
    (pair : Pair input io) (same : stderr.need = file.need)
    (request : functionAt (input.file.merge io.file).definitions declaration.1 = some fundef)
    (getters : StdStream.channels.map (CheckedTable.definition pair.program StreamChannel.symbol) =
      StdStream.channels.map (StdStream.bindings (fun _ => .one)
        (StdStream.enabled io.program)).fundef) :
    MergedRuns file stderr := by
  obtain ⟨link, eq⟩ := pair.exists_link (mem_of_functionAt request) (pair.linked getters)
  exact ⟨reader, writer, same, link, eq, reader.2 stderr writer same link⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Debug.Print
