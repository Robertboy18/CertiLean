/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.FramedByteRuns
public import CertiLean.EndToEnd.Refinement
public import CertiLean.Simulation.Concrete.SelfTail.Entry

/-! # Refinement from the one-byte obligations

`FramedByteRuns.refines` turns `FramedByteRuns program function parameter code contract payload`
into the operational refinement claim `Refines program function [parameter] code contract`. The
source result is a tagged natural on the empty heap, so it is related to the returned word with the
entry block allocation (`BlockAllocation.entry`) of the initial memory.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean.Compiler.LCNF CompCert.V318 Concrete Concrete.Runtime EmitC

private theorem arguments_of_single_byte {arguments : List CertiLean.Runtime.Scalar}
    (typed : arguments.map CertiLean.Runtime.Scalar.impureType = [ImpureType.uint8]) :
    ∃ byte, arguments = [.uint8 byte] := by
  cases arguments with
  | nil => cases typed
  | cons arg rest =>
    obtain ⟨type_eq, tail_eq⟩ := List.cons.inj typed
    obtain rfl := List.map_eq_nil_iff.mp tail_eq
    have row := ScalarRow.ofScalar_of_impureType (row := .uint8) type_eq
    cases arg <;> cases row <;> exact ⟨_, rfl⟩

/-- A bounded tagged return on the empty source heap meets the public state relation. -/
theorem FramedByteRuns.refines {program function parameter code contract payload}
    (runs : FramedByteRuns program function parameter code contract payload) :
    Refines program function [parameter] code contract := by
  intro runtime primitives admissible ids arguments typed memory continuation outcome execution
  obtain ⟨byte, rfl⟩ := arguments_of_single_byte (by simpa [runs.parameterType] using typed)
  obtain ⟨finalSource, rfl, heap, frontier⟩ := runs.source primitives admissible byte outcome execution
  obtain ⟨finalMemory, traces, frame, steps⟩ := runs.target runtime byte memory continuation
  have extension : (BlockAllocation.entry memory.nextBlock).Extends
      (BlockAllocation.entry finalMemory.nextBlock) :=
    { sourceBound := Nat.le_refl 0
      targetBound := frame.frontierMonotone
      toBlock_eq := fun {_} _ => rfl
      fresh := fun {_} _ below => absurd below (Nat.not_lt_zero _) }
  exact ⟨ClightSemantics.emptyLocalEnvironment _, BlockAllocation.entry memory.nextBlock,
    traces, _, steps, ResultRelation.returned extension (AllocationStateRelation.ofEmptyHeap heap frontier)
      ⟨.tagged _ (runs.small byte), trivial⟩⟩

end CertiLean.EndToEnd
