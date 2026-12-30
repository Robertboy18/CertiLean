/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Address.Graphs
public import CertiLean.EndToEnd.Closing.Counted.Initial

/-! # Pointer observations over a graph built from the initial memory

When a file reads neither statics nor once cells, the empty Lean heap
suffices. Construct each extension first. Its allocation fixes the
addresses used by the source and Clight observations.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {ordinary : List Contract.Entry}

/-- Start with the actual initialized program, at any digit table and any
code pointers outside the file. The receipt of a valid placement is needed
only to observe a pointer on the resulting graph. -/
def FromInitial (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  ∃ memory address allocation objects,
    Global.initialMemory input.program.input = some memory ∧
    GroundValueInitialWorld input.program [] [] [] memory address allocation objects ∧
    ∀ (digits : DigitTable) (other : Name → Value),
      let codes := codePointerMap input.program input.directContext other
      CodePointers input.program input.directContext codes ∧
      Constructed file member ordinary (fun _ => .erased) codes (fun _ => False)
        (allocation.withDigits digits) (GroundStatics.initialSourceOf allocation.sourceNext objects)
        memory

/-- With no static declarations the initial source heap contains no
objects. The capacity and ownership conditions then hold for every
byte array, even if this module later writes one. -/
private theorem emptyBytes {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld input.program [] [] [] memory address allocation objects)
    (digits : DigitTable) :
    ByteStorage (allocation.withDigits digits)
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory := by
  have absent : ∀ source, ¬ source < allocation.sourceNext := by
    intro source lt
    obtain ⟨_, mem, _⟩ := world.2.2.2.2.2.2 source lt
    exact List.not_mem_nil mem
  constructor <;> intro source object found <;>
    simp [GroundStatics.initialSourceOf, absent source] at found

/-- A checked reader and all its internal callees can now run over the
realized graph. This supplies the layout and preserves the callback
obligation for any closures passed by the caller. -/
theorem Verified.fromInitial {stores : Bool} (v : Verified file member ordinary stores)
    (statics : file.module.statics = []) (cells : file.module.cells = []) :
    FromInitial file member ordinary := by
  obtain ⟨memory, init, address, allocation, objects, world⟩ := input.emptyInitialWorld
  have started : StaticStart input.program (fun _ => False) allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  refine ⟨memory, address, allocation, objects, init, world, ?_⟩
  intro digits other
  refine ⟨codePointers_codePointerMap _ _ _, v.construct ?_ (started.withDigits digits).heapHeld
    (fun _ => emptyBytes (input := input) world digits) ?_⟩
  · simp [CheckedTable.File.TypedCells, cells]
  · unfold CheckedTable.File.warm
    rw [statics, cells]
    exact Closing.emptyTables _ _ _ _ _

end CertiLean.CompCert.V318.Concrete.Runtime.Address
