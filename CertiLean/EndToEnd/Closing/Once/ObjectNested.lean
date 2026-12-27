/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.ObjectReads

/-!
# Object once reads whose initializers read once cells, from the initial memory

The object claim `OnceCellsCallRefinesAt` of a body whose object once reads have initializers that
read other object once cells (`Closing.Input.CalleeEntryReady.onceObjectNestedCallRefines`) holds
at every map of stored values whose values at the cells are objects of their IR types. This
module states that claim from the initial memory of the program with no premise on the caller
world:

* `OnceObjectNestedRefines`: at every map `value` of stored values whose value at each name of a
  list of names and IR types is an object of that type, the program has an initial memory in
  which the table of the cells is cold or warm with every source cell empty (`OnceInitialWith`),
  and the claim `OnceCellsCallRefinesAt` at depth `depth` holds there.
* `OnceObjectNestedRefines.of_cellsDefinedCheck`: that claim from the claim at every such map, by
  the kernel's check `OnceStatics.cellsDefinedCheck` of the slots and the cells at the 64-bit
  chunk; the slot chunk of every value fits in it (`OnceStatics.chunkSize_slotChunk_le`).
* `Closing.Input.ObjectColdRead.lookup_initsAt`: the initializers given as a list of names and
  source runs whose names are those of the reads have an initializer at the names of the reads
  only, the premise `initsAt` of the object claims.

These hold for every program, table, body and depth.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The object claim of a body at depth `depth` from the initial memory of the program, at every
stored value: for every map `value` of names to source values whose value at the name of each
entry of `types` is an object of the IR type of the entry, the program has an initial memory with
a world at its frontier and a reserved set of valid blocks, related to a source state, in which
the cells `table` are cold or warm with every source cell empty (`OnceInitialWith`), and the claim
`OnceCellsCallRefinesAt program depth` over the cells `statics` of the body and the table `table`
at `value` holds under the initializers `inits value`. -/
def OnceObjectNestedRefines (program : CheckedProgram) (depth : Nat)
    (types : List (Name × Lean.Expr)) (statics table : List (Name × Clight.Ident × Clight.Ident))
    (inits : (Name → SourceValue) → Name →
      Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ value : Name → SourceValue,
    (∀ entry ∈ types, GeneratedValueType (value entry.1) entry.2 ∧
      CertiLean.Runtime.Value.IsObject (value entry.1)) →
    OnceInitialWith program ⟨table, value⟩
      (OnceCellsCallRefinesAt program depth ⟨statics, value⟩ ⟨table, value⟩ (inits value)
        function declaration code)

/-- **The object claim at depth `depth` from the initial memory, at every stored value.** For a
certify input whose lowered definitions declare the slots and the cells of `table` as the C
emitter does for object closed terms (`OnceStatics.cellsDefinedCheck` at the 64-bit chunk of
`static lean_object * c;`), the claim `OnceCellsCallRefinesAt` at every map of stored values whose
values at `types` are objects of their IR types gives `OnceObjectNestedRefines`: the slot chunk of
every source value takes at most 64 bits (`OnceStatics.chunkSize_slotChunk_le`), so
`OnceInitialWith.of_cellsDefinedCheck` applies. Every program, table, body and depth. -/
theorem OnceObjectNestedRefines.of_cellsDefinedCheck {input : Closing.Input} {depth : Nat}
    {types : List (Name × Lean.Expr)} {statics table : List (Name × Clight.Ident × Clight.Ident)}
    {inits : (Name → SourceValue) → Name →
      Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (checked :
      OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions table (fun _ => .int64) =
        true)
    (claim : ∀ value : Name → SourceValue,
      (∀ entry ∈ types, GeneratedValueType (value entry.1) entry.2 ∧
        CertiLean.Runtime.Value.IsObject (value entry.1)) →
      OnceCellsCallRefinesAt input.program depth ⟨statics, value⟩ ⟨table, value⟩ (inits value)
        function declaration code) :
    OnceObjectNestedRefines input.program depth types statics table inits function declaration
      code :=
  fun value facts => OnceInitialWith.of_cellsDefinedCheck
    (fun _ _ => OnceStatics.chunkSize_slotChunk_le _) checked (claim value facts)

/-- **Initializers from a list, at the names of the reads.** When the names of the list `runs`
are the names of the reads `reads`, every name at which `runs.lookup` gives an initializer is the
name of a read. Every list and every chain of reads. -/
theorem Closing.Input.ObjectColdRead.lookup_initsAt {input : Closing.Input} {α : Type}
    {reads : List (Closing.Input.ObjectColdRead input)} {runs : List (Name × α)}
    (names : runs.map Prod.fst = reads.map Closing.Input.ObjectColdRead.name) :
    ∀ name, (runs.lookup name).isSome = true → ∃ read ∈ reads, read.name = name := by
  intro name set
  obtain ⟨entry, member, same⟩ := List.lookup_isSome_iff.mp set
  have : name ∈ reads.map Closing.Input.ObjectColdRead.name := by
    rw [← names, beq_iff_eq.mp same]
    exact List.mem_map_of_mem member
  exact List.mem_map.mp this

end CertiLean.EndToEnd
