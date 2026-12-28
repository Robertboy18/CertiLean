/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Union

/-!
# Adding a function supplied by the header

An emitted wrapper may call a header whose slow path is declared only in
`lean.h`. Add the missing declaration to the checked translation unit.
The original file stays part of the program and the enlarged program has
an initial memory, including any address-valued initializers.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open CompCert.V318 Concrete EmitC

/-- With either header, each initializer is ready in the original C file.
This fact is stronger than existence of an initial memory. It lets us
resolve the names of initializers again after adding a global. -/
theorem fileReady (i : Input) : Global.InitialMemoryReady i.file := by
  cases h : i.inlineClosure with
  | true => exact i.file_initialMemoryReady h
  | false =>
    have built : Clight1.RuntimeHeader.build LP64ClightContext.context [] =
        .ok (Config.lp64WithFacts i.inlineClosure).header := by
      rw [h]
      exact (Config.lp64WithFacts false).header_eq
    refine Global.assemble_initialMemoryReady_of_context LP64ClightContext.context _ _
      i.evaluation.lowered (Evaluation.Valid.strings i.evaluation) Config.lp64.main _
      i.valid.stages.lower_eq ?_ Global.lp64ClightContext_initializersAligned
      (i.valid.definedCertificate (Config.lp64WithFacts i.inlineClosure) i.checks
        i.header_eq).assemble_eq
    intro entry member
    rw [← i.header_eq] at member
    exact Clight1.RuntimeHeader.build_initializersReady _ _ _ _ built entry
      (List.mem_filter.mp member).1

/-- Extend a file by one fresh function. Keep every existing definition,
including every runtime declaration. Never replace an existing symbol. -/
noncomputable def withHeaderFunction (i : Input) (file : i.whole = i.file)
    (id : Clight.Ident) (fn : Clight.Fundef) : Input :=
  if present : id ∈ i.file.definitions.map Prod.fst then i
  else
    let p : Clight.ProgramInput := { i.file with definitions := (id, .function fn) :: i.file.definitions }
    have names : (p.definitions.map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨present, i.file_names_nodup⟩
    have kept : p.Contains i.file := {
      definitions := fun entry member => ⟨entry.2, List.mem_cons_of_mem _ member, .same _⟩
      nodup := names
      compositeTypes := rfl
      main := rfl
      runtime := fun _ member _ => List.mem_cons_of_mem _ member }
    i.within p (file.symm ▸ kept)
      (Global.initialMemory_exists p (Global.initialMemoryReady_of_function_cons
        rfl names i.fileReady))

end CertiLean.EndToEnd.Closing.Input
