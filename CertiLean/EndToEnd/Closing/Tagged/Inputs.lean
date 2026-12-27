/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.CellInitial
public import CertiLean.EndToEnd.Closing.Counted.Trees

/-! # Calls on tagged source arguments after checked cell stores -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- One tagged argument of a source parameter. A signed payload uses the
runtime's 32-bit encoding, and an unsigned one uses the LP64 tag bound. -/
inductive TaggedInput : CertiLean.Runtime.SourceType → Type where
  | nat (n : Fin Source.Model.bound) : TaggedInput .nat
  | int (i : Int) (small : Source.Model.IntSmall i) : TaggedInput .int
  | other (n : Fin Source.Model.bound) : TaggedInput .other

/-- The payload that the calling convention boxes. -/
def TaggedInput.payload {ty} : TaggedInput ty → Fin Source.Model.bound
  | .nat n | .other n => n
  | .int i _ => ⟨Source.Model.intPayload i,
      Nat.lt_trans (Source.Model.intPayload_lt i) (by decide)⟩

/-- Source representation is independent of the heap for these inputs. -/
theorem TaggedInput.rep {ty} (x : TaggedInput ty) (state : CertiLean.Runtime.State) :
    ty.Reps state (.tagged x.payload.val) := by
  cases x with
  | nat n => exact ⟨_, .inl ⟨n.isLt, rfl⟩⟩
  | int i small => exact ⟨i, .inl ⟨small, rfl⟩⟩
  | other => trivial

/-- The tagged arguments of a parameter list, in order. -/
inductive TaggedInputs : List CertiLean.Runtime.SourceType → Type where
  | nil : TaggedInputs []
  | cons {ty tys} (x : TaggedInput ty) (xs : TaggedInputs tys) : TaggedInputs (ty :: tys)

/-- The runtime arguments of the list. -/
def TaggedInputs.values {tys} : TaggedInputs tys → List SourceValue
  | .nil => []
  | .cons x xs => .tagged x.payload.val :: xs.values

/-- The inputs have the correct arity, source representations and target words. -/
theorem TaggedInputs.ready {tys} (xs : TaggedInputs tys) (state : CertiLean.Runtime.State)
    (allocation : BlockAllocation) :
    xs.values.length = tys.length ∧ CertiLean.Runtime.SourceReps tys xs.values state ∧
    ∀ v ∈ xs.values, v.IsObject ∧ ∃ t, allocation.ValueRelation v t := by
  induction xs with
  | nil => exact ⟨rfl, fun _ => nofun, fun _ => nofun⟩
  | cons x xs ih =>
    refine ⟨by simp [values, ih.1], ?_, ?_⟩
    · intro pair mem
      rw [values, List.zip_cons_cons] at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact x.rep state
      · exact ih.2.1 _ rest
    · intro v mem
      rw [values] at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨trivial, _, .tagged _ x.payload.isLt, trivial⟩
      · exact ih.2.2 _ rest

/-- The same reached memory serves every vector of small arguments, and it
has a world at every table of digits. The checked cell initializers are
preserved and the ABI and source binding requirements follow from the
argument construction. -/
theorem CountedClosedCellRuns.tagged
    {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {primitives : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {inits : List (Name × Clight.Ident)} {value : Name → SourceValue}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {types : List CertiLean.Runtime.SourceType}
    (claim : CountedClosedCellRuns program runtime ids primitives
      (nonvoidEntries declaration.params.toList) members pointers cells inits value
      function declaration code (CertiLean.Runtime.SourceReps types))
    (signature : treeParameters declaration.params.toList (function.parameters.map Prod.snd) = true)
    (arity : types.length = declaration.params.toList.length) :
    CellsInitializedAt program runtime cells inits value ∧
    ∀ digits : DigitTable, ∃ address allocation state memory,
      let reserved := Closing.groundCellReserved program.input pointers address cells
      let stored := Closing.groundCellValue pointers address value
      let p := CertiLean.Runtime.model (primitives stored)
      allocation.digits = digits ∧
      (∀ codeMap, ClosureStaticReached program codeMap reserved allocation state memory) ∧
      Closing.TablesWarm members program.input pointers cells stored reserved allocation memory ∧
      ∀ inputs : TaggedInputs types, ∃ targets entry,
        ParametersTyped declaration.params.toList inputs.values ∧
        allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList inputs.values) targets ∧
        ArgumentsCasted program (runtime allocation state.heap) memory
          (function.parameters.map Prod.snd) targets ∧
        bindParams p declaration.params.toList inputs.values (Source.Model.enter state) = some entry ∧
        ∀ result bodyState, Exec p .empty entry code (.returned result bodyState) →
          ∀ caller locals temps continuation temporary,
            ClightCallReturns program (runtime allocation state.heap) ids reserved reserved
              function targets caller locals temps continuation temporary memory allocation
              (GeneratedValueType · declaration.type) (Source.Model.leave state bodyState) result := by
  obtain ⟨⟨address, first, objects, memory, _, reached, warm, run⟩, initialized⟩ := claim
  refine ⟨initialized, fun digits => ?_⟩
  -- The same world at the table `digits`.
  let allocation := first.withDigits digits
  let state := GroundStatics.initialSourceOf allocation.sourceNext objects
  have reached : ∀ codes, ClosureStaticReached program codes
      (Closing.groundCellReserved program.input pointers address cells) allocation state memory :=
    fun codes => (reached codes).withDigits fun started => started.withDigits digits
  refine ⟨address, allocation, state, memory, ?_⟩
  intro reserved stored p
  refine ⟨rfl, reached, warm, ?_⟩
  intro inputs
  obtain ⟨len, reps, ready⟩ := inputs.ready state allocation
  obtain ⟨typed, targets, related, casts⟩ :=
    treeArguments (program := program) (runtime := runtime allocation state.heap)
      (memory := memory) signature (len.trans arity) ready
  obtain ⟨entry, bound⟩ := typed.bindParams_exists (primitives := primitives stored)
    (Source.Model.enter state)
  refine ⟨targets, entry, typed, related, casts, bound, ?_⟩
  intro result bodyState exec
  exact run _ _ _ _ _ typed reps bound exec (fun _ => .undefined)
    reserved allocation memory targets (reached _) warm related casts

end CertiLean.EndToEnd
