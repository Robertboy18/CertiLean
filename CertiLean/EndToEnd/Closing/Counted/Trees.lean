/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Reached
public import CertiLean.EndToEnd.Closing.InitialLayoutReached

/-!
# Counted calls on argument trees

For every list of buildable trees at an object signature, construct both sides of the
entry from the initial world. The caller supplies neither a heap nor a count, a cast or
a related target value. The allocation history contains just the tree allocations.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Every source parameter accepts an object. Each nonvoid parameter has a C pointer
type at the corresponding position after void parameters are dropped. -/
def treeParameters : List (Param .impure) → List Clight.CType → Bool
  | [], types => types.isEmpty
  | p :: ps, types =>
    Direct.isObjectType p.type &&
      if p.type.isVoid then treeParameters ps types else
        match types with
        | .pointer .. :: ts => treeParameters ps ts
        | _ => false

/-- Each root has an object type and its representation is fixed by the pointer cast. -/
theorem treeArguments {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {allocation : BlockAllocation} {memory : Memory.State}
    {ps : List (Param .impure)} {types : List Clight.CType} {args : List SourceValue}
    (signature : treeParameters ps types = true)
    (arity : args.length = ps.length)
    (roots : ∀ value ∈ args, value.IsObject ∧ ∃ target, allocation.ValueRelation value target) :
    ParametersTyped ps args ∧ ∃ targets, allocation.ArgumentsRelation (nonvoidEntries ps args)
      targets ∧ ArgumentsCasted program runtime memory types targets := by
  induction ps generalizing types args with
  | nil =>
    cases args with
    | cons _ _ => cases arity
    | nil =>
      cases types with
      | nil => exact ⟨.nil, [], .nil, .nil⟩
      | cons _ _ => cases signature
  | cons p ps ih =>
    cases args with
    | nil => cases arity
    | cons value args =>
      obtain ⟨obj, target, related⟩ := roots value List.mem_cons_self
      have tail := fun x h => roots x (List.mem_cons_of_mem value h)
      have len := Nat.succ.inj arity
      simp only [treeParameters, Bool.and_eq_true] at signature
      obtain ⟨object, rest⟩ := signature
      have emits := Direct.ofImpureType_of_isObjectType _ object
      have typed : GeneratedValueType value p.type := by
        cases value with
        | tagged _ => exact .tagged _ _ emits
        | heap _ => exact .heap _ _ emits
        | scalar _ => cases obj
      split at rest
      · next void =>
        obtain ⟨more, targets, relation, casts⟩ := ih rest len tail
        exact ⟨.cons typed more, targets, by simpa [nonvoidEntries, presentEntries, void], casts⟩
      · next present =>
        cases types with
        | nil => cases rest
        | cons type types =>
          cases type <;> try cases rest
          obtain ⟨more, targets, relation, casts⟩ := ih rest len tail
          refine ⟨.cons typed more, target :: targets, ?_, .cons ?_ casts⟩
          · simpa [nonvoidEntries, presentEntries, present] using
              BlockAllocation.ArgumentsRelation.cons related relation
          · cases related.representation <;> first | rfl | cases obj

/-- For each forest with one tree per source parameter and each table of digits, produce the
initial layout, a reached memory holding its roots in a world with this table, typed and bound
source arguments and cast target arguments. Every terminating execution then returns in Clight
from that memory. -/
def CountedTreeRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (primitives : CertiLean.Runtime.Primitives)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (pointers : Name → Value) (trees : List CertiLean.Runtime.ArgumentTree),
    trees.length = declaration.params.toList.length →
    (∀ tree ∈ trees, tree.Builds pointers true) → ∀ digits : DigitTable,
    ∃ state args allocation memory targets entry,
      allocation.digits = digits ∧
      InitialLayout program trees state args ∧
      ClosureRootsReached program pointers true allocation state memory args ∧
      ParametersTyped declaration.params.toList args ∧
      allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList args) targets ∧
      ArgumentsCasted program (runtime allocation state.heap) memory
        (function.parameters.map Prod.snd) targets ∧
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList args
        (Source.Model.enter state) = some entry ∧
      ∀ result bodyState,
        Exec (CertiLean.Runtime.model primitives) .empty entry code (.returned result bodyState) →
        ∀ caller locals temps continuation temporary,
          ClightCallReturns program (runtime allocation state.heap) ids
            (fun _ => False) (fun _ => False) function targets caller locals temps continuation
            temporary memory allocation (GeneratedValueType · declaration.type)
            (Source.Model.leave state bodyState) result

/-- Instantiate a reached claim with the emitted allocations and stores for the trees.
The initial world exists for every closing input, including the inline header form. -/
theorem CountedReachedRuns.treeRuns {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (runs : CountedReachedRuns program runtime ids primitives
      (nonvoidEntries declaration.params.toList) function declaration code)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (signature : treeParameters declaration.params.toList (function.parameters.map Prod.snd) =
      true) :
    CountedTreeRuns program runtime ids primitives function declaration code := by
  intro pointers trees arity builds digits
  obtain ⟨initial, init, address, start, objects, world⟩ := found
  let source := GroundStatics.initialSourceOf start.sourceNext objects
  obtain ⟨state, args, layout⟩ :
      ∃ state args, CertiLean.Runtime.ArgumentTree.layoutAll source trees = (state, args) :=
    ⟨_, _, rfl⟩
  have roots : RootsRelated program pointers true state args := by
    have placed := CertiLean.Runtime.ArgumentTree.layoutAll_reached trees
      (fun tree member => CertiLean.Runtime.ArgumentTree.layout_reached (builds tree member))
      source [] ⟨start, initial, .reached (ClosureEntryReached.initial init world),
        fun _ member => nomatch member⟩
    simpa only [layout, List.append_nil] using placed
  obtain ⟨allocation, memory, table, reached, values⟩ : ∃ (allocation : BlockAllocation)
      (memory : Memory.State), allocation.digits = digits ∧
        ClosureRootsReached program pointers true allocation state memory args ∧
          ∀ value ∈ args, value.IsObject ∧ ∃ target, allocation.ValueRelation value target := by
    obtain ⟨allocation, memory, reached, values⟩ := roots
    exact ⟨allocation.withDigits digits, memory, rfl, reached.withDigits digits, values⟩
  have len := CertiLean.Runtime.ArgumentTree.layoutAll_length source trees
  rw [layout, arity] at len
  obtain ⟨typed, targets, related, casts⟩ :=
    treeArguments (program := program) (runtime := runtime allocation state.heap)
      (memory := memory) signature len values
  obtain ⟨entry, bound⟩ := typed.bindParams_exists (primitives := primitives)
    (Source.Model.enter state)
  refine ⟨state, args, allocation, memory, targets, entry, table,
    ⟨initial, address, start, objects, init, world, layout⟩, reached, typed, related, casts,
    bound, ?_⟩
  intro result bodyState execution caller locals temps continuation temporary
  obtain ⟨target, final, extended, traces, steps, extension, relation, value, resultType⟩ :=
    runs args state entry result bodyState typed trivial bound execution pointers allocation
      memory targets reached.entry related casts caller locals temps continuation temporary
  have frontier : memory.nextBlock.toNat ≤ final.nextBlock.toNat := by
    rw [(reached.entry.ready ids).1.targetNext_eq, relation.targetNext_eq]
    exact extension.targetBound
  exact ⟨target, final, extended, traces, steps, extension, ⟨frontier, fun _ h => nomatch h⟩,
    relation, value, resultType⟩

/-- Claims that pass all arguments admit the same construction when there are no
void parameters. This includes counted arithmetic contract calls. -/
theorem CountedReachedRuns.allTreeRuns {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (runs : CountedReachedRuns program runtime ids primitives id function declaration code)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (signature : (treeParameters declaration.params.toList (function.parameters.map Prod.snd) &&
      declaration.params.toList.all fun p => !p.type.isVoid) = true) :
    CountedTreeRuns program runtime ids primitives function declaration code := by
  simp only [Bool.and_eq_true] at signature
  obtain ⟨trees, present⟩ := signature
  apply CountedReachedRuns.treeRuns _ found trees
  intro args state entry result final typed pre bound exec
  rw [nonvoidEntries_of_nonvoid fun p hp => by
    simpa using List.all_eq_true.mp present p hp]
  exact runs args state entry result final typed pre bound exec

end CertiLean.EndToEnd
