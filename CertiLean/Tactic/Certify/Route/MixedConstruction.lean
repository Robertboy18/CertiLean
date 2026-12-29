/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.FieldExecution

/-! # Results constructed from the object fields of mixed arguments

The signature records all unboxed parameters. Constructor layout checks
supply the shape precondition for an entry with a switch. Execution is
checked against exactly the object fields available at this signature.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Mixed
open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.Source.Claim
open CertiLean.Simulation.Concrete.Heap Closing Closing.Input

/-- Only an entry validated with a shape precondition needs runtime tags
and field counts checked in addition to the signature. -/
def requiresShape (ctx : Option ShapeContext) (ps : List (Param .impure))
    (args : List Value) (s : State) : Prop :=
  match ctx with
  | none => True
  | some shape => ParametersShaped shape s.heap ps args

/-- Validate the required shapes against the same argument views used in
the execution proof. -/
def checkShape (ctx : Option ShapeContext) (ps : List (Param .impure))
    (xs : List FieldLayout.View) : Bool :=
  match ctx with
  | none => true
  | some shape => FieldLayout.checks shape ps xs

universe u

/-- The entry may call a worker on any of its represented arguments.
Every result field is read back through the checked decoder in the final
Clight memory. -/
theorem construct (input : Input) (slots : Slots)
    (ids : EmitC.ProjectionHeaderClight.Identifiers) (p : Primitives)
    (ctx : Option ShapeContext) (graph : Closed input)
    (runs : CountedReachedRuns input.program (fun _ _ => runtimeAt input ids) ids p
      (CompCert.V318.Concrete.Runtime.nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code
      (requiresShape ctx input.declaration.params.toList))
    (sig : signature input slots)
    (roots : List FieldLayout.Root) (arity : roots.length = input.declaration.params.toList.length)
    (shapes : checkShape ctx input.declaration.params.toList (FieldLayout.views slots roots) = true)
    {A : Type u} {a : A} (out : ObjectArgument a) (result : A) (agree : a = result)
    (proof : FieldLayout.Checked p input.declaration.params.toList
      (FieldLayout.views slots roots) input.code out.image) :
    let machine := clightMemorySystem input.program (runtimeAt input ids) input.function
    let calls := (inputs input ids sig (FieldLayout.forest roots)
      ((List.length_map ..).trans arity)).atCalls fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n i, Image.Holds ids n y.2 i y.1 ∧ out.rep b i) ↔ b = result := by
  let forest := FieldLayout.forest roots
  have len : forest.trees.length = input.declaration.params.toList.length :=
    (List.length_map ..).trans arity
  have correct := totalWith graph sig forest len (TreeCheck.fixedImage out.image) () runs (by
    intro state args layout
    cases ctx with
    | none => trivial
    | some shape => exact FieldLayout.parameters shapes (FieldLayout.initial slots layout)) (by
    intro state args entry layout bound
    obtain ⟨r, t, n, execute, held⟩ :=
      proof.exec (FieldLayout.initial slots layout) bound
    exact ⟨r, t, execute, n, (congrFun
      (Image.read?_heap_eq (s := t) (t := Source.Model.leave state t) rfl n) r).trans held⟩)
  refine ⟨correct.2, ?_⟩
  intro x hx y hy b
  obtain ⟨d, held⟩ := correct.1 () x hx y hy
  constructor
  · rintro ⟨_, _, seen, represented⟩
    exact (out.unique held seen represented).trans agree
  · rintro rfl
    exact ⟨_, _, held, agree ▸ out.given⟩

end CertiLean.EndToEnd.Mixed
