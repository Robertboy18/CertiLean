/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.ClosureRootsReached
import CertiLean.EndToEnd.Closing.ShapedReached

/-!
# Constructing the arguments of the typed claims

The type context describes the outer constructor only. Build its fields with the same
argument trees as the closure entry claims. An argument without a layout can have any
value, including an unboxed scalar. The construction needs no hypothesis about the
contents of the starting heap.
-/

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.Simulation.Concrete.Heap

/-- An allocation sequence preserves the old addresses below its starting frontier. -/
def State.ExtendsBelow (after before : State) : Prop :=
  before.next ≤ after.next ∧ ∀ a, a < before.next → after.heap a = before.heap a

/-- Two successive sequences preserve every address below the first frontier. -/
theorem State.ExtendsBelow.trans {s t u : State} (h : t.ExtendsBelow s)
    (k : u.ExtendsBelow t) : u.ExtendsBelow s :=
  ⟨Nat.le_trans h.1 k.1, fun a ha =>
    (k.2 a (Nat.lt_of_lt_of_le ha h.1)).trans (h.2 a ha)⟩

/-- A single allocation writes only at the frontier. -/
theorem State.ExtendsBelow.allocate (s : State) (obj : HeapObject) :
    (s.allocate obj).1.ExtendsBelow s :=
  ⟨Nat.le_succ _, fun a ha => by simp [State.allocate, Heap.insert, Nat.ne_of_lt ha]⟩

mutual
/-- The allocation of a tree keeps all earlier allocations. -/
theorem ArgumentTree.layout_extends (s : State) (tree : ArgumentTree) :
    (tree.layout s).1.ExtendsBelow s := by
  cases tree with
  | tagged => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | ctor info fields =>
    exact (layoutAll_extends s fields).trans (.allocate _ _)
  | closure fn arity fixed =>
    exact (layoutAll_extends s fixed).trans (.allocate _ _)

/-- The same property for a list of fields. -/
theorem ArgumentTree.layoutAll_extends (s : State) (trees : List ArgumentTree) :
    (layoutAll s trees).1.ExtendsBelow s := by
  cases trees with
  | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | cons tree trees =>
    exact (tree.layout_extends s).trans (layoutAll_extends _ trees)
end

/-- Inputs at one parameter. A boxed tag needs an empty layout. A constructor object
uses the given layout and exactly one tree for each object field. -/
inductive TypedInput : Option (List ConstructorLayout) → Type
  | plain (value : Value) : TypedInput none
  | tagged {layouts} (tag : Nat) (member : (⟨tag, 0, 0, 0⟩ : ConstructorLayout) ∈ layouts) :
      TypedInput (some layouts)
  | ctor {layouts} (info : CtorInfo) (member : ConstructorLayout.ofInfo info ∈ layouts)
      (fields : List ArgumentTree) (arity : fields.length = info.size) :
      TypedInput (some layouts)

/-- Allocate a constructor or return the given immediate value. -/
def TypedInput.layout {ls} (s : State) : TypedInput ls → State × Value
  | .plain value => (s, value)
  | .tagged tag _ => (s, .tagged tag)
  | .ctor info _ fields _ => (ArgumentTree.ctor info fields).layout s

/-- Allocating one input preserves every address below the starting frontier. -/
theorem TypedInput.extendsBelow {ls} (s : State) (x : TypedInput ls) :
    (x.layout s).1.ExtendsBelow s := by
  cases x with
  | ctor => exact ArgumentTree.layout_extends _ _
  | _ => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- The root still represents its constructor after allocating the later arguments. -/
theorem TypedInput.represents {ls} (s : State) (x : TypedInput ls) {t : State}
    (later : t.ExtendsBelow (x.layout s).1) (layouts : List ConstructorLayout)
    (typed : ls = some layouts) :
    ∃ l ∈ layouts, l.Represents t.heap (x.layout s).2 := by
  subst ls
  cases x with
  | tagged tag member => exact ⟨_, member, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | ctor info member fields arity =>
    let base := (ArgumentTree.layoutAll s fields).1
    let values := (ArgumentTree.layoutAll s fields).2
    refine ⟨_, member, .inr ⟨base.next, HeapObject.initialConstructor info values, rfl, ?_, ?_⟩⟩
    · rw [later.2 base.next (Nat.lt_succ_self _)]
      exact base.allocateConstructor_lookup _ _
    · exact ⟨rfl, _, _, _, rfl, (ArgumentTree.layoutAll_length s fields).trans arity,
        List.length_replicate, List.length_replicate⟩

/-- One input per parameter, using the layouts supplied by the checked type context. -/
inductive TypedInputs (types : TypeContext) : List (Param .impure) → Type
  | nil : TypedInputs types []
  | cons {p ps} (x : TypedInput (types p.fvarId)) (xs : TypedInputs types ps) :
      TypedInputs types (p :: ps)

namespace TypedInputs
variable {types : TypeContext} {ps : List (Param .impure)}

/-- Allocate arguments in parameter order. -/
def layout {ps : List (Param .impure)} (s : State) : TypedInputs types ps → State × List Value
  | .nil => (s, [])
  | .cons x xs =>
    let rest := xs.layout (x.layout s).1
    (rest.1, (x.layout s).2 :: rest.2)

/-- The whole parameter list preserves the heap below its starting frontier. -/
theorem extendsBelow (s : State) (xs : TypedInputs types ps) :
    (xs.layout s).1.ExtendsBelow s := by
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | cons x xs ih => exact (x.extendsBelow s).trans (ih _)

/-- Constructing the input discharges the typed entry premise in the final heap. -/
theorem represents (s : State) (xs : TypedInputs types ps) :
    ParametersRepresent types (xs.layout s).1.heap ps (xs.layout s).2 := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih => exact ⟨x.represents s (xs.extendsBelow _), ih _⟩

end TypedInputs
end CertiLean.Runtime

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

/-- The original reached claim and a run with no representation premise at the
constructed arguments, in every memory reached with their source state. -/
def TypedLayoutRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) (types : TypeContext)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedReachedRuns program (fun _ _ => runtime) projectionIds primitives entries function
    declaration code (fun args s => ParametersRepresent types s.heap declaration.params.toList args) ∧
  ∀ (start : CertiLean.Runtime.State)
    (inputs : CertiLean.Runtime.TypedInputs types declaration.params.toList),
    let (state, arguments) := inputs.layout start
    ∀ entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model primitives) .empty entryState code
          (.returned result bodyState) →
      CountedReachedRun program (fun _ _ => runtime) projectionIds function
        (GeneratedValueType · declaration.type) (entries arguments) state
        (Source.Model.leave state bodyState) result

/-- Supply the representation proof from the allocation history. -/
theorem TypedLayoutRuns.of_reached {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {types : TypeContext}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (run : CountedReachedRuns program (fun _ _ => runtime) projectionIds primitives entries function
      declaration code
      (fun args s => ParametersRepresent types s.heap declaration.params.toList args)) :
    TypedLayoutRuns program runtime projectionIds primitives types entries function declaration code :=
  ⟨run, fun start inputs entry result body typed =>
    run _ _ entry result body typed (inputs.represents start)⟩

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}
  {types : TypeContext} {P : List (Decl .impure)}
  {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}

/-- Preserve the uncounted claim for arbitrary related memories alongside its
constructed-input runs at reached memories. -/
def TypedModuleLayoutRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : CertiLean.Runtime.Primitives)
    (types : TypeContext) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  TypedModuleCallRefines program runtime projectionIds primitives types P function declaration code ∧
  TypedLayoutRuns program runtime projectionIds (primitives.closeCalls P) types id
    function declaration code

/-- An uncounted typed call in a reached memory also runs on constructed inputs. -/
theorem TypedModuleCallRefines.layoutRuns
    (run : TypedModuleCallRefines program runtime projectionIds primitives types P
      function declaration code) :
    TypedModuleLayoutRefines program runtime projectionIds primitives types P
      function declaration code :=
  ⟨run, .of_reached fun args s entry result body typed rep bound exec =>
    CountedReachedRun.of_countedRun (ClightCallRun.entryCountedCallRun 0
      (run args s entry body result typed rep bound exec))⟩

/-- The counted single-body claim with constructed inputs. -/
theorem CountedTypedCallRefines.layoutRuns
    (run : CountedTypedCallRefines program runtime projectionIds primitives types
      function declaration code) :
    TypedLayoutRuns program runtime projectionIds (primitives.closeCalls [declaration]) types id
      function declaration code :=
  .of_reached run.reachedRuns

/-- The counted module claim passes just the nonvoid entries to Clight. -/
theorem CountedTypedModuleCallRefines.layoutRuns
    (run : CountedTypedModuleCallRefines program runtime projectionIds primitives types P
      function declaration code) :
    TypedLayoutRuns program runtime projectionIds (primitives.closeCalls P) types
      (nonvoidEntries declaration.params.toList) function declaration code :=
  .of_reached run.reachedRuns

end CertiLean.CompCert.V318.Concrete.Runtime
