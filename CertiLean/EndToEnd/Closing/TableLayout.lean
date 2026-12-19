/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.TypedLayout

/-!
# Building recursive inputs from a type table

The constructor choices and child indices are checked on the input trees before allocation.
A recursive field is checked against its own type index. Fields absent from the table may
hold any tree. Allocation then proves the table predicate on the actual heap, even after
the other arguments have been allocated.
-/

namespace CertiLean.Simulation.Concrete.Heap

open CertiLean.Runtime

/-- Trees built from a layout and all its recursively typed fields. -/
inductive TypeTable.Tree (table : TypeTable) : Nat → ArgumentTree → Prop
  | tagged {type tag children}
      (member : ((⟨tag, 0, 0, 0⟩ : ConstructorLayout), children) ∈ table.entries type) :
      Tree table type (.tagged tag)
  | ctor {type info fields children}
      (member : (ConstructorLayout.ofInfo info, children) ∈ table.entries type)
      (arity : fields.length = info.size)
      (each : ∀ ⦃index child field⦄, (index, child) ∈ children → fields[index]? = some field →
        Tree table child field) :
      Tree table type (.ctor info fields)

/-- Locate the allocation of one field in a list. All later allocations start
above the frontier of that field. -/
theorem _root_.CertiLean.Runtime.ArgumentTree.layoutAll_field
    (fields : List ArgumentTree) (s : State) {index : Nat} {v : Value}
    (read : (ArgumentTree.layoutAll s fields).2[index]? = some v) :
    ∃ field before, fields[index]? = some field ∧ (ArgumentTree.layout before field).2 = v ∧
      (ArgumentTree.layoutAll s fields).1.ExtendsBelow (ArgumentTree.layout before field).1 := by
  induction fields generalizing index s with
  | nil => simp [ArgumentTree.layoutAll] at read
  | cons x xs ih =>
    cases index with
    | zero => exact ⟨x, s, rfl, Option.some.inj read, ArgumentTree.layoutAll_extends _ _⟩
    | succ index => exact ih (x.layout s).1 (index := index) read

/-- Building a typed tree establishes the table predicate after any further allocations.
The induction follows the table's edges, including nested fields of different types. -/
theorem TypeTable.Tree.holds {table : TypeTable} {type : Nat} {tree : ArgumentTree}
    (h : table.Tree type tree) (s : State) {t : State}
    (later : t.ExtendsBelow (tree.layout s).1) :
    table.Holds t.heap type (tree.layout s).2 := by
  induction h generalizing s with
  | tagged member => exact .tagged _ _ _ member rfl rfl rfl
  | @ctor type info fields children member arity _ ih =>
    let base := (ArgumentTree.layoutAll s fields).1
    let values := (ArgumentTree.layoutAll s fields).2
    refine .heap type base.next (HeapObject.initialConstructor info values) ?_ _ _ member ?_ ?_
    · rw [later.2 base.next (Nat.lt_succ_self _)]
      exact base.allocateConstructor_lookup _ _
    · exact ⟨rfl, _, _, _, rfl, (ArgumentTree.layoutAll_length s fields).trans arity,
        List.length_replicate, List.length_replicate⟩
    · intro objects words bytes payload index child value position read
      cases payload
      obtain ⟨field, before, found, rfl, kept⟩ :=
        ArgumentTree.layoutAll_field fields s read
      exact ih position found before
        (kept.trans ((State.ExtendsBelow.allocate base _).trans later))

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.Runtime

open Lean.Compiler.LCNF CertiLean.Simulation.Concrete.Heap

/-- One argument for each parameter. The table constrains precisely the parameters
that the type context assigns an index. -/
inductive TableInputs (table : TypeTable) (types : TableContext) : List (Param .impure) → Type
  | nil : TableInputs table types []
  | plain {p ps} (free : types p.fvarId = none) (v : Value) (xs : TableInputs table types ps) :
      TableInputs table types (p :: ps)
  | tree {p ps type} (typed : types p.fvarId = some type) (x : ArgumentTree)
      (h : table.Tree type x) (xs : TableInputs table types ps) :
      TableInputs table types (p :: ps)

namespace TableInputs
variable {table : TypeTable} {types : TableContext} {ps : List (Param .impure)}

/-- Allocate each recursive argument in order. -/
def layout {ps : List (Param .impure)} (s : State) :
    TableInputs table types ps → State × List Value
  | .nil => (s, [])
  | .plain _ v xs => ((xs.layout s).1, v :: (xs.layout s).2)
  | .tree _ x _ xs =>
    let rest := xs.layout (x.layout s).1
    (rest.1, (x.layout s).2 :: rest.2)

/-- Allocating the remaining arguments preserves the heap below its starting frontier. -/
theorem extendsBelow (s : State) (xs : TableInputs table types ps) :
    (xs.layout s).1.ExtendsBelow s := by
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | plain _ _ _ ih => exact ih s
  | tree _ x _ _ ih => exact (x.layout_extends s).trans (ih _)

/-- Every parameter of the final heap assigned an index holds a value of that type. -/
theorem ofTypes (s : State) (xs : TableInputs table types ps) :
    ParametersOfTypes table types (xs.layout s).1.heap ps (xs.layout s).2 := by
  induction xs generalizing s with
  | nil => intro i p v h; simp at h
  | plain free v xs ih =>
    intro i p arg hp hv type typed
    cases i with
    | zero => cases hp; simp [free] at typed
    | succ i => exact ih s (index := i) hp hv type typed
  | tree given x h xs ih =>
    intro i p arg hp hv type typed
    cases i with
    | zero =>
      cases hp
      cases hv
      cases Option.some.inj (given.symm.trans typed)
      exact h.holds s (xs.extendsBelow _)
    | succ i => exact ih (x.layout s).1 (index := i) hp hv type typed

end TableInputs
end CertiLean.Runtime

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

/-- The reached run with the argument premise supplied by the input construction.
The runtime map, primitive model and entry projection are unchanged. -/
theorem CountedReachedRuns.onTableInputs {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {table : TypeTable} {types : TableContext}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (run : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code (fun args s =>
        ParametersOfTypes table types s.heap declaration.params.toList args))
    (start : CertiLean.Runtime.State)
    (inputs : CertiLean.Runtime.TableInputs table types declaration.params.toList) :
    let (state, arguments) := inputs.layout start
    ∀ entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model primitives) .empty entryState code
          (.returned result bodyState) →
      CountedReachedRun program runtime projectionIds function
        (GeneratedValueType · declaration.type) (entries arguments) state
        (Source.Model.leave state bodyState) result :=
  fun entry result body typed => run _ _ entry result body typed (inputs.ofTypes start)

/-- The uncounted table claim also gives the reached run. Like the uncounted
shaped claim it passes all its arguments to Clight. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines.reachedRuns
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}
    {table : TypeTable} {types : TableContext} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (run : TableTypedModuleCallRefines program runtime projectionIds primitives table types P
      function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds (primitives.closeCalls P)
      id function declaration code (fun args s =>
        ParametersOfTypes table types s.heap declaration.params.toList args) :=
  fun args s entry result body typed rep bound exec =>
    CountedReachedRun.of_countedRun (ClightCallRun.entryCountedCallRun 0
      (run args s entry body result typed rep bound exec))

end CertiLean.EndToEnd
