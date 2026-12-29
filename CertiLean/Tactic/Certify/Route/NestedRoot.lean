/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.MixedConstruction
public import CertiLean.Tactic.Certify.Route.TagRun
import all CertiLean.Tactic.Certify.Route.FieldLayout
import all CertiLean.Tactic.Certify.Route.FieldExecution
import all CertiLean.Tactic.Certify.Route.TagRun
import all CertiLean.EndToEnd.Claim.Retained.Layout

/-! # Reading mixed records through a constructor field

The parent is an allocated constructor. Its children can themselves
be allocated records with unboxed storage. The selector checks the
parent's tag if the entry tests it, then passes only the projected
child to the existing field traversal. Neither mixed header can be
used as a complete image of an object.
-/

@[expose] public section
namespace CertiLean.EndToEnd.NestedRoot
open Lean Compiler.LCNF CertiLean.Source.Claim CertiLean.Runtime
open CertiLean.Simulation.Concrete.Heap Closing Closing.Input

structure Parent where
  info : CtorInfo
  fields : List FieldLayout.Root
  ready : CtorReady RuntimeLimits.lean64 info
  size : fields.length = info.size

def Parent.tree (root : Parent) : ArgumentTree :=
  .ctor root.info (root.fields.map FieldLayout.Root.tree)

def Parent.forest (root : Parent) : Forest where
  trees := [root.tree]
  builds code closures t member := by
    obtain rfl := List.mem_singleton.mp member
    exact .ctor _ _ root.ready ((List.length_map ..).trans root.size)
      ((FieldLayout.forest root.fields).builds code closures)

private def Ready (root : Parent) (s : State) (args : List Value) : Prop :=
  ∃ a vs, args = [.heap a] ∧ s.heap a = some (HeapObject.initialConstructor root.info vs) ∧
    vs.length = root.info.size ∧ List.Forall₂ (FieldLayout.Ready s) vs
      (FieldLayout.views [] root.fields)

variable {program : CompCert.V318.Concrete.CheckedProgram}
  {root : Parent} {s entry : State} {args : List Value}

private theorem initial (layout : InitialLayout program root.forest.trees s args) :
    Ready root s args := by
  obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
  let start := CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf alloc.sourceNext objects
  let out := ArgumentTree.layoutAll start (root.fields.map FieldLayout.Root.tree)
  have read := (FieldLayout.laidOut [] root.fields start).2
  change ArgumentTree.layoutAll start [root.tree] = (s, args) at laid
  simp only [Parent.tree, ArgumentTree.layoutAll, ArgumentTree.layout, Prod.mk.injEq] at laid
  obtain ⟨rfl, rfl⟩ := laid
  exact ⟨out.1.next, out.2, rfl, State.allocateConstructor_lookup _ _ _,
    (ArgumentTree.layoutAll_length ..).trans ((List.length_map ..).trans root.size),
    read _ (keeps_allocate _ _)⟩

private theorem shaped {ctx : Option ShapeContext} {ps : List (Param .impure)}
    (h : Ready root s args)
    (check : Mixed.checkShape ctx ps [.record root.info []] = true) :
    Mixed.requiresShape ctx ps (Mixed.inject [none] args) s := by
  cases ctx with
  | none => trivial
  | some shape =>
    obtain ⟨a, vs, rfl, cell, size, _⟩ := h
    exact FieldLayout.parameters check (.cons ⟨a, vs, rfl, cell, size,
      by intro j i found; simp at found⟩ .nil)

private def onlyChild (id : FVarId) (view : FieldLayout.View) (y : FVarId) :=
  if y.name = id.name then some view else none

/-- Compute the child view using the slot and operand of the actual projection. -/
@[no_expose] def project? (root : Parent) (x : FVarId) (fuel : Nat) :
    Code .impure → Option Image
  | .let l next => do
    let .oproj j z := l.value | none
    guard (z.name = x.name)
    let view ← (FieldLayout.views [] root.fields)[j]?
    FieldLayout.select (onlyChild l.fvarId view) fuel next
  | _ => none

/-- A parent with only one possible constructor may have no outer switch. -/
def select? (root : Parent) (x : FVarId) (fuel : Nat) (code : Code .impure) : Option Image :=
  match code with
  | .cases _ => (Field.selected? x root.info.cidx code).bind (project? root x fuel)
  | _ => project? root x fuel code

variable {p : Primitives} {code : Code .impure} {fuel : Nat} {x : FVarId}
  {i : Image} {a : Nat} {vs : List Value}

private theorem project (lookup : s.read x = some (.heap a))
    (cell : s.heap a = some (HeapObject.initialConstructor root.info vs))
    (reads : List.Forall₂ (FieldLayout.Ready s) vs (FieldLayout.views [] root.fields))
    (step : project? root x fuel code = some i) :
    ∃ r t n, Exec (model p) .empty s code (.returned r t) ∧ Image.read? n t r = some i := by
  unfold project? at step
  split at step <;> try contradiction
  rename_i l next
  split at step <;> try contradiction
  rename_i j z projection
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at step
  obtain ⟨_, same, view, found, selected⟩ := step
  unfold guard at same
  split at same <;> try contradiction
  rename_i eq
  have equal : z = x := congrArg FVarId.mk eq
  subst z
  obtain ⟨v, hit, ready⟩ := FieldLayout.slot_read reads found
  have load : EvalLet (model p) s l.type l.value s v := by
    rw [projection]
    exact .objectProjection lookup (.constructor cell rfl hit)
  have held : FieldLayout.Reads (s.write l.fvarId v) (onlyChild l.fvarId view) := by
    intro y image h
    unfold onlyChild at h
    split at h <;> try contradiction
    rename_i names
    cases h
    exact ⟨v, by simp [State.read, State.write, names], ready.locals rfl rfl⟩
  obtain ⟨r, t, n, exec, read⟩ := FieldLayout.select_exec (p := p) held selected
  exact ⟨r, t, n, .letStep load exec, read⟩

private theorem locals {t : State} {xs : List FieldLayout.View}
    (h : List.Forall₂ (FieldLayout.Ready s) vs xs) (heap : t.heap = s.heap)
    (front : t.next = s.next) : List.Forall₂ (FieldLayout.Ready t) vs xs := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.locals heap front) ih

private theorem run {param : Param .impure} (h : Ready root s args)
    (bound : bindParams (model p) [param] (Mixed.inject [none] args) (Source.Model.enter s) =
      some entry)
    (ok : select? root param.fvarId fuel code = some i) :
    ∃ r t n, Exec (model p) .empty entry code (.returned r t) ∧ Image.read? n t r = some i := by
  obtain ⟨a, vs, rfl, cell, size, children⟩ := h
  have first : entry = (Source.Model.enter s).write param.fvarId (.heap a) :=
    (Option.some.inj bound).symm
  subst entry
  let start := (Source.Model.enter s).write param.fvarId (.heap a)
  have reads : List.Forall₂ (FieldLayout.Ready start) vs (FieldLayout.views [] root.fields) :=
    locals children rfl rfl
  have lookup : start.read param.fvarId = some (.heap a) := Source.Model.read_write_same ..
  unfold select? at ok
  split at ok
  · obtain ⟨arm, selected, step⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r, t, n, exec, read⟩ := project (p := p) lookup cell reads step
    refine ⟨r, t, n, TagImage.select lookup ?_ ?_ selected exec, read⟩
    · exact congrArg (Option.map (·.header.tag)) cell
    · exact Nat.lt_of_le_of_lt root.ready.1 (by decide)
  · exact project lookup cell reads ok

universe u

/-- Every source case provides an actual parent layout, checked directly
against the signature and shape obligations of the reached theorem. -/
theorem total (input : Input) (ids : EmitC.ProjectionHeaderClight.Identifiers) (p : Primitives)
    (ctx : Option ShapeContext) (graph : Mixed.Closed input)
    (runs : CountedReachedRuns input.program (fun _ _ => Mixed.runtimeAt input ids) ids p
      (CompCert.V318.Concrete.Runtime.nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code
      (Mixed.requiresShape ctx input.declaration.params.toList))
    (sig : Mixed.signature input [none]) (param : Param .impure)
    (params : input.declaration.params.toList = [param]) (root : Parent)
    (check : Mixed.checkShape ctx input.declaration.params.toList [.record root.info []] = true)
    {A : Type u} {a : A} (out : ObjectArgument a) (result : A) (agree : a = result)
    (fuel : Nat) (ok : select? root param.fvarId fuel input.code = some out.image) :
    let machine := clightMemorySystem input.program (Mixed.runtimeAt input ids) input.function
    let calls := (Mixed.inputs input ids sig root.forest
      (congrArg List.length params.symm)).atCalls fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n i, Image.Holds ids n y.2 i y.1 ∧ out.rep b i) ↔ b = result := by
  have len : root.forest.trees.length = input.declaration.params.toList.length :=
    congrArg List.length params.symm
  have correct := Mixed.totalWith graph sig root.forest len (TreeCheck.fixedImage out.image) ()
      runs (fun _ _ layout => shaped (initial layout) check) (by
    intro state args entry layout bound
    rw [params] at bound
    obtain ⟨r, t, n, execute, held⟩ := run (initial layout) bound ok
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

end CertiLean.EndToEnd.NestedRoot
