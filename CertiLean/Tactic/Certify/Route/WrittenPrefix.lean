/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.WrittenExecution
import all CertiLean.Tactic.Certify.Route.WrittenExecution
import all CertiLean.Tactic.Certify.Route.FieldExecution
import all CertiLean.EndToEnd.Claim.Retained.Traversal
import all CertiLean.EndToEnd.Claim.Retained.Binding
import all Lean.Compiler.LCNF.Basic

/-! # Prepare immediate and constructed operands for a scalar store

Track object images and scalar values separately. An assignment masks the
old local in both maps, and every allocated object preserves the older
cells needed for nested field readback.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Written
open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.Source.Claim
open CertiLean.CompCert.V318.Concrete.Runtime
  (ScalarSetChain)


universe u v

/-- Reuse the existing scalar encoder's injectivity for a finite enumeration,
a character, or a wrapper represented by the stored word. -/
def Slot.convert {A : Type u} {S : Type v} (base : Slot A) (f : S → A)
    (inj : ∀ a b, scalarValue (base.scalar (f a)) = scalarValue (base.scalar (f b)) → a = b) :
    Slot S where
  scalar s := base.scalar (f s)
  bytes s := base.bytes (f s)
  size := base.size
  width _ := base.width _
  stored _ := base.stored _
  unique a b h := inj a b (by rw [base.unique _ _ h])

private structure Locals where
  objects : FVarId → Option Image
  words : FVarId → Option Scalar

private def Locals.Ready (ls : Locals) (s : State) : Prop :=
  Traversal.Reads true s ls.objects ∧
    ∀ id word, ls.words id = some word → s.read id = some (.scalar word)

private def Locals.start (params : List (Param .impure)) (slots : Mixed.Slots)
    (roots : List RootImage) : Locals where
  objects := FieldLayout.complete (FieldLayout.parametersAt params
      (FieldLayout.views slots (roots.map FieldLayout.Root.full)))
  words id := do
    let j ← parameterSlot id params
    if j < roots.length then slots[j]?.join else none

private theorem Locals.start_ready {program : CompCert.V318.Concrete.CheckedProgram}
    {state entry : State} {p : Primitives} {args : List Value} {slots : Mixed.Slots}
    {params : List (Param .impure)} {roots : List RootImage}
    (layout : InitialLayout program ((rootImages roots).map Image.tree) state args)
    (bound : bindParams (model p) params (Mixed.inject slots args) (Source.Model.enter state) =
      some entry) : (start params slots roots).Ready entry := by
  have shaped : InitialLayout program (FieldLayout.forest
      (roots.map FieldLayout.Root.full)).trees state args := by
    simpa [FieldLayout.forest, List.map_map, Function.comp_def, FieldLayout.Root.tree,
      rootImages] using layout
  have placed := FieldLayout.initial slots shaped
  have reads := FieldLayout.reads_bound (fun _ _ h => FieldLayout.slot_read placed h) bound
  refine ⟨reads.complete, ?_⟩
  intro id word h
  obtain ⟨j, pos, found⟩ := Option.bind_eq_some_iff.mp h
  split at found <;> try contradiction
  rename_i lt
  obtain ⟨_, localRead⟩ := binding bound id
  rw [pos] at localRead
  refine localRead.trans (inject_scalar ?_ ?_)
  · obtain ⟨_, _, start, objs, _, _, laid⟩ := layout
    have len := ArgumentTree.layoutAll_length
      (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf start.sourceNext objs)
      ((rootImages roots).map Image.tree)
    rw [laid] at len
    simpa [len, rootImages] using lt
  · cases hit : slots[j]? with
    | none => simp [hit] at found
    | some slot => rw [hit] at found; exact congrArg some found

private def hide {α : Type} (get : FVarId → Option α) (x y : FVarId) : Option α :=
  if y.name = x.name then none else get y

private def Locals.word (ls : Locals) (x : FVarId) (v : Scalar) : Locals :=
  ⟨hide ls.objects x, fun y => if y.name = x.name then some v else ls.words y⟩

private def Locals.object (ls : Locals) (x : FVarId) (i : Image) : Locals :=
  ⟨Traversal.put ls.objects x i, hide ls.words x⟩

private theorem Locals.Ready.word {ls : Locals} {s : State} (h : ls.Ready s)
    (x : FVarId) (v : Scalar) : (ls.word x v).Ready (s.write x (.scalar v)) := by
  constructor
  · intro id i hit
    change hide _ _ _ = _ at hit
    unfold hide at hit
    split at hit <;> try contradiction
    rename_i ne
    obtain ⟨u, n, r, seen⟩ := h.1 id i hit
    exact ⟨u, n, by simpa [State.write, State.read, ne] using r, seen.locals rfl rfl⟩
  · intro id w hit
    change (if id.name = x.name then some v else ls.words id) = some w at hit
    rw [State.read_write]
    split at hit
    · rename_i eq
      cases hit
      simp [eq]
    · rename_i ne
      simpa [ne] using h.2 id w hit

private theorem unchanged {s t : State} {p : Primitives} {type : Expr}
    {c : CtorInfo} {xs : Array (Arg .impure)} {v : Value}
    (eval : EvalLet (model p) s type (.ctor c xs) t v) (x : FVarId) : t.read x = s.read x := by
  obtain ⟨fields, _, build⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp eval
  change ConstructorAllocation c fields s t v at build
  unfold ConstructorAllocation at build
  split at build
  · rw [build.1]
  · exact congrArg (fun t : State × Value => t.1.read x) build.symm

private def literal? : LitValue → Option Scalar
  | .uint8 x => some (.uint8 x)
  | .uint16 x => some (.uint16 x)
  | .uint32 x => some (.uint32 x)
  | .uint64 x => some (.uint64 x)
  | .usize x => some (.usize x)
  | _ => none

private theorem literal_eval {l : LitValue} {v : Scalar} (h : literal? l = some v) (s : State) :
    LiteralEvaluation RuntimeLimits.lean64 l s s (.scalar v) := by
  cases l <;> cases h <;> constructor

private def Locals.advance (ls : Locals) (d : LetDecl .impure) : Option Locals :=
  match d.value with
  | .lit l => do return ls.word d.fvarId (← literal? l)
  | .ctor c xs => do return ls.object d.fvarId (← Traversal.construct? true ls.objects c xs)
  | _ => none

private theorem Locals.step {ls next : Locals} {s : State} {d : LetDecl .impure}
    (ready : ls.Ready s) (ok : ls.advance d = some next) :
    ∃ t v, EvalLet (model Source.Model.prims) s d.type d.value t v ∧
      next.Ready (t.write d.fvarId v) := by
  unfold advance at ok
  split at ok
  · rename_i l rhs
    obtain ⟨v, word, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [rhs]
    exact ⟨s, .scalar v, .literal (literal_eval word s), ready.word _ _⟩
  · rename_i c xs _ rhs
    obtain ⟨i, computed, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨t, v, n, eval, reads, held⟩ :=
      Traversal.construct_exec (p := Source.Model.prims) rhs ready.1 computed
    refine ⟨t, v, eval, Traversal.Reads.write reads held, ?_⟩
    intro y v hit
    change hide _ _ _ = _ at hit
    unfold hide at hit
    split at hit <;> try contradiction
    rename_i ne
    rw [rhs] at eval
    simpa [State.read, State.write, ne] using (unchanged eval y).trans (ready.2 y v hit)
  · contradiction

private def Locals.prepare (ls : Locals) : List (LetDecl .impure) → Option Locals
  | [] => some ls
  | d :: ds => do (← ls.advance d).prepare ds

private theorem Locals.steps {ls next : Locals} {s : State} {ds : List (LetDecl .impure)}
    (ready : ls.Ready s) (ok : ls.prepare ds = some next) :
    ∃ t, next.Ready t ∧ ∀ body result,
      Exec (model Source.Model.prims) .empty t body result →
        Exec (model Source.Model.prims) .empty s (prepend ds body) result := by
  induction ds generalizing s ls with
  | nil =>
    cases ok
    exact ⟨s, ready, fun _ _ h => h⟩
  | cons d ds ih =>
    obtain ⟨first, one, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t, v, run, placed⟩ := step ready one
    obtain ⟨u, endState, rest⟩ := ih placed tail
    exact ⟨u, endState, fun _ _ h => .letStep run (rest _ _ h)⟩

/-- Collect the declarations before the allocation with a scalar store.
The separate shape equation checks the complete body. -/
def splitSite : Code .impure → List (LetDecl .impure) × Site
  | .let d (.sset x n offset y t k) =>
    ([], site (.let d (.sset x n offset y t k)))
  | .let d next =>
    let (ds, loc) := splitSite next
    (d :: ds, loc)
  | _ => ([], default)

/-- Read both sets of operands at the same point of the computation. -/
@[no_expose] def prepared (params : List (Param .impure)) (slots : Mixed.Slots)
    (roots : List RootImage) (ds : List (LetDecl .impure)) (loc : Site) :
    Option (List Image × Scalar) := do
  let ls ← (Locals.start params slots roots).prepare ds
  return (← Traversal.arguments ls.objects loc.args.toList, ← ls.words loc.scalar)

/-- A checked preparation followed by the exact final allocation and store. -/
structure Chain (params : List (Param .impure)) (slots : Mixed.Slots)
    (roots : List RootImage) (body : Code .impure) (ds : List (LetDecl .impure))
    (loc : Site) (tag : Nat) (images : List Image) (scalar : Scalar) (width : Nat) : Prop where
  safe : ds.all preparable = true
  shape : body = prepend ds (code loc.decl loc.info.size loc.scalar loc.type)
  ctor : loc.decl.value = .ctor loc.info loc.args
  store : ScalarSetChain.strip loc.decl.fvarId
    (.sset loc.decl.fvarId loc.info.size 0 loc.scalar loc.type (.return loc.decl.fvarId)) =
    .return loc.decl.fvarId
  operands : prepared params slots roots ds loc = some (images, scalar)
  distinct : decide (loc.scalar.name ≠ loc.decl.fvarId.name) = true
  type : scalar.impureType = loc.type
  size : loc.info.size = images.length
  area : loc.info.ssize = width
  noWords : loc.info.usize = 0
  present : decide (0 < loc.info.ssize) = true
  small : decide (loc.info.ssize < 8) = true
  tag : loc.info.cidx = tag

/-- The preparation computes the actual operands, including any nested
constructors. All such objects survive the final allocation and store. -/
theorem Chain.exec {S : Type u} {slot : Slot S} {z : S}
    {params : List (Param .impure)} {slots : Mixed.Slots} {ds : List (LetDecl .impure)}
    {roots : List RootImage} {body : Code .impure} {loc : Site} {tag : Nat}
    {images : List Image} {program : CompCert.V318.Concrete.CheckedProgram}
    {state entry : State} {args : List Value}
    (valid : Chain params slots roots body ds loc tag images (slot.scalar z) slot.size)
    (layout : InitialLayout program ((rootImages roots).map Image.tree) state args)
    (bound : bindParams (model Source.Model.prims) params (Mixed.inject slots args)
      (Source.Model.enter state) = some entry) :
    ∃ v last, Exec (model Source.Model.prims) .empty entry body (.returned v last) ∧
      SourceRead tag images (slot.bytes z) (Source.Model.leave state last) v := by
  have ok := valid.operands
  unfold prepared at ok
  obtain ⟨ls, first, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨is, fields, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨v, scalar, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  obtain ⟨t, ready, run⟩ := Locals.steps (Locals.start_ready layout bound) first
  obtain ⟨vs, eval, held⟩ := Traversal.eval_arguments (p := Source.Model.prims) ready.1 fields
  obtain ⟨result, last, step, read⟩ := runStore (s := state) slot z rfl valid.ctor valid.size
    valid.area valid.noWords (of_decide_eq_true valid.present) valid.type
    (of_decide_eq_true valid.distinct) (ready.2 _ _ scalar) eval held
  rw [valid.shape, ← valid.tag]
  exact ⟨result, last, run _ _ step, read⟩


/-- A direct allocation has the empty preparation. -/
theorem Checked.chain {params : List (Param .impure)} {slots : Mixed.Slots}
    {roots : List RootImage} {body : Code .impure} {loc : Site} {index tag : Nat}
    {images : List Image} {scalar : Scalar} {width : Nat}
    (valid : Checked params slots roots body loc index tag images scalar width) :
    Chain params slots roots body [] loc tag images scalar width where
  safe := rfl
  shape := valid.shape
  ctor := valid.ctor
  store := valid.store
  operands := by
    have fields : Traversal.arguments (Locals.start params slots roots).objects loc.args.toList =
        some images := valid.fields
    have word : (Locals.start params slots roots).words loc.scalar = some scalar := by
      change (parameterSlot loc.scalar params).bind _ = _
      rw [valid.position]
      simp [of_decide_eq_true valid.inBounds, valid.word]
    simp [prepared, Locals.prepare, fields, word]
  distinct := valid.distinct
  type := valid.type
  size := valid.size
  area := valid.area
  noWords := valid.noWords
  present := valid.present
  small := valid.small
  tag := valid.tag

end CertiLean.EndToEnd.Written
