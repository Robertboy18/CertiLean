/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.RecordInputs
public import CertiLean.Tactic.Certify.Route.ScalarLocals
import all CertiLean.EndToEnd.Claim.Retained.Traversal

/-! # Object result traversal after inspecting a scalar field

Inspect only the root, its observed byte and the actual scalar
arguments. Once a child is projected, its complete image is available
to the ordinary traversal. No partial record or unboxed byte can pass
that boundary as an object.
-/

@[expose] public section
namespace CertiLean.EndToEnd.RecordTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Source.Claim
open CertiLean.Runtime (State)
open Closing Closing.Input

inductive Fact where
  | root
  | byte (b : UInt8)
  | child (image : Image)

abbrev Locals := FVarId → Option Fact

def set (ctx : Locals) (x : FVarId) (fact : Fact) : Locals :=
  fun y => if y.name = x.name then some fact else ctx y

def Holds (r : Root) (s : State) (v : SourceValue) : Fact → Prop
  | .root => Seen r s v
  | .byte b => v = .scalar (.uint8 b)
  | .child i => ∃ n, Traversal.Ready true n s v i

def Live (r : Root) (s : State) (ctx : Locals) :=
  ∀ x f, ctx x = some f → ∃ v, s.read x = some v ∧ Holds r s v f

variable {r : Root} {s : State} {ctx : Locals} {p : Runtime.Primitives}

private theorem Holds.write {v f} (h : Holds r s v f) (x : FVarId) (w : SourceValue) :
    Holds r (s.write x w) v f := by
  cases f with
  | root => exact Seen.locals h rfl rfl
  | byte => exact h
  | child =>
    obtain ⟨n, ready⟩ := h
    exact ⟨n, ready.locals rfl rfl⟩

private theorem Live.write (live : Live r s ctx) (x : FVarId) (v : SourceValue)
    {f : Fact} (holds : Holds r s v f) :
    Live r (s.write x v) (set ctx x f) := by
  intro y g h
  unfold set at h
  simp only [State.read_write]
  split at h <;> rename_i same <;> simp only [same, ↓reduceIte]
  · cases h
    exact ⟨_, rfl, holds.write x v⟩
  · obtain ⟨w, read, held⟩ := live y g h
    exact ⟨w, read, held.write x v⟩

private def visible (ctx : Locals) (x : FVarId) : Option Image :=
  match ctx x with
  | some (.child i) => some i
  | _ => none

/-- Only a complete image can serve as the operand of an increment,
a constructor, or a return in the ordinary traversal. -/
@[no_expose] def finish (ctx : Locals) (fuel : Nat) (code : Code .impure) : Option Image := do
  let .done i ← Traversal.walk true (visible ctx) fuel code | none
  return i

private theorem Live.finish {fuel code i} (live : Live r s ctx)
    (ok : finish ctx fuel code = some i) :
    ∃ v t n, Exec (Runtime.model p) .empty s code (.returned v t) ∧ Image.read? n t v = some i := by
  have ready : Traversal.Reads true s (visible ctx) := by
    intro x j h
    unfold visible at h
    split at h <;> try contradiction
    rename_i seen
    cases h
    obtain ⟨w, bound, n, read⟩ := live x _ seen
    exact ⟨w, n, bound, read⟩
  obtain ⟨exit, computed, data⟩ := Option.bind_eq_some_iff.mp ok
  cases exit <;> try contradiction
  cases data
  exact Traversal.walk_exec ready computed rfl

def tag? (r : Root) : Fact → Option Nat
  | .root => some r.info.cidx
  | .byte b => some b.toNat
  | .child _ => none

private theorem Holds.tag {v f n} (held : Holds r s v f) (found : tag? r f = some n)
    (small : Bool) : Runtime.Value.readTag? small v s = some n := by
  cases f with
  | root =>
    obtain rfl := Option.some.inj found
    have fits : r.info.cidx < 2 ^ 32 := Nat.lt_of_le_of_lt r.ready.1 (by decide)
    change Seen r s v at held
    cases held with
    | immediate => exact Runtime.Value.readTag?_of_caseTag? rfl (fun _ => fits)
    | allocated cell tag _ _ _ _ _ _ =>
      refine Runtime.Value.readTag?_of_caseTag? ?_ (fun _ => fits)
      exact (congrArg (Option.map (·.header.tag)) cell).trans (congrArg some tag)
  | byte b =>
    obtain rfl := Option.some.inj found
    change v = .scalar (.uint8 b) at held
    exact held.symm ▸ Runtime.Value.readTag?_uint8 small b s
  | child => contradiction

/-- Reading the selected byte requires its exact position and word count. -/
def next? (r : Root) (ctx : Locals) (l : LetDecl .impure) : Option Fact :=
  match l.value with
  | .oproj j x =>
    match ctx x with
    | some .root => Fact.child <$> (rootImages r.children)[j]?
    | _ => none
  | .sproj words off x =>
    match ctx x, r.byte with
    | some .root, some (pos, b) =>
      if words = r.info.size + r.info.usize ∧ off = pos then some (.byte b) else none
    | _, _ => none
  | _ => none

def typed (l : LetDecl .impure) : Fact → Prop
  | .byte _ => l.type = ImpureType.uint8
  | _ => True

private theorem advance {next} {l : LetDecl .impure} {tail i}
    (live : Live r s ctx) (step : next? r ctx l = some next) (ty : typed l next)
    (k : ∀ t, Live r t (set ctx l.fvarId next) →
      ∃ v u n, Exec (Runtime.model p) .empty t tail (.returned v u) ∧ Image.read? n u v = some i) :
    ∃ v u n, Exec (Runtime.model p) .empty s (.let l tail) (.returned v u) ∧
      Image.read? n u v = some i := by
  unfold next? at step
  split at step <;> try contradiction
  · rename_i j x rhs
    split at step <;> try contradiction
    rename_i prior
    obtain ⟨child, slot, rfl⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨v, bound, held⟩ := live x _ prior
    change Seen r s v at held
    cases held with
    | immediate empty =>
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp slot
      simp only [Root.empty, beq_iff_eq] at empty
      rw [r.size] at lt
      omega
    | allocated cell _ data _ _ _ _ children =>
      obtain ⟨w, depth, hit, read⟩ := children j child slot
      obtain ⟨result, t, n, exec, value⟩ :=
        k _ (live.write l.fvarId w ⟨depth, read⟩)
      refine ⟨result, t, n, Exec.letStep (rt := Runtime.model p) (state' := s)
        (value := w) ?_ exec, value⟩
      rw [rhs]
      exact .objectProjection bound (.constructor cell data hit)
  · rename_i words off x rhs
    split at step <;> try contradiction
    rename_i pos b prior known
    split at step <;> try contradiction
    rename_i eq
    obtain ⟨rfl, rfl⟩ := eq
    cases step
    obtain ⟨v, bound, held⟩ := live x _ prior
    change Seen r s v at held
    cases held with
    | immediate empty =>
      have fits := r.bound
      simp [known] at fits
      simp only [Root.empty, beq_iff_eq] at empty
      omega
    | allocated cell _ data objects sizes _ bytes _ =>
      obtain ⟨result, t, n, exec, value⟩ :=
        k _ (live.write l.fvarId (.scalar (.uint8 b)) rfl)
      refine ⟨result, t, n, ProjectTest.afterLoad bound ?_ rhs ty exec, value⟩
      simp [ProjectTest.byte?, guard, cell, data, objects, sizes, bytes _ _ known]

/-- Follow the selected prefix, then inspect the whole remaining code. -/
def check (r : Root) (result : Image) : Nat → Locals → Code .impure → Prop
  | 0, _, _ => False
  | fuel + 1, ctx, .let l tail =>
    match next? r ctx l with
    | some fact => typed l fact ∧ check r result fuel (set ctx l.fvarId fact) tail
    | none => finish ctx (fuel + 1) (.let l tail) = some result
  | fuel + 1, ctx, .cases c =>
    match (ctx c.discr).bind (tag? r) with
    | some n =>
      match selectAlt? n c.alts.toList with
      | some body => check r result fuel ctx body
      | none => False
    | none => finish ctx (fuel + 1) (.cases c) = some result
  | fuel + 1, ctx, code => finish ctx (fuel + 1) code = some result

private theorem run {result fuel code} (live : Live r s ctx)
    (ok : check r result fuel ctx code) :
    ∃ v t n, Exec (Runtime.model p) .empty s code (.returned v t) ∧
      Image.read? n t v = some result := by
  induction fuel generalizing s ctx code with
  | zero => exact False.elim ok
  | succ fuel ih =>
    cases code with
    | «let» l tail =>
      rw [check] at ok
      split at ok
      · rename_i fact found
        exact advance live found ok.1 fun _ next => ih next ok.2
      · exact live.finish ok
    | cases c =>
      rw [check] at ok
      split at ok
      · rename_i n ready
        split at ok <;> try contradiction
        rename_i body selected
        obtain ⟨fact, prior, known⟩ := Option.bind_eq_some_iff.mp ready
        obtain ⟨v, bound, held⟩ := live _ _ prior
        obtain ⟨w, t, m, exec, image⟩ := ih live ok
        exact ⟨w, t, m, .cases bound (held.tag known p.smallTags) selected exec, image⟩
      · exact live.finish ok
    | _ => exact live.finish ok

def bind : List (Param .impure) → List UInt8 → Locals → Locals
  | p :: ps, b :: bs, prev => bind ps bs (set prev p.fvarId (.byte b))
  | _, _, prev => prev

def locals (x : Param .impure) (ps : List (Param .impure)) (xs : List UInt8) : Locals :=
  bind ps xs (set (fun _ => none) x.fvarId .root)

private theorem prepare {ps : List (Param .impure)} {xs : List UInt8}
    (p : Runtime.Primitives) (live : Live r s ctx) (arity : xs.length = ps.length) :
    ∃ t, bindParams (Runtime.model p) ps (scalars xs) s = some t ∧ Live r t (bind ps xs ctx) := by
  induction xs generalizing ps s ctx with
  | nil =>
    cases ps <;> first | contradiction | exact ⟨_, rfl, live⟩
  | cons b bs ih =>
    cases ps with
    | nil => contradiction
    | cons y ys =>
      exact ih (live.write y.fvarId (.scalar (.uint8 b)) rfl) (Nat.succ.inj arity)

theorem Frame.executes {i : Input} {shape x ps xs result fuel v}
    (frame : Frame i shape r xs x ps) (seen : Seen r s v)
    (checked : check r result fuel (locals x ps xs) i.code) (p : Runtime.Primitives) :
    ∃ entry w t n,
      bindParams (Runtime.model p) i.declaration.params.toList (v :: scalars xs)
        (Source.Model.enter s) = some entry ∧
      Exec (Runtime.model p) .empty entry i.code (.returned w t) ∧ Image.read? n t w = some result := by
  have empty : Live r (Source.Model.enter s) (fun _ => none) := by simp [Live]
  obtain ⟨entry, bound, live⟩ :=
    prepare p (empty.write (f := .root) x.fvarId v
      (seen.locals (t := Source.Model.enter s) rfl rfl)) frame.arity
  obtain ⟨w, t, n, exec, value⟩ := run (p := p) live checked
  rw [frame.params]
  exact ⟨entry, w, t, n, bound, exec, value⟩

end CertiLean.EndToEnd.RecordTest
