/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ParamTest
import all CertiLean.Tactic.Certify.Route.TagRun

/-! # Switching between several represented arguments

At each program point a local has a known scalar or an object path.
The checker follows the selected alternative at each switch, including
when the discriminator changes from one argument to another and back.
Bindings and projections replace any previous fact about a destination.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Pattern
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight ProjectTest
open CertiLean.Runtime (Scalar State Heap)

/-- A known unboxed value or observations of a represented object. -/
inductive Fact where
  | scalar (value : Scalar)
  | root (path : Path)

def Holds (heap : Heap) : Fact → SourceValue → Prop
  | .scalar q, v => v = .scalar q
  | .root path, v => reads heap path v = true ∧ TagImage.bounded path.layout = true

abbrev Locals := FVarId → Option Fact

def set (ctx : Locals) (x : FVarId) (fact : Fact) : Locals :=
  fun y => if y.name = x.name then some fact else ctx y

def Live (ctx : Locals) (s : State) : Prop :=
  ∀ x fact, ctx x = some fact → ∃ v, s.read x = some v ∧ Holds s.heap fact v

theorem Live.write {ctx s} (live : Live ctx s) (x : FVarId) (v : SourceValue)
    {fact : Fact} (holds : Holds s.heap fact v) : Live (set ctx x fact) (s.write x v) := by
  intro y f h
  unfold set at h
  simp only [State.read_write, State.write_heap]
  split at h <;> rename_i same <;> simp only [same, ↓reduceIte]
  · cases h
    exact ⟨_, rfl, holds⟩
  · exact live y f h

def tag? : Fact → Option Nat
  | .scalar (.uint8 b) => some b.toNat
  | .root (.last info) | .root (.stored true info ..) | .root (.project true info ..) =>
    some info.cidx
  | _ => none

private theorem Holds.tag {s : State} {fact v n}
    (holds : Holds s.heap fact v) (known : tag? fact = some n) (small : Bool) :
    Runtime.Value.readTag? small v s = some n := by
  cases fact with
  | scalar q =>
    cases q <;> try contradiction
    rename_i b
    change v = .scalar (.uint8 b) at holds
    obtain rfl := Option.some.inj known
    exact holds.symm ▸ Runtime.Value.readTag?_uint8 small b s
  | root path =>
    suffices h : TagImage.tag? s.heap v = some n ∧ n < 2 ^ 32 by
      apply Runtime.Value.readTag?_of_caseTag? _ (fun _ => h.2)
      cases v <;> first | exact h.1 | cases h.1
    obtain ⟨read, bound⟩ := holds
    cases path with
    | last info =>
      obtain rfl := Option.some.inj known
      exact ⟨beq_iff_eq.mp read, of_decide_eq_true bound⟩
    | stored tested info off b =>
      cases tested <;> try contradiction
      obtain rfl := Option.some.inj known
      exact ⟨by simpa [reads] using (Bool.and_eq_true_iff.mp read).1,
        of_decide_eq_true bound⟩
    | project tested info slot child =>
      cases tested <;> try contradiction
      obtain rfl := Option.some.inj known
      exact ⟨by simpa [reads] using (Bool.and_eq_true_iff.mp read).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp bound).1⟩
    | byte | siblings => contradiction

/-- Derive the destination solely from the actual operand, slot, offset
and width of the recorded projection. -/
def next? (ctx : Locals) (l : LetDecl .impure) : Option Fact :=
  match l.value with
  | .oproj i x =>
    match ctx x with
    | some (.root (.project _ _ slot child)) => if i = slot then some (.root child) else none
    | _ => none
  | .sproj words off x =>
    match ctx x with
    | some (.root (.stored _ info pos b)) =>
      if words = info.size + info.usize ∧ off = pos then
        some (.scalar (.uint8 b)) else none
    | _ => none
  | .unbox x =>
    match ctx x with
    | some (.root (.byte b)) =>
      some (.scalar (.uint8 b))
    | _ => none
  | _ => none

def typed (l : LetDecl .impure) : Fact → Prop
  | .scalar (.uint8 _) => l.type = ImpureType.uint8
  | _ => True

private theorem advance {p : Runtime.Primitives} {s : State} {ctx next}
    {l : LetDecl .impure} {tail result}
    (unbox : p.unbox = Runtime.UnboxEvaluation .little) (live : Live ctx s)
    (step : next? ctx l = some next) (ty : typed l next)
    (k : ∀ t, Live (set ctx l.fvarId next) t →
      ∃ u, Exec (Runtime.model p) .empty t tail (.returned (.scalar result) u)) :
    ∃ u, Exec (Runtime.model p) .empty s (.let l tail) (.returned (.scalar result) u) := by
  unfold next? at step
  split at step <;> try contradiction
  · rename_i i x rhs
    split at step <;> try contradiction
    rename_i tested info slot child prior
    split at step <;> try contradiction
    rename_i same
    subst slot
    cases step
    obtain ⟨v, lookup, read, bounded⟩ := live x _ prior
    simp only [reads, Bool.and_eq_true, Option.any_eq_true] at read
    obtain ⟨_, w, field, more⟩ := read
    obtain ⟨u, run⟩ := k _ (live.write l.fvarId w ⟨more, (Bool.and_eq_true_iff.mp bounded).2⟩)
    exact ⟨u, TagImage.project lookup field (by simp [TagImage.next?, rhs, guard]) run⟩
  · rename_i words off x rhs
    split at step <;> try contradiction
    rename_i tested info pos b prior
    split at step <;> try contradiction
    rename_i eq
    obtain ⟨rfl, rfl⟩ := eq
    cases step
    obtain ⟨v, lookup, read, _⟩ := live x _ prior
    simp only [reads, Bool.and_eq_true, beq_iff_eq] at read
    obtain ⟨u, run⟩ := k _ (live.write l.fvarId (.scalar (.uint8 b)) rfl)
    exact ⟨u, afterLoad lookup read.2 rhs ty run⟩
  · rename_i x rhs
    split at step <;> try contradiction
    rename_i b prior
    cases step
    change l.type = ImpureType.uint8 at ty
    obtain ⟨v, lookup, read, _⟩ := live x _ prior
    cases v <;> try contradiction
    rename_i payload
    have same : payload = b.toNat := beq_iff_eq.mp read
    subst payload
    obtain ⟨u, run⟩ := k _ (live.write l.fvarId (.scalar (.uint8 b)) rfl)
    refine ⟨u, Exec.letStep (rt := Runtime.model p) (state' := s)
      (value := Runtime.Value.scalar (.uint8 b)) ?_ run⟩
    rw [rhs, ty]
    refine .unbox lookup ?_
    change p.unbox _ _ _ _ _
    rw [unbox]
    simpa using (Runtime.UnboxEvaluation.uint8 (byteOrder := .little)
      (payload := b.toNat) (state := s))

/-- A bounded inspection, with the bound used only in proof construction. -/
def check (result : Scalar) : Nat → Locals → Code .impure → Prop
  | 0, _, _ => False
  | _ + 1, ctx, .return y => ctx y = some (.scalar result)
  | fuel + 1, ctx, .let l tail =>
    if Parameter.terminal (.let l tail) then Field.literal? (.let l tail) = some result
    else
      match next? ctx l with
      | some fact => typed l fact ∧ check result fuel (set ctx l.fvarId fact) tail
      | none => False
  | fuel + 1, ctx, .cases c =>
    match (ctx c.discr).bind tag? with
    | some n =>
      match selectAlt? n c.alts.toList with
      | some body => check result fuel ctx body
      | none => False
    | none => False
  | _ + 1, _, _ => False

theorem run {p : Runtime.Primitives} {s : State} {ctx code result fuel}
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (unbox : p.unbox = Runtime.UnboxEvaluation .little)
    (live : Live ctx s) (ok : check result fuel ctx code) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar result) t) := by
  induction fuel generalizing s ctx code with
  | zero => exact False.elim ok
  | succ fuel ih =>
    cases code with
    | «return» y =>
      obtain ⟨v, lookup, held⟩ := live y (.scalar result) ok
      change v = .scalar result at held
      exact ⟨_, .return (held ▸ lookup)⟩
    | «let» l tail =>
      rw [check] at ok
      split at ok
      · exact TagImage.literal s p lit ok
      · split at ok <;> try contradiction
        rename_i fact step
        exact advance unbox live step ok.1 fun _ next => ih next ok.2
    | cases c =>
      rw [check] at ok
      split at ok <;> try contradiction
      rename_i n ready
      split at ok <;> try contradiction
      rename_i body selected
      obtain ⟨fact, prior, known⟩ := Option.bind_eq_some_iff.mp ready
      obtain ⟨v, lookup, observed⟩ := live _ _ prior
      obtain ⟨u, exec⟩ := ih live ok
      exact ⟨u, .cases lookup (observed.tag known p.smallTags) selected exec⟩
    | _ => exact False.elim ok

end CertiLean.EndToEnd.Pattern
