/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.TagRun
import all CertiLean.Tactic.Certify.Route.TagRun
import all CertiLean.Tactic.Certify.Route.TagImage

/-! # Scalar locals along an object test

Every local in the finite execution proof is justified by a read in
the current state. A write updates that information, including a write
of an object over a scalar. This lets straight paths and tests of
sibling fields use the same byte and terminal rules.
-/

@[expose] public section
namespace CertiLean.EndToEnd.ProjectTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight
open CertiLean.Runtime (Scalar State Heap)

def byte? (heap : Heap) (words off : Nat) : SourceValue → Option UInt8
  | .heap a => do
    let obj ← heap a
    let .constructor fields sizes bytes := obj.payload | none
    guard (words = fields.length + sizes.length)
    bytes[off]?
  | _ => none

/-- Scalar locals still available after the reads along a path.
A projection that overwrites a variable also clears its old value. -/
abbrev Saved := FVarId → Option Scalar

def update (saved : Saved) (x : FVarId) (new : Option Scalar) : Saved :=
  fun y => if y.name = x.name then new else saved y

def Live (saved : Saved) (s : State) : Prop :=
  ∀ y result, saved y = some result → s.read y = some (.scalar result)

theorem Live.write {saved s} (live : Live saved s) (x : FVarId)
    (v : SourceValue) (new : Option Scalar) (same : ∀ u, new = some u → v = .scalar u) :
    Live (update saved x new) (s.write x v) := by
  intro y result found
  unfold update at found
  rw [State.read_write]
  split at found <;> rename_i h <;> simp only [h, ↓reduceIte]
  · rw [same _ found]
  · exact live y result found

/-- A terminal arm may return the original scalar parameter or a byte
just read. In either case the exact local must contain that result. -/
def leaf (saved : Saved) (result : Scalar) : Code .impure → Prop
  | .return y => saved y = some result
  | body => Field.literal? body = some result

/-- After a byte load, return a scalar or test the byte. -/
def answer (saved : Saved) (scalar : Scalar) (b : UInt8) (x : FVarId) : Code .impure → Prop
  | .return y => update saved x (some (.uint8 b)) y = some scalar
  | code =>
    match Field.selected? x b.toNat code with
    | some arm => leaf (update saved x (some (.uint8 b))) scalar arm
    | none => False

def load (saved : Saved) (scalar : Scalar) (info : CtorInfo) (off : Nat) (b : UInt8)
    (x : FVarId) : Code .impure → Prop
  | .let l tail =>
    l.value = .sproj (info.size + info.usize) off x ∧
      l.type = ImpureType.uint8 ∧ answer saved scalar b l.fvarId tail
  | _ => False

theorem leafRun {p : Runtime.Primitives}
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    {s code scalar saved} (live : Live saved s) (ok : leaf saved scalar code) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  unfold leaf at ok
  split at ok
  · exact ⟨_, .return (live _ _ ok)⟩
  · exact TagImage.literal s p lit ok

theorem selectByte {p : Runtime.Primitives} {s : State} {x b code body r}
    (found : s.read x = some (.scalar (.uint8 b)))
    (selected : Field.selected? x b.toNat code = some body)
    (run : Exec (Runtime.model p) .empty s body r) :
    Exec (Runtime.model p) .empty s code r := by
  unfold Field.selected? at selected
  split at selected <;> try contradiction
  rename_i c
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at selected
  obtain ⟨_, same, arm⟩ := selected
  unfold guard at same
  split at same <;> try contradiction
  rename_i equal
  have discr : c.discr = x := congrArg FVarId.mk equal
  rw [← discr] at found
  exact .cases found (Runtime.Value.readTag?_uint8 p.smallTags b s) arm run

theorem byteRun {p : Runtime.Primitives}
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    {x b s code scalar saved} (found : State.read s x = some (.scalar (.uint8 b)))
    (live : Live (update saved x (some (.uint8 b))) s)
    (ok : answer saved scalar b x code) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  unfold answer at ok
  split at ok
  · exact ⟨_, .return (live _ _ ok)⟩
  · split at ok <;> try contradiction
    rename_i body selected
    obtain ⟨t, run⟩ := leafRun (p := p) lit live ok
    exact ⟨t, selectByte found selected run⟩

/-- Run a scalar projection, then the given continuation in the updated state. -/
theorem afterLoad {p : Runtime.Primitives} {s : State} {x v words off b}
    {l : LetDecl .impure} {tail out}
    (found : s.read x = some v) (stored : byte? s.heap words off v = some b)
    (rhs : l.value = .sproj words off x) (type : l.type = ImpureType.uint8)
    (ran : Exec (Runtime.model p) .empty (s.write l.fvarId (.scalar (.uint8 b))) tail out) :
    Exec (Runtime.model p) .empty s (.let l tail) out := by
  refine Exec.letStep (rt := Runtime.model p) (state' := s)
    (value := Runtime.Value.scalar (.uint8 b)) ?_ ran
  rw [rhs, type]
  unfold byte? at stored
  split at stored <;> try contradiction
  obtain ⟨obj, get, body⟩ := Option.bind_eq_some_iff.mp stored
  split at body <;> try contradiction
  rename_i fields words data payload
  obtain ⟨_, size, byte⟩ := Option.bind_eq_some_iff.mp body
  unfold guard at size
  split at size <;> try contradiction
  rename_i count
  obtain ⟨lt, read⟩ := List.getElem?_eq_some_iff.mp byte
  refine .scalarProjection found (.constructor (bytes := [b]) get payload count rfl ?_ lt ?_)
  · cases p.byteOrder <;> rfl
  · rw [List.drop_eq_getElem_cons lt, read]
    rfl

theorem loadRun {p : Runtime.Primitives}
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    {s : State} {info : CtorInfo} {x v off b code scalar saved} (live : Live saved s)
    (found : s.read x = some v) (stored : byte? s.heap (info.size + info.usize) off v = some b)
    (ok : load saved scalar info off b x code) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  cases code <;> try exact False.elim ok
  rename_i l tail
  obtain ⟨rhs, type, result⟩ := ok
  obtain ⟨t, ran⟩ := byteRun (p := p) lit
    (Source.Model.read_write_same s l.fvarId (.scalar (.uint8 b)))
      (live.write _ _ _ (by simp)) result
  exact ⟨t, afterLoad found stored rhs type ran⟩

end CertiLean.EndToEnd.ProjectTest
