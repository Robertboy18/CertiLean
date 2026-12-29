/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.TagRun
import all CertiLean.Tactic.Certify.Route.TagRun
import all CertiLean.Tactic.Certify.Route.TagImage

/-! # Switches along object projections and on boxed enumeration fields

A field may be followed before or after a switch. At the end of the
path, a tagged byte can itself be the answer, or can select a final
literal. Use the finite constructor image only for the coverage witness.
-/

@[expose] public section
namespace CertiLean.EndToEnd.ProjectTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight
open CertiLean.Runtime (Scalar State Heap)

/-- Steps in one source pattern. A projection can be unconditional or
follow a test of the enclosing constructor. -/
inductive Path where
  | last (info : CtorInfo)
  | project (tested : Bool) (info : CtorInfo) (slot : Nat) (next : Path)
  | byte (value : UInt8)
  | stored (tested : Bool) (info : CtorInfo) (offset : Nat) (value : UInt8)

/-- Layout for the caller witness, using an immediate for a boxed byte. -/
def Path.layout : Path → TagImage.Path
  | .last info => .last info
  | .project _ info slot child => .child info slot child.layout
  | .byte b => .last ⟨.anonymous, b.toNat, 0, 0, 0⟩
  | .stored _ info _ _ => .last info

/-- Place the observed scalar byte at the exact offset used by the
constructor. Other fields of the witness use tagged zero. -/
def sample : Path → HeapImage × ImageValue
  | .last info => TagImage.sample (.last info)
  | .project _ info slot next =>
    let (image, v) := sample next
    let fields := (List.replicate info.size (ImageValue.tagged 0)).set slot v
    (image ++ [TagImage.object info fields], .ref image.length)
  | .byte b => ([], .tagged b.toNat)
  | .stored _ info off b =>
    let blank := TagImage.object info (List.replicate info.size (.tagged 0))
    ([{ blank with scalarBytes := blank.scalarBytes.set off b }], .ref 0)

def byte? (heap : Heap) (words off : Nat) : SourceValue → Option UInt8
  | .heap a => do
    let obj ← heap a
    let .constructor fields sizes bytes := obj.payload | none
    guard (words = fields.length + sizes.length)
    bytes[off]?
  | _ => none

/-- A switch consumes the source tag. An unconditional projection
needs only the field. A byte must be an actual tagged immediate. -/
def reads (heap : Heap) : Path → SourceValue → Bool
  | .last info, v => TagImage.reads heap (.last info) v
  | .project tested info slot child, v =>
    (!tested || TagImage.tag? heap v == some info.cidx) &&
      (TagImage.field? heap slot v).any (reads heap child)
  | .byte b, .tagged n => n == b.toNat
  | .byte _, _ => false
  | .stored tested info off b, v =>
    (!tested || TagImage.tag? heap v == some info.cidx) &&
      byte? heap (info.size + info.usize) off v == some b

def valid (path : Path) : Bool :=
  let (image, root) := sample path
  TagImage.validImage 0 image && TagImage.validValue image.length root &&
    reads image.source.heap path root.source && TagImage.bounded path.layout

theorem witness {path} (ok : valid path = true) :
    (sample path).1.WellFormed ∧ (sample path).2.WellFormed (sample path).1.length ∧
    reads (sample path).1.source.heap path (sample path).2.source = true := by
  simp only [valid, Bool.and_eq_true] at ok
  exact ⟨(TagImage.imageOk ok.1.1.1).1, (TagImage.valueOk ok.1.1.2).1, ok.1.2⟩

def step? (tested : Bool) (tag slot : Nat) (x : FVarId) (code : Code .impure) :
    Option (FVarId × Code .impure) :=
  let arm := if tested then Field.selected? x tag code else some code
  arm.bind (TagImage.next? x slot)

/-- Switching on a byte can introduce a literal or return the loaded
local immediately. -/
def byteArm (scalar : Scalar) (b : UInt8) (x : FVarId) : Code .impure → Prop
  | .return y => y = x ∧ scalar = .uint8 b
  | code => Field.literal? code = some scalar

/-- After a byte load, return that byte or test it and return a literal. -/
def answer (scalar : Scalar) (b : UInt8) (x : FVarId) : Code .impure → Prop
  | .return y => y = x ∧ scalar = .uint8 b
  | code =>
    match Field.selected? x b.toNat code with
    | some arm => byteArm scalar b x arm
    | none => False

def load (scalar : Scalar) (info : CtorInfo) (off : Nat) (b : UInt8) (x : FVarId) :
    Code .impure → Prop
  | .let l tail =>
    l.value = .sproj (info.size + info.usize) off x ∧
      l.type = ImpureType.uint8 ∧ answer scalar b l.fvarId tail
  | _ => False

/-- All locals, types and literals are checked against the emitted code. -/
def check (scalar : Scalar) : Path → FVarId → Code .impure → Prop
  | .last info, x, code => TagImage.result? (.last info) x code = some scalar
  | .project tested info slot child, x, code =>
    match step? tested info.cidx slot x code with
    | some (y, tail) => check scalar child y tail
    | none => False
  | .byte b, x, .let l tail =>
    l.value = .unbox x ∧ l.type = ImpureType.uint8 ∧ answer scalar b l.fvarId tail
  | .byte _, _, _ => False
  | .stored tested info off b, x, code =>
    match if tested then Field.selected? x info.cidx code else some code with
    | some arm => load scalar info off b x arm
    | none => False

private theorem byteRun {p : Runtime.Primitives}
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    {x b s code scalar} (found : State.read s x = some (.scalar (.uint8 b)))
    (ok : answer scalar b x code) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  unfold answer at ok
  split at ok
  · obtain ⟨rfl, rfl⟩ := ok
    exact ⟨_, .return found⟩
  · split at ok <;> try contradiction
    rename_i body selected
    obtain ⟨t, run⟩ : ∃ t, Exec (Runtime.model p) .empty s body (.returned (.scalar scalar) t) := by
      unfold byteArm at ok
      split at ok
      · obtain ⟨rfl, rfl⟩ := ok
        exact ⟨_, .return found⟩
      · exact TagImage.literal s p lit ok
    unfold Field.selected? at selected
    split at selected <;> try contradiction
    rename_i c _
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at selected
    obtain ⟨_, same, arm⟩ := selected
    unfold guard at same
    split at same <;> try contradiction
    rename_i equal
    have discr : c.discr = x := congrArg FVarId.mk equal
    rw [← discr] at found
    exact ⟨t, .cases found (Runtime.Value.readTag?_uint8 p.smallTags b s) arm run⟩

private theorem loadRun {p : Runtime.Primitives}
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    {s : State} {info : CtorInfo} {x v off b code scalar}
    (found : s.read x = some v) (stored : byte? s.heap (info.size + info.usize) off v = some b)
    (ok : load scalar info off b x code) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  cases code <;> try exact False.elim ok
  rename_i l tail
  obtain ⟨rhs, type, result⟩ := ok
  obtain ⟨t, ran⟩ := byteRun (p := p) lit
    (Source.Model.read_write_same s l.fvarId (.scalar (.uint8 b))) result
  refine ⟨t, Exec.letStep (rt := Runtime.model p) (state' := s)
    (value := Runtime.Value.scalar (.uint8 b)) ?_ ran⟩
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

theorem run {s : State} {x v path code scalar}
    (found : s.read x = some v) (read : reads s.heap path v = true)
    (small : TagImage.bounded path.layout = true) (ok : check scalar path x code)
    (p : Runtime.Primitives)
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (unbox : p.unbox = Runtime.UnboxEvaluation .little) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  induction path generalizing s x v code with
  | last info => exact TagImage.run (path := .last info) found read small ok p lit
  | project tested info slot child ih =>
    simp only [Path.layout, TagImage.bounded, Bool.and_eq_true, decide_eq_true_eq] at small
    simp only [reads, Bool.and_eq_true, Option.any_eq_true] at read
    obtain ⟨tag, w, field, more⟩ := read
    unfold check at ok
    split at ok <;> try contradiction
    rename_i y tail step
    obtain ⟨t, ran⟩ := ih (Source.Model.read_write_same s y w) more small.2 ok
    unfold step? at step
    cases tested with
    | false => exact ⟨t, TagImage.project found field step ran⟩
    | true =>
      obtain ⟨body, selected, next⟩ := Option.bind_eq_some_iff.mp step
      simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at tag
      exact ⟨t, TagImage.select found tag small.1 selected
        (TagImage.project found field next ran)⟩
  | stored tested info off b =>
    simp only [reads, Bool.and_eq_true, beq_iff_eq] at read
    unfold check at ok
    cases tested with
    | false => exact loadRun lit found read.2 ok
    | true =>
      simp only [↓reduceIte] at ok
      split at ok <;> try contradiction
      rename_i body selected
      obtain ⟨t, ran⟩ := loadRun (p := p) lit found read.2 ok
      have tag : TagImage.tag? s.heap v = some info.cidx := by simpa using read.1
      exact ⟨t, TagImage.select found tag (of_decide_eq_true small) selected ran⟩
  | byte b =>
    cases v <;> try contradiction
    rename_i payload
    have eq : payload = b.toNat := beq_iff_eq.mp read
    subst payload
    cases code <;> try exact False.elim ok
    rename_i l tail
    obtain ⟨rhs, type, result⟩ := ok
    obtain ⟨t, ran⟩ := byteRun (p := p) lit
      (Source.Model.read_write_same s l.fvarId (.scalar (.uint8 b))) result
    refine ⟨t, Exec.letStep (rt := Runtime.model p) (state' := s)
      (value := Runtime.Value.scalar (.uint8 b)) ?_ ran⟩
    rw [rhs, type]
    refine .unbox found ?_
    change p.unbox _ _ _ _ _
    rw [unbox]
    simpa using (Runtime.UnboxEvaluation.uint8 (byteOrder := .little)
      (payload := b.toNat) (state := s))

end CertiLean.EndToEnd.ProjectTest
