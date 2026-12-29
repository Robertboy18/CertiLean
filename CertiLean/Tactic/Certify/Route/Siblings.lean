/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ScalarLocals
import all CertiLean.Tactic.Certify.Route.TagRun

/-! # Tests of several fields of the same constructor

Each selected projection has the original object as its operand.
An earlier field may select another projection, so the observations
must hold simultaneously in one heap, including both loaded bytes
and tags of object fields. The terminal rule uses the surviving locals.
-/

@[expose] public section
namespace CertiLean.EndToEnd.ProjectTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (Scalar State Heap)

/-- A field is either an object inspected by tag or an unboxed byte. -/
inductive Sibling where
  | tag (slot : Nat) (info : CtorInfo)
  | byte (offset : Nat) (value : UInt8)

namespace Sibling

def install (acc : HeapImage × ConstructorImage) :
    Sibling → HeapImage × ConstructorImage
  | .tag slot info =>
    let (image, root) := acc
    let (children, v) := TagImage.sample (.last info)
    let field := match v with
      | .tagged n => ImageValue.tagged n
      | .ref i => .ref (image.length + i)
    (image ++ children, { root with objectFields := root.objectFields.set slot field })
  | .byte off b =>
    (acc.1, { acc.2 with scalarBytes := acc.2.scalarBytes.set off b })

/-- Construct the common parent after allocating its observed children.
The ordinary image validator checks every reference, count and offset. -/
def sample (info : CtorInfo) (steps : List Sibling) : HeapImage × ImageValue :=
  let blank := TagImage.object info (List.replicate info.size (.tagged 0))
  let (image, root) := steps.foldl install ([], blank)
  if steps.isEmpty then TagImage.sample (.last info)
  else (image ++ [root], .ref image.length)

def reads (heap : Heap) (info : CtorInfo) (v : SourceValue) : Sibling → Bool
  | .tag slot child =>
    (TagImage.field? heap slot v).any fun w => TagImage.tag? heap w == some child.cidx
  | .byte off b => byte? heap (info.size + info.usize) off v == some b

/-- Each projection must leave the root available for the next one.
Intervening writes invalidate or replace the destination's prior value. -/
def check (info : CtorInfo) (result : Scalar) (x : FVarId) :
    List Sibling → Saved → Code .impure → Prop
  | [], saved, code => leaf saved result code
  | .tag slot child :: rest, saved, code =>
    match TagImage.next? x slot code with
    | some (y, body) =>
      match Field.selected? y child.cidx body with
      | some arm =>
        (x.name == y.name) = false ∧ decide (child.cidx < 2 ^ 32) = true ∧
          check info result x rest (update saved y none) arm
      | none => False
    | none => False
  | .byte off b :: rest, saved, code =>
    if rest.isEmpty then load saved result info off b x code
    else
      match code with
      | .let l body =>
        match Field.selected? l.fvarId b.toNat body with
        | some arm =>
          (x.name == l.fvarId.name) = false ∧ l.value = .sproj (info.size + info.usize) off x ∧
            l.type = ImpureType.uint8 ∧
            check info result x rest (update saved l.fvarId (some (.uint8 b))) arm
        | none => False
      | _ => False

theorem run {p : Runtime.Primitives}
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    {s : State} {saved info v x result steps code}
    (live : Live saved s) (found : s.read x = some v)
    (read : List.all steps (reads s.heap info v) = true)
    (ok : check info result x steps saved code) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar result) t) := by
  induction steps generalizing s saved code with
  | nil => exact leafRun lit live ok
  | cons head rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at read
    obtain ⟨one, others⟩ := read
    cases head with
    | tag slot child =>
      simp only [reads, Option.any_eq_true, beq_iff_eq] at one
      obtain ⟨w, field, tag⟩ := one
      unfold check at ok
      split at ok <;> try contradiction
      rename_i y body step
      split at ok <;> try contradiction
      rename_i arm selected
      obtain ⟨different, small, yes⟩ := ok
      have distinct : x.name ≠ y.name := by simpa using different
      obtain ⟨t, ran⟩ := ih (live.write y w none (by simp))
        (by simp [distinct, found]) others yes
      exact ⟨t, TagImage.project found field step (TagImage.select
        (Source.Model.read_write_same ..) tag (of_decide_eq_true small) selected ran)⟩
    | byte off b =>
      have stored := beq_iff_eq.mp one
      unfold check at ok
      split at ok
      · exact loadRun lit live found stored ok
      · split at ok <;> try contradiction
        rename_i l body
        split at ok <;> try contradiction
        rename_i arm selected
        obtain ⟨different, rhs, type, yes⟩ := ok
        have distinct : x.name ≠ l.fvarId.name := by simpa using different
        obtain ⟨t, ran⟩ := ih (live.write l.fvarId (.scalar (.uint8 b)) _ (by simp))
          (by simp [distinct, found]) others yes
        exact ⟨t, afterLoad found stored rhs type
          (selectByte (Source.Model.read_write_same ..) selected ran)⟩

end Sibling
end CertiLean.EndToEnd.ProjectTest
