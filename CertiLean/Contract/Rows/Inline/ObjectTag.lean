/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.NewObjects
public import CertiLean.Contract.Rows.Inline.NewObjects
public import CertiLean.Simulation.Concrete.Cases.ObjTagNat
import all Init.Prelude

/-!
# The constructor tag as a natural

The row of `getObjTagNat` uses the same Clight1 bodies as the proof
for generated constructor discriminants. It needs just the offset of
`m_tag` and the scalar test in the ordinary data runtime. The source
domain is exactly `Prim.objTagNat`. In particular a tagged argument
outside the range of C `unsigned` is excluded by `objectTag?`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ObjectTag

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open ObjectBody (defined object object_same)
open IsScalarRuntimeLayer (cast_tag_uint8 tagRead_lt)
open CertiLean.Source.Model (Prim)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The generated-main functions are already in Clight1 form. -/
abbrev pointer := GeneratedMain.Clight1Header.pointerTagFunction
  Program.GeneratedMainInlineHeader.identifiers

abbrev tag := GeneratedMain.Clight1Header.objectTagFunction
  Program.GeneratedMainInlineHeader.identifiers

/-- lean.h, lines 617–619 and 764–770. The type parameter is erased. -/
def code : Code where
  symbol := "lean_obj_tag_nat"
  function := ObjectTagNatClight.objectTagNatFunction cName
  callees := [defined "lean_obj_tag" tag, Inline.box, Inline.isScalar, Inline.unbox,
    defined "lean_ptr_tag" pointer]
  fields := [tagField]
  dropped := [true, false]

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}

private theorem pointer_reads {b : Block} {w : UInt32} (within : code.In p)
    (valid : m.validBlock b)
    (read : Memory.dereference ScalarClight.signedIntType m b (Offset.ofInt 4)
      (.bits .i32 .unsigned 24 8) (.int w)) :
    Reads p rt m pointer [.pointer b Offset.zero] (.int w) :=
  .of_body (List.pairwise_singleton _ _) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .return (.member (.first object_same) (within.offsets tagField (.head _)) valid read)
      fun later => cast_tag_uint8 p rt later (tagRead_lt read)

private theorem heap_reads {b : Block} {w : UInt32} (within : code.In p)
    (scalars : IsScalarRuntimeLayer.Includes rt) (valid : m.validBlock b)
    (read : Memory.dereference ScalarClight.signedIntType m b (Offset.ofInt 4)
      (.bits .i32 .unsigned 24 8) (.int w)) :
    Reads p rt m tag [.pointer b Offset.zero] (.int w) :=
  .of_body (List.pairwise_singleton _ _) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, scalars.call (.heap (by decide))⟩) <| .next <|
    .ifThenElse false (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      by decide +kernel⟩ (.cons (.first object_same) (fun _ => rfl) .nil)
      (pointer_reads within valid read) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

private theorem scalar_reads {n : Nat} (within : code.In p)
    (scalars : IsScalarRuntimeLayer.Includes rt) (small : n < Source.Model.bound) :
    Reads p rt m tag [.long (taggedWord n)] (.int (UInt32.ofNat n)) :=
  .of_body (List.pairwise_singleton _ _) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .external ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, scalars.call (.tagged (MpzGhost.taggedWord_odd small))⟩) <| .next <|
    .ifThenElse true (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.head _)))), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) (ObjectBody.unbox_reads small) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun later =>
      IsScalarRuntimeLayer.cast_payload_uint32 p rt later n

/-- Widen the unsigned result exactly once and pass it to lean_box. -/
theorem boxed_reads {v : Value} {n : Nat} (within : code.In p) (fits : n < UInt32.size)
    (cast : ∀ m, (clightModel p rt).cast v object object m = some v)
    (read : Reads p rt m tag [v] (.int (UInt32.ofNat n))) :
    Reads p rt m code.function [v] (.long (taggedWord n)) := by
  have boxed := ObjectBody.box_reads (program := p) (runtime := rt) (memory := m)
    (UInt32.ofNat n).toUInt64
  rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat_of_lt' fits] at boxed
  exact .of_body (List.pairwise_singleton _ _) rfl rfl ⟨cast, trivial⟩ fun _ =>
    .sequence <| .sequence <|
    .call ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.first object_same) cast .nil) read <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩
      (.cons (.temporary (ite_eq_left rfl)) (fun _ => rfl) .nil) boxed <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- Both scalar and heap constructor arguments use the unmodified source step. -/
@[inline_row getObjTagNat]
theorem refines : Refines (Prim ``getObjTagNat) Untied code := by
  refine refines_of_reads untied_keeps ?_ ?_ (by simp [code])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.untied
      ⟨[.tagged 0, .tagged 0], _, _, .objTagNat (t := 0) rfl, by passes⟩)
  · intro _ _ _ _ step
    obtain ⟨_, _, _, _, same, _⟩ := step.objTagNat_inv
    exact same
  intro p rt ids ghost within data _ args state final result step reserved a m vs rel _ related
  obtain ⟨erased, value, n, rfl, rfl, tagged, rfl⟩ := step.objTagNat_inv
  obtain ⟨disc, found⟩ := Source.Model.objectTag?_eq_some.mp tagged
  change a.ArgumentsRelation [value] vs at related
  cases related with
  | cons head tail =>
    cases tail
    have representation := head.representation
    cases disc with
    | tagged payload fits =>
      cases Option.some.inj (show some payload = some n from found)
      cases representation with
      | tagged _ small =>
        exact ⟨_, boxed_reads within fits (fun _ => rfl) (scalar_reads within data.isScalar small),
          .tagged _ small, trivial⟩
    | heap address obj lookup os us bytes constructor =>
      have same : obj.header.tag = n := by
        simpa [CertiLean.Runtime.Value.caseTag?, lookup] using found
      subst n
      have layout := (rel.constructors address obj os us bytes lookup constructor).layout
      cases representation with
      | heap _ =>
        exact ⟨_, boxed_reads within layout.tagFits (fun _ => rfl)
          (heap_reads within data.isScalar layout.validBlock layout.tagRead),
          .tagged _ (Nat.lt_trans layout.tagFits (by decide)), trivial⟩

end CertiLean.Tactic.Header.Inline.ObjectTag
