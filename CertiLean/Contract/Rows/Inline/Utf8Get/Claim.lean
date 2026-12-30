/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Utf8Get.Run
public import CertiLean.Contract.Rows.Inline.Utf8Get.Run
import all Init.Data.String.Bootstrap

/-!
# Raw character lookup on represented strings

The plain reader accepts every tagged index. Its default is the
one-byte character 'A', even inside a multi-byte character. The strict
reader has an explicit validity and bounds premise excluding panic.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Get.Mode

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ArrayOp)
open Utf8Position

def step (mode : Mode) : Step :=
  onString mode.allowed (fun text n => .scalar (.uint32 (String.Pos.Raw.get text ⟨n⟩).val))

theorem within (mode : Mode) : mode.step.Within (.calls String.Pos.Raw.get) := by
  rintro _ _ _ _ _ ⟨s, _, n, rfl, rep, _, _, rfl, rfl⟩
  exact ⟨s, _, _, rfl, rep, ⟨n⟩, _, [], rfl, Or.inl rfl, rfl, rfl⟩

/-- The source array-table calls are included in the domain of the
ordinary reader. -/
theorem of_table : Step.Within (ArrayOp.table.Step .utf8Get) get.step := by
  rintro _ _ _ _ _ ⟨a, o, _, _, _, _, text, n, rfl, found, payload, rfl, small, _, rfl, rfl⟩
  exact ⟨text, _, n, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, small, trivial, rfl, rfl⟩

theorem implements (mode : Mode) : Refines mode.step Objects mode.code :=
  onString_refines (answer := fun s n => .int (String.Pos.Raw.get s ⟨n⟩).val)
    ⟨by cases mode <;> decide +kernel, by cases mode <;> decide +kernel,
      by simp [code, make]⟩ rfl
    (by cases mode <;> simp only [allowed] <;> first | trivial | exact ⟨by decide +kernel, by simp⟩)
    (by cases mode <;> passes) mode.run (fun _ _ _ _ _ => ⟨.uint32 _, trivial⟩)

/-- The ordinary reader, including invalid raw indices. -/
@[inline_row _root_.String.Pos.Raw.get]
theorem get_refines :
    Refines (.of (.calls String.Pos.Raw.get) get.step get.within) Objects get.code :=
  get.implements

set_option linter.deprecated false in
/-- The deprecated spelling of the ordinary reader. -/
@[inline_row _root_.String.get]
theorem old_get_refines :
    Refines (.of (.calls String.get) get.step get.within) Objects get.code :=
  get_refines

/-- The opaque bootstrap spelling with an explicit source step. -/
@[inline_row _root_.String.Internal.get]
theorem internal_get_refines :
    Refines (.given ``_root_.String.Internal.get get.step) Objects get.code :=
  get_refines

/-- The strict reader at a valid position strictly before the end. -/
@[inline_row _root_.String.Pos.Raw.get!]
theorem bang_refines :
    Refines (.of (.calls String.Pos.Raw.get!) bang.step bang.within) Objects bang.code :=
  bang.implements

set_option linter.deprecated false in
/-- The deprecated strict reader, under the same validity and bounds checks. -/
@[inline_row _root_.String.get!]
theorem old_bang_refines :
    Refines (.of (.calls String.get!) bang.step bang.within) Objects bang.code :=
  bang_refines

end CertiLean.Tactic.Header.Inline.Utf8Get.Mode
