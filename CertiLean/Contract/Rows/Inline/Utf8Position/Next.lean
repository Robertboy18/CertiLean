/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Utf8Position.Advance
public import CertiLean.Contract.Rows.Inline.Utf8Position.Advance
import all Init.Data.String.Bootstrap

/-!
# Three entry points of the raw UTF-8 successor

The result bound implies the input bound. This includes the current
array table's calls and additionally the positions within a character.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position.Advance

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ArrayOp)

def step : Step :=
  onString (fun s n => (String.Pos.Raw.next s ⟨n⟩).byteIdx < Source.Model.bound)
    (fun s n => .tagged (String.Pos.Raw.next s ⟨n⟩).byteIdx)

theorem within : step.Within (.calls String.Pos.Raw.next) := by
  rintro _ _ _ _ _ ⟨s, _, n, rfl, rep, _, small, rfl, rfl⟩
  exact ⟨s, _, _, rfl, rep, ⟨n⟩, _, [], rfl, Or.inl rfl, rfl, Source.Model.NatRep.small small⟩

/-- The existing array operation admits positions at a character
boundary or beyond the end. The implementation also admits the
intervening byte indices. -/
theorem of_table : Step.Within (ArrayOp.table.Step .utf8Next) step := by
  rintro _ _ _ _ _ ⟨a, o, _, _, _, _, text, n, rfl, found, payload, rfl, fits, _, rfl, rfl⟩
  exact ⟨text, _, n, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩,
    Contract.StringPosition.lt_of_next fits, fits, rfl, rfl⟩

/-- Every raw position whose successor fits a tagged natural. -/
@[inline_row _root_.String.Pos.Raw.next]
theorem refines : Refines (.of (.calls String.Pos.Raw.next) step within) Objects code :=
  onString_refines (answer := fun s n => .long (taggedWord (String.Pos.Raw.next s ⟨n⟩).byteIdx))
    ⟨by decide +kernel, by decide +kernel, by simp [code, make]⟩ rfl
    (by decide +kernel) (by passes)
    (fun within live holds _ fits => run within live holds fits)
    (fun _ _ _ _ fits => ⟨.tagged _ fits, trivial⟩)

set_option linter.deprecated false in
/-- The deprecated API has the same source definition. -/
@[inline_row _root_.String.next]
theorem old_refines : Refines (.of (.calls String.next) step within) Objects code :=
  refines

/-- The opaque bootstrap API shares the runtime entry and this explicit step. -/
@[inline_row _root_.String.Internal.next]
theorem bootstrap_refines :
    Refines (.given ``_root_.String.Internal.next step) Objects code :=
  refines

end CertiLean.Tactic.Header.Inline.Utf8Position.Advance
