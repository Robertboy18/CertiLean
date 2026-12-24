/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.Surface
import CertiLean.EmitC.Upstream

/-! # Spelling of names supplied by the header -/

namespace CertiLeanTest.Header.RedeclarationSpelling

open CertiLean.EmitC

example : Surface.Linkage.afterHeader "lean_obj_tag_nat" = .fromHeader .objectTagNat := by
  decide +kernel

example : Surface.Linkage.afterHeader "lean_obj_tag_nat_probe" = .plain := by decide +kernel

example (name : String) : (Surface.Linkage.afterHeader name).render = "" :=
  Surface.Linkage.afterHeader_render name

example (moduleName : Lean.Name) (imports : Array Lean.Import) (body : String) :
    ∃ before after, Envelope.fileHeaderText moduleName imports ++ body =
      before ++ "#include <lean/lean.h>\n" ++ after ++ body := by
  obtain ⟨before, after, equal⟩ := Envelope.fileHeaderText_runtimeInclude moduleName imports
  exact ⟨before, after, by rw [equal]⟩

end CertiLeanTest.Header.RedeclarationSpelling
