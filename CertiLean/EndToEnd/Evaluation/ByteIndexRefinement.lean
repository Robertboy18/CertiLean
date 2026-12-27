/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation.ByteIndexSource
public import CertiLean.EndToEnd.FramedByteRefinement

/-! # Refinement of the byte-index caller

`Prepared.refines_of_byteTagSound` proves `Refines` for the selected lowered function and the code
of the recorded declaration, for every primitive interface satisfying `Source.Model.ByteTagSound`
(the box, tag read and release laws on bytes). Its premises are the `Candidate.Checked` checks and
the `SourceBody` shape of the declaration. It is not a refinement for arbitrary primitives.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ByteIndex

/-- Raw-code refinement for the recorded body under the three byte-operation laws. This is
not refinement for arbitrary primitives satisfying a literal-only contract. -/
theorem Prepared.refines_of_byteTagSound {recording root} (prepared : Prepared recording root)
    (checks : prepared.candidate.Checked) (body : SourceBody prepared.candidate.row.declaration)
    {code} (actual : prepared.candidate.row.declaration.value = .code code) :
    Refines prepared.linked.program prepared.candidate.row.lowered.function
      prepared.candidate.row.declaration.params.toList code Source.Model.ByteTagSound := by
  rw [body.parameters_eq]
  exact (prepared.framedByteRuns checks body actual).refines

end CertiLean.EndToEnd.ByteIndex
