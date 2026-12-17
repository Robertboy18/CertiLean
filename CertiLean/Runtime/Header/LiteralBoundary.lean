/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Extern

namespace CertiLean.EmitC.LiteralHeaderClight

/-- The Clight2 builder retains the literal bodies and resolves each of their external dependencies. -/
theorem certificate_of_build (context : ToClight.Context) (imports : List String) (header : Program.HeaderBoundary)
    (built : RuntimeHeaderClight.build context imports = .ok header) : Nonempty (BoundaryCertificate context header) := by
  have external := RuntimeHeaderClight.externalBoundaryCertificate_of_build context imports header
  obtain ⟨decimal⟩ := external _ (cstrToNatSpec_mem_externalSpecs context) built
  obtain ⟨string⟩ := external _ (mkStringUncheckedSpec_mem_externalSpecs context) built
  obtain ⟨large⟩ := external _ (bigUSizeToNatSpec_mem_externalSpecs context) built
  lowering_cases built [RuntimeHeaderClight.build] with _ initIds literalIds _
  subst built
  let ids := LiteralInlineClight.identifierCertificate_of_identifiers context literalIds hliteralIds
  have largeId : literalIds.bigUSizeToNat = large.identifier :=
    Option.some.inj (ids.bigUSizeToNatIdentifier_eq.symm.trans large.identifier_eq)
  refine ⟨⟨initIds, literalIds, ⟨ids.usizeToNatIdentifier_eq, ids.unsignedToNatIdentifier_eq, ids.parameterIdentifier_eq,
    ids.bigUSizeToNatIdentifier_eq, ids.firstCallTemporaryIdentifier_eq, ids.secondCallTemporaryIdentifier_eq,
    List.mem_append_left _ (.head _), List.mem_append_left _ (.tail _ (.tail _ (.head _))),
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))), ?_⟩, ⟨decimal, string, large⟩⟩⟩
  rw [largeId]
  exact large.member

end CertiLean.EmitC.LiteralHeaderClight
