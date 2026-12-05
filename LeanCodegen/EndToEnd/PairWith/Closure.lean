/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.PairWith.Certificate

/-!
# The partial-application helpers of `pairWith` in the concrete Clight model

The partial application `pap pair x` in `pairWith` is emitted as
`lean_alloc_closure((void*)(pair), 2, 1)` followed by
`lean_closure_set(_x, 0, x)`. This module instantiates the call targets of
`Concrete.Closure` for `pairWith`'s checked program `checked`:

* `closureHeader`, the declarations of `lean_alloc_closure` and
  `lean_closure_set` in the LP64 header `Config.lp64Facts.header`, chosen from
  `partialApplicationHeader`;
* `allocationIdentifier_not_mem` and `setterIdentifier_not_mem`: the two
  helpers' identifiers are neither parameters nor variables of the lowered
  `pairWith` (checked by the kernel).
-/

namespace LeanCodegen.EndToEnd.PairWith

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- The declarations of `lean_alloc_closure` and `lean_closure_set` in `Config.lp64Facts.header`. -/
noncomputable def closureHeader :
    PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        Config.lp64Facts.header :=
  Classical.choice partialApplicationHeader

/-- The identifier of `lean_alloc_closure` is not declared by the lowered `pairWith`. -/
theorem allocationIdentifier_not_mem
    (closure :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        Config.lp64Facts.header) :
    closure.allocationIdentifier ∉
      (pairWithLowered.function.parameters ++
        pairWithLowered.function.variables).map Prod.fst := by
  obtain ⟨identifier, computed, absent⟩ :
      ∃ identifier,
        clightContext.identifier PartialApplicationHeaderClight.allocationName =
            some identifier ∧
          identifier ∉
            (pairWithLowered.function.parameters ++
              pairWithLowered.function.variables).map Prod.fst :=
    ⟨_, rfl, by decide +kernel⟩
  rw [Option.some.inj (closure.allocationIdentifier_eq.symm.trans computed)]
  exact absent

/-- The identifier of `lean_closure_set` is not declared by the lowered `pairWith`. -/
theorem setterIdentifier_not_mem
    (closure :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        Config.lp64Facts.header) :
    closure.setterIdentifier ∉
      (pairWithLowered.function.parameters ++
        pairWithLowered.function.variables).map Prod.fst := by
  obtain ⟨identifier, computed, absent⟩ :
      ∃ identifier,
        clightContext.identifier PartialApplicationHeaderClight.setterName =
            some identifier ∧
          identifier ∉
            (pairWithLowered.function.parameters ++
              pairWithLowered.function.variables).map Prod.fst :=
    ⟨_, rfl, by decide +kernel⟩
  rw [Option.some.inj (closure.setterIdentifier_eq.symm.trans computed)]
  exact absent

end LeanCodegen.EndToEnd.PairWith
