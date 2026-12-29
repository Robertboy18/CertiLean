/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Reachable generated scalar setter calls -/

namespace CertiLeanTest.Certify.GeneratedGraph

open CertiLean.EndToEnd CertiLean.Source.Claim
open CertiLean.CompCert.V318 Concrete.Runtime

structure Cell where
  count : UInt32
  label : String

def cell (n : UInt32) (s : String) : Cell := ⟨n, s⟩

#guard_msgs (drop all) in
certilean cell

private noncomputable abbrev entry := cell.certified.input

/-- The former list excluded the scalar setter of this function. -/
theorem oldList :
    calledExternalsCheckKey entry.program (entry.identifier :: entry.treeHelpers)
      (dispatcherExternals ++ Mixed.fallbacks entry) = false := by
  decide +kernel

/-- The same graph passes with the generated layers' actual signatures. -/
theorem fullGraph : Mixed.Closed entry :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The generated layers still cannot call an external absent from their
signatures. In particular, adding the setter changes no external contracts. -/
theorem exactNames :
    (GeneratedRuntime.functions.any bignumExternal) = false := by
  decide +kernel

#assert_axioms oldList fullGraph exactNames Mixed.Closed.functional
  Closing.Input.TreeCheck.functionalAt Closing.Input.TreeCheck.literalGraph

end CertiLeanTest.Certify.GeneratedGraph
