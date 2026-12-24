/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Counted.StaticReached
import CertiLeanTest.Certify.HeaderOnceShapedModule

/-!
# A once-read shaped module claim at memories reached from a world with statics

`EndToEnd.ContractOnceShapedModuleCallRefinesOver.staticReachedRuns` gives every claim of the
contract module route with once reads at shaped members (`HeaderContractOnceShapedModuleCallRefines`
at the inline-closure header) as `EndToEnd.CountedStaticReachedRuns`: the run from every memory
reached from an initial world with statics where the once cells are warm, with the counts, the MPZ
tie and the heap frontier derived there and the shapes of the arguments the only premise on them.
The theorem is one proof for every program, table of once cells, shape context, module, function
and body; `HeaderOnceShapedModule.fA` is one example, at every stored value of its cells.
-/

namespace CertiLeanTest.Certify.OnceShapedStaticReached

open CertiLean
open CertiLean.EndToEnd
open CertiLeanTest.Certify.HeaderOnceShapedModule

/-- The claim of `fA` at the memories reached from a world with statics. -/
theorem fA_staticReached :
    type_of% (fun value typed =>
      ContractOnceShapedModuleCallRefinesOver.staticReachedRuns (fA.certified.refines value typed)) :=
  fun value typed =>
    ContractOnceShapedModuleCallRefinesOver.staticReachedRuns (fA.certified.refines value typed)

/-- It is the run of the function of `fA` from the source arguments themselves, at the caller
premise that the cells of `fA` with the stored values `value` are warm. -/
example := (fA_staticReached : ∀ value _typed,
  CountedStaticReachedRuns fA.certified.program _ _ _ id
    (CompCert.V318.Concrete.Runtime.OnceStatics.Warm fA.certified.program.input ⟨_, value⟩)
    fA.certified.function fA.certified.declaration fA.certified.code _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms fA_staticReached

end CertiLeanTest.Certify.OnceShapedStaticReached
