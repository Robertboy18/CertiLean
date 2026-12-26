/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Linked
import CertiLean.Source.Claim.TableSteps

/-! # Repeated lookups in counted calls -/

namespace CertiLeanTest.Certify.CountedAnswers

open CertiLean.EndToEnd

/-- A caller can observe a different value on the second lookup. -/
def twice (key : String) : BaseIO (Option String × Option String) := do
  let x ← IO.getEnv key
  let y ← IO.getEnv key
  return (x, y)

/-- A path can be retained in the error or released on success. -/
def resolve (path : System.FilePath) : IO System.FilePath :=
  IO.FS.realPath path

certilean twice
certilean resolve
certilean System.FilePath.pathExists

example := (twice.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

#assert_axioms prefix CertiLean.Source.Model.CallFamily
#assert_axioms prefix CertiLean.Source.Model.FamilyOp
#assert_axioms CertiLean.Source.Model.RuntimeTable.step_unique
#assert_axioms CertiLean.Source.Model.RuntimeTable.call_of_outside CertiLean.Source.Model.RuntimeTable.lookup_name
#assert_axioms CertiLean.Source.Model.RuntimeOp.alone_of_withTables CertiLean.Source.Model.RuntimeOp.step_of_withTables
#assert_axioms CertiLean.CompCert.V318.Concrete.Runtime.TableCallsRefineAt.familyOp
#assert_axioms CertiLean.CompCert.V318.Concrete.Runtime.checkFamilyCall_sound
#assert_axioms CertiLean.CompCert.V318.Concrete.Runtime.checkFamilyCall_congr
#assert_axioms CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?_familyOp
#assert_axioms CertiLean.EndToEnd.familyDefines

end CertiLeanTest.Certify.CountedAnswers
