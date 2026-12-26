/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

namespace CertiLeanTest.Certify.StaticWriter

open CertiLean.Tactic.Certify CertiLean.EndToEnd

/-- A caller buffer and a persistent byte-array literal in a single call. -/
def appendBytes (dst : ByteArray) (i j n : Nat) (precise : Bool) (xs : List Nat) : ByteArray :=
  match xs with
  | [] => dst
  | _ :: _ => (⟨#[1, 2, 3]⟩ : ByteArray).copySlice i dst j n precise

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean appendBytes

/-- A general code map suffices, for all answers of foreign calls. No table or storage hypothesis
remains. -/
example (gives : CertiLean.Source.Model.ForeignAnswers)
    (codes : Lean.Name → CertiLean.CompCert.V318.Concrete.Value) :=
  (appendBytes.certified.refines_graph gives _ (.least _ _ _) codes :
    StaticGraphRuns _ appendBytes.certified.input appendBytes.certified.static_plan _ _ _ _ _ _)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms RouteWarmModuleCallRefinesAt.onGraphs RouteWarmModuleCallRefinesAt.staticGraphs
  appendBytes.certified.refines_graph

end CertiLeanTest.Certify.StaticWriter
