/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Counted.Externs
import CertiLean.EndToEnd.Closing.Route.CellIndex
import CertiLean.EndToEnd.Closing.Route.Names
import CertiLean.Contract.Route.Body

namespace CertiLeanTest.Certify.SharedChecks

open CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

/-- The reference may be any checked entry in the same recording, even
when the current function has different parameters and local variables. -/
example (input reader : Closing.Input) (same : input.recording = reader.recording)
    (ready : reader.RouteCalleeReady) (own : input.entryChecksWithNames true = true) :
    input.RouteCalleeReady := by
  apply input.of_checkedRecording reader same rfl ready
  rwa [Closing.Input.withEvaluation_eq]

/-- With stronger switches, when the missing operations form a subset,
the revised check never needs to consult the program's definitions. -/
example {need next : RouteConfig} {program : CertiLean.CompCert.V318.Concrete.CheckedProgram}
    {excluded omitted : List Lean.Name} (checked : TablesDefined need program excluded)
    (subset : next.missing omitted ⊆ need.missing excluded) : TablesDefined next program omitted := by
  apply checked.recheck
  have empty : ((next.missing omitted).filter fun symbol =>
      !(need.missing excluded).contains symbol) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro symbol h
    obtain ⟨listed, fresh⟩ := List.mem_filter.mp h
    simp [subset listed] at fresh
  rw [empty]
  rfl

section
open Lean Lean.Compiler.LCNF

-- Dropping the release invariant at a full call is safe only when the
-- continuation has no decrement or callback and cannot reenter a live join.
example (d : LetDecl .impure) (f : Name) (args : Array (Arg .impure)) (x : FVarId) :
    let call := { d with value := .fap f args }
    let release := Code.dec (pu := .impure) x 1 true false none
    RouteSuffix.check false false (release (.let call (.return x))) = true ∧
    RouteSuffix.check false false (.let call (release (.return x))) = false ∧
    RouteSuffix.check false false
      (.let call (.let { d with value := .fvar x args } (.return x))) = false ∧
    RouteSuffix.check false true (.let call (.return x)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩
end

open CertiLean.CompCert.V318.Clight

private def slot : GlobDef := .variable ⟨.pointer .void {}, [.int64 0], false, false⟩

private def state (value : UInt32) : GlobDef :=
  .variable ⟨.array (.int .i32 .unsigned {}) 2 {}, [.int32 value, .int32 0], false, false⟩

/-- The initialized slot and cell pass the original check by indexed lookup. -/
example : OnceStatics.cellsDefinedCheck [(.one, slot), (.bit0 .one, state 0)]
    [(`cell, .one, .bit0 .one)] (fun _ => .int64) = true :=
  OnceStatics.of_indexedCells _ _ _ rfl

-- A second definition with a zero state cannot hide the first, warm one.
example : OnceStatics.indexedCells
    [(.one, slot), (.bit0 .one, state 1), (.bit0 .one, state 0)]
    [(`cell, .one, .bit0 .one)] (fun _ => .int64) = false := by rfl

end CertiLeanTest.Certify.SharedChecks
