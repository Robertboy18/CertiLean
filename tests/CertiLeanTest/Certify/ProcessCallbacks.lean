/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Process.CallbackStartup

/-! Regression checks for process callback contracts. -/

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.EndToEnd.Closing
open CertiLean.Source.Model (ForeignAnswers)
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)

namespace CertiLeanTest.Certify.ProcessCallbacks

variable {input member : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {cls : Classes} {slots : Slots} {gives : ForeignAnswers}
  {initial : BlockAllocation}
  {ordinary : List Contract.Entry} {built : List Name} {depth : Nat}
  {state later : CertiLean.Runtime.State} {args : List SourceValue} {result : SourceValue}

private abbrev noneGiven : Nat → SourceCalls := fun _ _ _ _ _ _ => False

/-- A checked closure invocation has an actual C callee run in its
registered caller frame, even without a single externally supplied call. -/
theorem checkedCall (v : ChildProcess.WithCallbacks file member ordinary built True)
    (typed : file.TypedCells value) (registered : FixedTask.Registered slots initial)
    (other : Name → Value) (heap : CertiLean.Runtime.Heap)
    {decl : Decl .impure} {body : Code .impure}
    (found : decl ∈ file.declarations) (named : decl.name ∈ built)
    (isCode : decl.value = .code body) (object : result.IsObject)
    (exec : BodyCall (ChildProcess.source file cls slots value gives)
      file.globals file.declarations decl body
      (gradedCalls (ChildProcess.source file cls slots value gives)
        file.globals file.declarations built noneGiven depth) args state later result) :
    let codes := codePointerMap input.program (input.resolved.context input.runtime) other
    let base := CheckedTable.canonical input.program gives (ordinary ++ ChildProcess.entries cls slots gives)
    CalleeRunWithin input.program
      (nestedRouteBase input.program base (depth + 1) (MpzGhost.withMalloc initial heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection codes
      (ChildProcess.invariant slots file codes initial heap True) (file.warm value)
      decl.name args state later result := by
  have runs := v.graded (depth := depth + 1) (cls := cls) (gives := gives)
    (heap := heap) (calls := noneGiven) typed (CheckedTable.canonical_ready _ _ _)
    (codePointers_codePointerMap _ _ other) registered (fun _ _ => .empty)
  exact runs (name := decl.name) (.inr ⟨named, object, decl, found, rfl, body, isCode, exec⟩)

/-- No external hypothesis, even a relation containing every call, can
supply a call of a listed local function at depth zero or skip its body. -/
theorem noBypass (p : CertiLean.Runtime.Primitives) (globals : GlobalInfo)
    (P : List (Decl .impure)) (calls : Nat → SourceCalls)
    (name : Name) (localName : name ∈ built)
    (run : gradedCalls p globals P built calls depth name args state later result) :
    0 < depth ∧ ∃ decl ∈ P, decl.name = name ∧ ∃ body, decl.value = .code body ∧
      BodyCall p globals P decl body (gradedCalls p globals P built calls (depth - 1))
        args state later result := by
  cases depth with
  | zero => exact False.elim (run.1 localName)
  | succ n =>
    rcases run with external | ⟨_, _, real⟩
    · exact False.elim (external.1 localName)
    · exact ⟨Nat.succ_pos n, real⟩

/-- The body checker cannot call a missing operation or one with a
different prototype, even in a file declaring only one process method. -/
theorem realPrototype {program : CheckedProgram} {a : Action} {fn : Clight.Fundef}
    (matched : ChildProcess.MatchesPresent program)
    (checked : (ChildProcess.bindingsFor (ChildProcess.present program)).fundef a = some fn) :
    CheckedTable.definition program Action.symbol a = some fn ∧ fn = ChildProcess.callee a :=
  ⟨(List.map_inj_left.mp matched a a.mem_all).trans checked,
    (ChildProcess.binding_eq checked).2⟩

#assert_axioms checkedCall noBypass realPrototype ChildProcess.WithCallbacks.reached
  ChildProcess.WithCallbacks.graphRuns ChildProcess.WithCallbacks.installed

end CertiLeanTest.Certify.ProcessCallbacks
