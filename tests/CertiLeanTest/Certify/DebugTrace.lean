/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.EndToEnd.Union
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Certify.Debug.PrintGenerate
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Form
import CertiLean.Tactic.Certify.Report.ClosureRuns

/-! # Actual caller, stderr export and linked-program scope of a debug trace -/

open Lean Lean.Elab Lean.Meta CertiLean CertiLean.EndToEnd
open CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.ToClight

namespace CertiLeanTest.Certify.DebugTrace

-- Both recordings are checked with their own module's compilation.
run_cmd Command.liftTermElabM do
  let root := Name.num `_private.Init.System.IO 0 ++ `IO.eprintlnAux
  let output ← match ← (Imported.certifyRefinement root).run with
    | .ok checked => pure checked
    | .error why => throwError "stderr proof stopped at {why.phase} with {why.reason}"
  for suffix in [`input, `checkedFile, `bodies] do
    let term := mkConst (output.refines.getPrefix ++ suffix)
    addDefinition (`CertiLeanTest.Certify.DebugTrace.Writer ++ suffix) (← inferType term) term
      "The corresponding part of the checked stderr export."
  let cert ← match ← (Imported.certifyRefinement ``dbgTraceVal).run with
    | .ok checked => pure checked
    | .error why => throwError "trace proof stopped at {why.phase} with {why.reason}"
  let key := cert.refines
  let type := (← getConstInfo key).type
  let env ← getEnv
  let ((premises, _), atGraph) := claimReportWithReached env key
  unless premises == some #[DebugClaim.linkedStderr, DebugClaim.callbacks, DebugClaim.methods] &&
      atGraph.isSome && (unlistedBinders env key type).isEmpty do
    throwError "the trace lost an assumption {premises}"
  let some runs ← closureRuns? type | throwError "missing closure report"
  unless runs.hypotheses == #[``Debug.Print.ProgramRuns] do throwError "wrong closure scope"
  for wrong in [mkForall `h .default (mkConst ``True) type,
      mkApp type.appFn! (mkConst `wrong),
      mkApp2 type.appFn!.appFn! (mkConst `wrong) type.appArg!] do
    if (DebugClaim.read? env wrong).isSome then throwError "spurious trace claim"

/-- The actual implementation satisfies the signature, export and body checks. -/
theorem stderr : Debug.Print.Stderr Writer.checkedFile where
  checked := Writer.bodies
  found := List.mem_cons_self
  name := by kernel_rfl
  symbol := by kernel_rfl
  lookup := by kernel_rfl
  parameters := by kernel_rfl
  returns := by kernel_rfl
  convention := by kernel_rfl
  present := by intro; rfl
  statics := by kernel_rfl
  cells := by kernel_rfl
  closures := by kernel_rfl

noncomputable section

abbrev caller := dbgTraceVal.certified.input
abbrev helper := Writer.input
abbrev merged := caller.file.merge helper.file

/-- Both files agree where they share a symbol. -/
theorem compatible : caller.agreeCheck helper = true := by kernel_rfl

/-- The wrapper and writer preserve the same counted heap properties. -/
theorem sameHeap : Writer.checkedFile.need = dbgTraceVal.certified.checkedFile.need :=
  by kernel_rfl

/-- The overlap of the declarations passes the actual linker check. -/
theorem agreed : caller.file.Agree helper.file :=
  Closing.Input.agree_of_agreeCheck (by kernel_rfl) (by kernel_rfl) compatible

/-- The linker retains the debug reader. -/
theorem reader : merged.Contains caller.whole :=
  Clight.ProgramInput.merge_contains_left agreed caller.file_names_nodup helper.file_names_nodup

/-- The linker retains the IO writer. -/
theorem writer : merged.Contains helper.whole :=
  Clight.ProgramInput.merge_contains_right agreed caller.file_names_nodup helper.file_names_nodup

/-- Every global in this concrete merge has a valid initial allocation. -/
theorem starts : ∃ m, Global.initialMemory merged = some m := by
  refine Global.initialMemory_exists merged (.of_files reader.nodup fun _ member => ?_)
  rcases Clight.ProgramInput.mem_of_mem_merge agreed helper.file_names_nodup member with h | h
  · exact ⟨_, caller.file_initialMemoryReady (by kernel_rfl), h, fun _ mem =>
      reader.name_mem (List.mem_map_of_mem mem)⟩
  · exact ⟨_, helper.file_initialMemoryReady (by kernel_rfl), h, fun _ mem =>
      writer.name_mem (List.mem_map_of_mem mem)⟩

abbrev program := (helper.within merged writer starts).program

/-- The debug prototype remains in the link. -/
theorem request : Debug.Print.declaration ∈ merged.definitions := by
  apply mem_of_functionAt
  kernel_rfl

/-- The exact getter prototype is preserved for every assignment of slots. -/
theorem getters : ∀ slots, StdStream.Linked program slots (StdStream.enabled helper.program) := by
  have same : StdStream.enabled helper.program = StdStream.enabled program := by
    funext ch
    cases ch <;> kernel_rfl
  rw [same]
  have matched : StdStream.Matches program (fun _ => .one) := by
    unfold StdStream.Matches
    kernel_rfl
  exact StdStream.linked_of_check fun _ => matched

/-- A concrete link exists for the two recorded files and one common code map. -/
theorem linked : Nonempty (Debug.Print.Link caller helper) := by
  have names := Closing.Input.sameNames_of_check (Bool.and_eq_true_iff.mp compatible).2
  obtain ⟨codes, pointed⟩ := exists_codePointers program
    [caller.resolved.context caller.runtime, helper.resolved.context helper.runtime]
    (List.pairwise_cons.mpr ⟨fun _ member => by
      obtain rfl := List.mem_singleton.mp member
      exact names, List.pairwise_singleton _ _⟩)
  exact ⟨merged, reader, writer, starts, request, getters, codes,
    pointed _ List.mem_cons_self, pointed _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- A different checked program cannot stand in for the named stderr export. -/
theorem wrongWriter : ¬ Debug.Print.Stderr dbgTraceVal.certified.checkedFile := by
  intro wrong
  have bad : decide (caller.declaration.name =
    Name.num `_private.Init.System.IO 0 ++ `IO.eprintlnAux) = false := by kernel_rfl
  exact Bool.false_ne_true (bad.symm.trans (decide_eq_true wrong.name))

/-- The caller alone lacks the method file's required stderr prototype. -/
theorem missingGetter (slots) :
    ¬ StdStream.Linked caller.program slots (StdStream.enabled helper.program) := by
  intro bad
  have hit := bad .stderr (by kernel_rfl)
  have missing : caller.program.input.definitions.any (fun e => decide
      (e.1 = LP64ClightContext.sourceIdentifier Source.Model.StreamChannel.stderr.symbol)) = false :=
    by kernel_rfl
  exact Bool.false_ne_true (missing.symm.trans
    (List.any_eq_true.mpr ⟨_, hit, decide_eq_true rfl⟩))

/-- Keeping only the writer would lose the debug declaration. -/
theorem missingDebug : Debug.Print.declaration ∉ helper.program.input.definitions := by
  intro hit
  have missing : helper.program.input.definitions.any
      (fun e => decide (e.1 = Debug.Print.declaration.1)) = false := by kernel_rfl
  exact Bool.false_ne_true (missing.symm.trans
    (List.any_eq_true.mpr ⟨_, hit, decide_eq_true rfl⟩))

#assert_axioms stderr compatible sameHeap agreed reader writer starts request getters linked
  wrongWriter missingGetter missingDebug dbgTraceVal.certified.refines

#assert_axioms Debug.Host.layers Debug.Host.tables Debug.Host.arrays Debug.Host.applications
  Debug.applyUnit Debug.Print.write_keeps Debug.Print.outside Debug.Print.keepsInPlace
  Debug.Print.Stderr.run Debug.Print.drop Debug.Print.Stderr.writes Debug.Print.run
  Debug.Print.refines Debug.Print.separate Debug.Print.warm Debug.Print.Link.same
  Debug.Print.Link.writes Debug.Print.certify

end
end CertiLeanTest.Certify.DebugTrace
