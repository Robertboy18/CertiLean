/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Backend
import CertiLean.Tactic.Decide
import CertiLean.Tactic.Axioms
import CompCert.common.Behaviors
import CompCert.lean.exec.X86Certificate
import CompCert.lean.support.EventsDeterminacyWitness

/-! # Transport a checked entry result through Meta's x86-64 compiler

The front-end obligation relates the exact CertiLean entry to Meta's C semantics.
The backend obligation is an equation checked by Meta's certificate consumer.
The compiler theorem excludes additional behaviors because the C entry always
terminates normally. Existence rules out a vacuous result about a stuck target.
-/

open CompCert CompCert.Behaviors
open CertiLean.EndToEnd

namespace CertiLean.MetaAsm

/-- The entry returns the low 32 bits of integer results. -/
def exitWord : CertiLean.Runtime.Scalar → Option UInt32
  | .uint8 x => some x.toUInt32
  | .uint16 x => some x.toUInt32
  | .uint32 x => some x
  | .uint64 x | .usize x => some x.toUInt32
  | .floatBits _ | .float32Bits _ => none

def exited (r : UInt32) : program_behavior :=
  Terminates Events.E0 (BitVec.ofNat 32 r.toNat)

/-- C behavior for the selected call, before compiler correctness is applied. -/
def Agrees (input : Closing.Input) (args : List CertiLean.Runtime.Scalar)
    (runtime : ExtSpec) (source : Load.LoadedProgram) : Prop :=
  ∀ result r, exitWord result = some r →
    Returns input.program input.function args result →
    ∀ b, program_behaves (Csem.semantics runtime source.prog) b → b = exited r

/-- Evidence required for one specific checked entry. The correspondence must work
for every representable integer result, independently of the proposition being decided. -/
class Entry (input : Closing.Input) (args : List CertiLean.Runtime.Scalar) where
  source : Load.LoadedProgram
  certificate : X86Certificate.ExactCertificate
  target : Asm.program
  compiled : X86Certificate.compileChecked source certificate = .OK target
  runtime : ExtSpec
  properties : runtime.Properties
  single : runtime.SingleEvents
  receptive : runtime.ReceptiveDeterminate
  agrees : Agrees input args runtime source

variable {input : Closing.Input} {args : List CertiLean.Runtime.Scalar}

open CompCert.EventsDeterminacyWitness in
/-- For entries without external calls the compiler's runtime obligations are discharged
once. Agreement must still rule out a stuck call under this model. -/
abbrev Entry.closed (source : Load.LoadedProgram) (certificate : X86Certificate.ExactCertificate)
    (target : Asm.program) (compiled : X86Certificate.compileChecked source certificate = .OK target)
    (agrees : Agrees input args noExternals source) : Entry input args where
  source := source
  certificate := certificate
  target := target
  compiled := compiled
  runtime := noExternals
  properties := noExternals_properties
  single := noExternals_singleEvents
  receptive := noExternals_receptiveDeterminate
  agrees := agrees

/-- All behaviors of the actual target, including existence. -/
def Entry.returns (e : Entry input args) (r : UInt32) : Prop :=
  ∀ b, program_behaves (Asm.semantics e.runtime e.target) b ↔ b = exited r

/-- Each artifact carries the precise external-call model used to check it. -/
def machine : Target (ExtSpec × Asm.program) Unit program_behavior where
  behaves image _ := program_behaves (Asm.semantics image.1 image.2)
  returns := exited
  worlds := ⟨()⟩
  faithful := by
    intro a b h
    unfold exited at h
    injection h with _ eq
    have same : UInt32.ofNat a.toNat = UInt32.ofNat b.toNat := UInt32.toBitVec_inj.mp eq
    simpa only [UInt32.ofNat_toNat] using same

/-- The scalar result and its C entry word for a particular call. -/
def sourceWord (call : Closing.Input × List CertiLean.Runtime.Scalar) (r : UInt32) : Prop :=
  ∃ result, exitWord result = some r ∧ Returns call.1.program call.1.function call.2 result

/-- Supply both the C correspondence and the checked compilation for this call. -/
def compiled (call : Closing.Input × List CertiLean.Runtime.Scalar)
    (image : ExtSpec × Asm.program) : Prop :=
  ∃ e : Entry call.1 call.2, (e.runtime, e.target) = image

/-- The source agreement excludes wrong behavior, so backward simulation fixes
every assembly exit. Existence of a target behavior supplies the reverse implication. -/
theorem correct : machine.Correct sourceWord compiled := by
  rintro call image r ⟨e, rfl⟩ ⟨result, word, run⟩
  have sim := X86Certificate.compileCheckedCorrect e.runtime e.properties e.single e.receptive
    e.source e.certificate e.target e.compiled
  have safe : ∀ b, program_behaves (Csem.semantics e.runtime e.source.prog) b → not_wrong b := by
    intro b h
    rw [e.agrees result r word run b h]
    exact True.intro
  have uniqueExit := fun b h => e.agrees result r word run b
    (backward_simulation_same_safe_behavior _ _ sim safe b h)
  exact Target.exact_of_live (fun _ => program_behaves_exists (Asm.semantics e.runtime e.target))
    (fun _ => uniqueExit)

/-- Apply the backend theorem to the selected call and its exact artifact. -/
theorem Entry.computes (e : Entry input args) {result : CertiLean.Runtime.Scalar} {r : UInt32}
    (word : exitWord result = some r)
    (run : Returns input.program input.function args result) : e.returns r :=
  correct (p := (input, args)) (a := (e.runtime, e.target)) (w := r)
    ⟨e, rfl⟩ ⟨result, word, run⟩ ()

/-- The source decision and the assembly exit status in a single checked statement. -/
theorem completeDecision {p : Prop} [Decidable p] (e : Entry input [])
    (proof : p) (run : Returns input.program input.function [] (.uint8 (decide p).toUInt8)) :
    p ∧ e.returns 1 := by
  rw [decide_eq_true proof] at run
  exact ⟨proof, e.computes (result := .uint8 1) rfl run⟩

end CertiLean.MetaAsm

namespace CertiLean.Tactic.Decide

open Lean Elab Meta Tactic

/-- Invoke the ordinary certifier once. Require a Meta entry for that very input
and audit the conjunction before returning its projection. There is no fallback. -/
private def proveComplete (cfg : Config) (p inst : Expr) : TermElabM Expr := do
  let saved ← saveState
  try
    let (root, proof) ← proveWithRoot cfg p inst
    let ns := root ++ `certified
    let env ← getEnv
    unless env.contains (ns ++ `input) && env.contains (ns ++ `returnsValue) do
      throwError "certified_decide: Clight verified. Assembly needs a scalar return proof."
    let input := mkConst (ns ++ `input)
    let args := mkApp (mkConst ``List.nil [0]) (mkConst ``CertiLean.Runtime.Scalar)
    let entryType := mkApp2 (mkConst ``MetaAsm.Entry) input args
    let some entry ← synthInstance? entryType
      | do
        let hint := if cfg.verbose then m!"\nRequired instance: {entryType}" else m!""
        throwError "certified_decide: Clight verified. The x86-64 certificate is missing.\n\
          Supply a MetaAsm.Entry with the C correspondence proof and checked compilation.{hint}"
    let run := mkApp (mkConst (ns ++ `returnsValue)) (mkConst ``Unit.unit)
    let both := mkApp6 (mkConst ``MetaAsm.completeDecision) input p inst entry proof run
    let name := root ++ `assembly
    discard <| Certify.addTheorem name (← inferType both) both
      "The closed proposition and the behavior of the compiled x86-64 entry."
    if let .error err ← (Certify.auditedAxioms [name]).run then
      throwError "{err.phase}: {err.reason}"
    return ← mkAppM ``And.left #[mkConst name]
  catch err =>
    saved.restore
    throw err

/-- `certified_decide +complete`: require both the Clight proof of the root route and an
assembly certificate supplied by a `CertiLean.MetaAsm.Entry` instance for the generated root. The proof
goes through the check of the finished term that every mode has (`closeGoal`).
Without `+complete`, the elaborator of `CertiLean.Tactic.Decide` runs. With it, an error of this
elaborator is reported as is (`no_fallback`). -/
@[tactic certifiedDecide, no_fallback] def evalCompleteDecide : Tactic := fun stx => do
  let cfg ← elabConfig stx[1]
  unless cfg.complete do throwUnsupportedSyntax
  if cfg.fast then
    throwError "certified_decide: `+fast` makes no claim about C code, so `+complete` has no \
      certificate to extend"
  if cfg.native then
    throwError "certified_decide: `+native` goes with neither `+fast` nor `+complete`"
  closeGoal fun p inst => return (← proveComplete cfg p inst, [])

end CertiLean.Tactic.Decide

#assert_axioms prefix CertiLean.MetaAsm
