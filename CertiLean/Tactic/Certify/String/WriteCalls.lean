/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Exact.StringWrites
public import CertiLean.Tactic.Certify.String.PushCall
public import CertiLean.Tactic.Certify.String.SetCall
public import CertiLean.Tactic.Certify.Table.Closing

/-! # Refinement of calls that update a string -/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace CertiLean.Source.Model.StringWriteOp

def entry : StringWriteOp → Contract.Entry
  | .append | .internalAppend => Contract.stringAppendEntry
  | .push => Contract.stringPushEntry
  | .rawSet | .posSet | .set => Contract.stringUtf8SetEntry

instance entry_exact {op : StringWriteOp} : (entry op).Exact := by
  cases op with
  | append | internalAppend => exact (inferInstance : Contract.stringAppendEntry.Exact)
  | push => exact (inferInstance : Contract.stringPushEntry.Exact)
  | rawSet | posSet | set => exact (inferInstance : Contract.stringUtf8SetEntry.Exact)

def entries : List Contract.Entry :=
  [Contract.stringAppendEntry, Contract.stringPushEntry, Contract.stringUtf8SetEntry]

theorem entry_mem (op : StringWriteOp) : entry op ∈ entries := by
  cases op <;> simp [entries, entry]

def callee (op : StringWriteOp) : Clight.Fundef :=
  (entry op).fundef

def Externals (program : CheckedProgram) : Prop :=
  ∀ op : StringWriteOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- Each Lean name refines at the C signature after dropping erased arguments. -/
theorem refines (laws : StringWriteLaws fresh good) {op : StringWriteOp}
    {args : List CertiLean.Runtime.Value} {s later : CertiLean.Runtime.State}
    {r : CertiLean.Runtime.Value} (step : op.Step args s later r) :
    RuleRefines (WithCounts 0 good) ids ((entry op).rule ghost)
      (presentBy op.dropped args) s later r := by
  obtain ⟨a, o, text, old, rest, rfl, found, payload, tag, other, run⟩ := step
  cases op with
  | append | internalAppend =>
    obtain ⟨b, suffix, rfl, rest⟩ := run
    exact laws.append ⟨a, o, text, old, _, rfl, found, payload, tag, other, b, suffix, rfl, rest⟩
  | push =>
    obtain ⟨c, rfl, write⟩ := run
    exact laws.push ⟨a, o, text, old, _, rfl, found, payload, tag, other, c, rfl, write⟩
  | posSet | rawSet | set =>
    obtain ⟨i, c, proofArgs, rfl, length, update⟩ := run
    first
    | have empty : proofArgs = [] := List.eq_nil_of_length_eq_zero (by simpa using length)
      subst proofArgs
      exact laws.set found payload update
    | obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp (by simpa using length)
      exact laws.set found payload update

/-- Every operation that `definitions` declare refines at any counted tie providing the string write
laws. -/
theorem callsRefineAt {program : CheckedProgram}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (laws : ∀ (op : StringWriteOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some identifier →
        (identifier, .function fundef) ∈ definitions → StringWriteLaws fresh good)
    (defines : ∀ (op : StringWriteOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some identifier →
        (identifier, .function fundef) ∈ definitions → fundef = callee op)
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (closed : ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable table).call Source.Model.enter Source.Model.leave name
        arguments state finalState result) :
    TableCallsRefineAt table (WithCounts 0 good) program runtime ids P primitives
      directContext caller R (definitions := definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun op _ _ _ _ step => Step.reads (op := op) step)
    (fun _ _ _ _ _ => id) defines closed ?_
  intro op identifier fundef named member _ _ _ _ _ step typed
  exact ((refines (op := op) (laws op _ _ named member) step).externalCallRunAt available
    (entry_mem op) typed).fundefCallRunAt _ _

end CertiLean.Source.Model.StringWriteOp
