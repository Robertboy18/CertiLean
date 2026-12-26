/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.EmptyByte
import CertiLean.EndToEnd.Concrete.Let.LiteralRooted
import CertiLean.EndToEnd.Body.Profile
import CertiLean.Simulation.Contract.RouteLine
import CertiLean.Program.InitMem.Clight1

/-!
# Located literal lets at EmptyByte's program and header

The statements quantify over all their original literals and all runtimes with the calls of these
literals. For strings and natural literals outside the word interval they exercise the generic dispatchers on the shipped
Clight1 header, the program environment, the source literal refinement, the final string table
and the `unreachable` child. The rooted instance uses the program's initial memory.

On the word interval the generic step needs the word wrapper and allocator. Instead, the exact
located implications follow because a literal let requires an automatic destination variable,
and this function has none. Neither statement exhibits a located literal even outside that
interval: the actual function body is `unreachable`.
-/

namespace CertiLeanTest.LiteralInstance

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.EndToEnd.EmptyByte

noncomputable section

/-- A `let` of the literal `literal` to an object-typed variable. -/
def literalDeclaration (literal : LitValue) : LetDecl .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := ImpureType.object
  value := .lit literal

/-- The generated function of `emptyByte` adds no string to the string table. -/
theorem stringTable_entries : lowered.stringTable.entries = [] := by
  decide +kernel

/-- The string table of the function lies in the final string table of the certificate. -/
theorem finalMember :
    ∀ entry, entry ∈ lowered.stringTable.entries →
      entry ∈ programCertificate.clight.lowered.stringTable.entries := by
  intro entry member
  rw [stringTable_entries] at member
  cases member

/-- The program has an initial memory. -/
theorem initialMemory_exists : ∃ memory, Global.initialMemory checked.input = some memory := by
  rw [checked_input]
  exact programCertificate.lp64Clight1_initialMemory_exists _ Config.lp64Facts.header_eq

/-- A located non-tail literal let would contribute an automatic variable to `emptyByte`. -/
private theorem noLiteralEntry
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation : ClightSemantics.Continuation (clightModel checked runtime)}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceState : CertiLean.Runtime.State}
    {literal : LitValue} {next : Code .impure} {tail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located : LocatedEntryRelation checked runtime projectionIds directContext lowered.function
      lowered.stringTable functionContinuation loweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState (.let (literalDeclaration literal) next) tail root) :
    False := by
  have notTail := isTailCall_let_literal (context := directContext)
    (declaration := literalDeclaration literal) (next := next) (literal := literal) rfl
  obtain ⟨destination⟩ := located.entry.leadingLetLocal notTail
  have member := located.variableMemberInFunction destination.variableMember
  rw [lowered_variables] at member
  cases member

/--
At the initial-memory frame, every located natural or string literal let followed by `unreachable`
has the stated simulation at every runtime with the calls of these literals (`calls`, `strings`), with
no extra entry premise.
-/
theorem rootedLiteralLet
    (runtime : Runtime.Interface) (globals : GlobalInfo)
    (calls : ∀ (value : Nat) memory pointer, LiteralStringArgumentMemory memory pointer (toString value) →
      CstrToNatCall runtime memory pointer value fun _ => True)
    (strings : Includes StringRuntimeLayer.Call runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model (Source.Model.prims.withPartialApply globals))}
    {memory : Memory.State}
    (initialized : Global.initialMemory checked.input = some memory)
    (returnType type : Expr) {literal : LitValue}
    (allocating : (∃ value, literal = .nat value) ∨ ∃ value, literal = .str value) :
    LocatedRecursiveWith (some ⟨memory.validBlock, memory, returnType⟩) none checked
      runtime (Source.Model.prims.withPartialApply globals) projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨memory.validBlock, memory, returnType⟩)
        (ResultRelationAt (FrameReady checked runtime targetLocals)
          checked runtime (Source.Model.prims.withPartialApply globals)
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.let (literalDeclaration literal) (.unreach type)) [] := by
  classical
  by_cases word : ∃ value : Nat, literal = .nat value ∧ (¬ value < UInt32.size) ∧ value < UInt64.size
  · apply LocatedRecursiveWith.introWith
    intro _ _ _ _ _ _ located
    exact (noLiteralEntry located).elim
  obtain ⟨literalHeader⟩ :=
    Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _ Config.lp64Facts.header_eq
  obtain ⟨unreachable⟩ := unreachableHeader
  have rooted := Global.ProgramRooted.atInitial initialized rootAllocation
  exact LocatedRecursiveWith.allocatingLiteralLetRootedOfWordBoundary (literal := literal) rooted
    (programEnvironment _ functionContinuation) literalHeader
    (prims_withPartialApply_literalRefinement globals) finalMember
    (fun value shape lower upper => (word ⟨value, shape, lower, upper⟩).elim)
    (fun value shape lower upper => (word ⟨value, shape, lower, upper⟩).elim)
    (fun value _ _ => calls value) (fun _ _ => strings) rfl allocating rfl trivial
    (LocatedRecursiveWith.drop_frameReady rooted
      (LocatedRecursiveWith.unreachable_at (programEnvironment _ functionContinuation) unreachable
        type))

/--
At every frame, every located natural literal let followed by `unreachable` has the stated
simulation at every runtime with a call on the digits of each number (`calls`), at the extra entry
premise `FrameReady`.
-/
theorem natLiteralLetInstance
    (runtime : Runtime.Interface) (globals : GlobalInfo)
    (calls : ∀ (value : Nat) memory pointer, LiteralStringArgumentMemory memory pointer (toString value) →
      CstrToNatCall runtime memory pointer value fun _ => True)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model (Source.Model.prims.withPartialApply globals))}
    {frame : Option RootFrame}
    (type : Expr) (literal : Nat) :
    LocatedRecursiveWith frame none checked
      runtime (Source.Model.prims.withPartialApply globals) projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation frame
        (ResultRelationAt (FrameReady checked runtime targetLocals)
          checked runtime (Source.Model.prims.withPartialApply globals)
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.let (literalDeclaration (.nat literal)) (.unreach type)) [] none
      [FrameReady checked runtime targetLocals] := by
  by_cases word : (¬ literal < UInt32.size) ∧ literal < UInt64.size
  · apply LocatedRecursiveWith.introWith
    intro _ _ _ _ _ _ located
    exact (noLiteralEntry located).elim
  obtain ⟨literalHeader⟩ :=
    Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _ Config.lp64Facts.header_eq
  obtain ⟨unreachable⟩ := unreachableHeader
  exact LocatedRecursiveWith.natLiteralLetOfWordBoundary (literal := literal)
    (programEnvironment _ functionContinuation) literalHeader
    (prims_withPartialApply_literalRefinement globals) finalMember
    (fun lower upper => (word ⟨lower, upper⟩).elim)
    (fun lower upper => (word ⟨lower, upper⟩).elim) (fun _ => calls literal) rfl rfl trivial
    (LocatedRecursiveWith.unreachable_at (programEnvironment _ functionContinuation) unreachable
      type)

/--
info: 'CertiLeanTest.LiteralInstance.rootedLiteralLet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rootedLiteralLet

/--
info: 'CertiLeanTest.LiteralInstance.natLiteralLetInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms natLiteralLetInstance

end

end CertiLeanTest.LiteralInstance
