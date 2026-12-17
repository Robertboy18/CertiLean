/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.EmptyByte
import CertiLean.Simulation.Concrete.Let.LiteralRooted
import CertiLean.Tactic.Body.Profile
import CertiLean.Runtime.Contract.RouteLine
import CertiLean.Program.InitMem.Clight1

/-!
# The literal steps at a real program and header

`LocatedRecursiveWith.natLiteralLet`, `allocatingLiteralLet` and `allocatingLiteralLetRooted` are
general: one theorem for every program, natural or string literal and continuation. This module gives
one instance of them with every premise discharged at a real certified program, so their premises
can hold together. The program is the one of `EndToEnd.EmptyByte`, lowered with the shipped LP64
header `Config.lp64Facts.header`. At that program:

* the Clight1 literal certificate of the header (`Clight1.LiteralRuntimeHeader.certificate_of_build`),
  whose `external` part the string and large-natural steps take;
* the program environment `EmptyByte.programEnvironment` of its generated function, at every runtime;
* the literal refinement of the top-half primitives (`prims_withPartialApply_literalRefinement`);
* the string table of the function lies in the final one (`finalMember`: it is empty);
* the root frame at the initial memory of the program (`Global.ProgramRooted.atInitial`), which
  exists (`initialMemory_exists`);
* the continuation `unreachable`, at the unreachable header of the program.

`rootedLiteralLet` is `allocatingLiteralLetRooted` there, for every natural or string literal with an
object destination, with no remaining premise and no entry premise. `natLiteralLetInstance` is
`natLiteralLet` there, at every root frame, at the entry premise `FrameReady`. The `let` is not one
of the function's body (that body is `unreachable`): the steps take any `let`, and their conclusion
covers the located entries of the function at which it occurs.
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

/--
`allocatingLiteralLetRooted` at the program of `EmptyByte`, the shipped header, the top-half
primitives, the literal stack over every base runtime and the root frame at the initial memory: a
`let` of every natural or string literal to an object variable, followed by `unreachable`, has a
recursive simulation with no premise and no entry premise.
-/
theorem rootedLiteralLet
    (base : Runtime.Interface) (globals : GlobalInfo)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked (LiteralRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked (LiteralRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model (Source.Model.prims.withPartialApply globals))}
    {memory : Memory.State}
    (initialized : Global.initialMemory checked.input = some memory)
    (returnType type : Expr) {literal : LitValue}
    (allocating : (∃ value, literal = .nat value) ∨ ∃ value, literal = .str value) :
    LocatedRecursiveWith (some ⟨memory.validBlock, memory, returnType⟩) none checked
      (LiteralRuntimeLayer.extend base) (Source.Model.prims.withPartialApply globals) projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨memory.validBlock, memory, returnType⟩)
        (ResultRelationAt (FrameReady checked (LiteralRuntimeLayer.extend base) targetLocals)
          checked (LiteralRuntimeLayer.extend base) (Source.Model.prims.withPartialApply globals)
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.let (literalDeclaration literal) (.unreach type)) [] := by
  obtain ⟨literalHeader⟩ :=
    Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _ Config.lp64Facts.header_eq
  obtain ⟨unreachable⟩ := unreachableHeader
  have rooted := Global.ProgramRooted.atInitial initialized rootAllocation
  exact LocatedRecursiveWith.allocatingLiteralLetRooted (LiteralRuntimeLayer.includes_extend base).1
    (LiteralRuntimeLayer.includes_extend base).2 rooted
    (programEnvironment _ functionContinuation) literalHeader
    (prims_withPartialApply_literalRefinement globals) finalMember rfl allocating rfl trivial
    (LocatedRecursiveWith.drop_frameReady rooted
      (LocatedRecursiveWith.unreachable_at (programEnvironment _ functionContinuation) unreachable
        type))

/--
`natLiteralLet` at the program of `EmptyByte`, the shipped header, the top-half primitives and the
`lean_cstr_to_nat` layer over every base runtime: a `let` of every natural literal to an object
variable, followed by `unreachable`, has a recursive simulation at every root frame, at the entry
premise `FrameReady`.
-/
theorem natLiteralLetInstance
    (base : Runtime.Interface) (globals : GlobalInfo)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked (CstrToNatRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked (CstrToNatRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model (Source.Model.prims.withPartialApply globals))}
    {frame : Option RootFrame}
    (type : Expr) (literal : Nat) :
    LocatedRecursiveWith frame none checked
      (CstrToNatRuntimeLayer.extend base) (Source.Model.prims.withPartialApply globals) projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation frame
        (ResultRelationAt (FrameReady checked (CstrToNatRuntimeLayer.extend base) targetLocals)
          checked (CstrToNatRuntimeLayer.extend base) (Source.Model.prims.withPartialApply globals)
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.let (literalDeclaration (.nat literal)) (.unreach type)) [] none
      [FrameReady checked (CstrToNatRuntimeLayer.extend base) targetLocals] := by
  obtain ⟨literalHeader⟩ :=
    Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _ Config.lp64Facts.header_eq
  obtain ⟨unreachable⟩ := unreachableHeader
  exact LocatedRecursiveWith.natLiteralLet (programEnvironment _ functionContinuation) literalHeader
    (prims_withPartialApply_literalRefinement globals) finalMember rfl rfl trivial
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
