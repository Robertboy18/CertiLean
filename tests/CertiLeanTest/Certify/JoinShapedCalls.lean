/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Join.ShapedCalls

/-!
# The tactic terms of the shaped join route with call `let`s

At every input, shape context, entry readiness, list of links, call table and body facts, the
terms that `callsBody` (`callsBodyE` at the `let` check `JoinData.checkE` of the profile
`JoinData.profileE`) and `callsClaim` build are well typed: the type of `callsBody` is that of the
body facts of the closing theorem, and the proof of `callsClaim` proves the closing theorem's
statement `ShapedCallRefines`, which the kernel checks.
-/

namespace CertiLeanTest.Certify.JoinShapedCalls

open Lean Meta Elab Tactic
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.Tactic.Certify
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- The local hypothesis named `name` of the main goal. -/
private def local? (name : Name) : TacticM Expr :=
  withMainContext do return mkFVar (← getLocalDeclFromUserName name).fvarId

example (input : Closing.Input) (inline : input.inlineClosure = true) (shapes : ShapeContext)
    (ready : input.CalleeEntryReady) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (module : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (body :
      input.JoinShapedCallsBody shapes
        (joinStepCheck
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          module [input.declaration] input.directContext input.function)) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  run_tac do
    let inputE ← local? `input
    let inlineE ← local? `inline
    let shapesE ← local? `shapes
    let moduleE ← local? `module
    let bodyE ← local? `body
    withMainContext do
      -- Its proof is the kernel's evaluation of the check, which holds at certified inputs only.
      let (bodyType, _) ← JoinShaped.callsBody inputE inlineE shapesE (mkConst ``True.intro)
        (mkConst ``True.intro) moduleE
      unless ← isDefEq bodyType (← inferType bodyE) do
        throwError "callsBody: {bodyType} is not the type of the body facts"
      let (type, value) ← JoinShaped.callsClaim inputE inlineE shapesE (← local? `ready)
        (← local? `links) (← local? `linked) moduleE bodyE
      Meta.check value
      let goal ← getMainGoal
      unless ← isDefEq type (← goal.getType) do
        throwError "callsClaim: {type} is not the goal"
      goal.assign value
      replaceMainGoal []

end CertiLeanTest.Certify.JoinShapedCalls
