/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.LeafCheck
import CertiLean.Tactic.Axioms

/-!
# Tests for the check of a covered body with extern `let`s in front

Scope: `checkLeafBody`, `checkLeafBodyAt` and `checkLeafBody_sound` at one extern check,
`natAddExtern`, which accepts the `let`s of `Nat.add` on two locals, and two bodies.

* `sum_accepted`: `checkLeafBody` accepts `let z := Nat.add x y; return z` (`sumBody`) on no owned
  local at every direct context: the extern `let` is in front, and `return z` of the owned `z`
  passes `checkCoveredBody`.
* `late_rejected`: it rejects `let w := x.0; let z := Nat.add x y; return z` (`lateBody`): the
  projection is a covered node, and the check of the covered body takes no extern `let` after it.
* `late_accepted`: `checkLeafBodyAt true`, which also takes projection `let`s in front, accepts
  `lateBody` on no owned local at every direct context, with two `let`s in front.
* `sum_leafReady`: `checkLeafBody_sound` at `sumBody`: for every extern check proof of
  `natAddExtern` and every covered check with the conclusion of `checkCoveredBody_sound`, the body
  is `CoveredLeafReady` from `finalHeadroom + 1`.
* `none_leafReady`: `checkLeafBody_sound` at the extern check that accepts nothing
  (`LeafExternsChecked.none`), a satisfiable instance of the premise `externs`.
* `checked_none`: the premise `checked` of `CoveredLeafModule.of_checked false` at a signature, from
  the one of `CoveredModule.of_checked`, at that extern check and no extern `let`.
* `exists_empty`: `CoveredLeafModule.exists_of_callees false` at the empty module and that extern
  check, an instance of its premises `externs` and `callees`.
-/

namespace CertiLeanTest.Heap.CoveredLeafCheck

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The local of a name. -/
def fv (name : Name) : FVarId := { name := name }

/-- The extern check that accepts every `let` of `Nat.add` on locals, with those locals. -/
def natAddExtern (declaration : LetDecl .impure) (_ : Code .impure) : Option (List FVarId) :=
  match declaration.value with
  | .fap name arguments =>
      if name == ``Nat.add then
        arguments.toList.mapM fun | .fvar id => some id | _ => none
      else none
  | _ => none

/-- `let z := Nat.add x y`. -/
def sumLet : LetDecl .impure :=
  { fvarId := fv `z, binderName := `z, type := ImpureType.tobject,
    value := .fap ``Nat.add #[.fvar (fv `x), .fvar (fv `y)] }

/-- `let z := Nat.add x y; return z`. -/
def sumBody : Code .impure := .let sumLet (.return (fv `z))

/-- `let w := x.0`. -/
def projLet : LetDecl .impure :=
  { fvarId := fv `w, binderName := `w, type := ImpureType.object, value := .oproj 0 (fv `x) }

/-- `let w := x.0; let z := Nat.add x y; return z`. -/
def lateBody : Code .impure := .let projLet sumBody

/-- `checkLeafBody` accepts `sumBody` on no owned local. -/
theorem sum_accepted (context : Direct.Context) :
    checkLeafBody context (fun _ _ => none) natAddExtern 1 1 1 [] sumBody = true := rfl

/-- `checkLeafBody` rejects `lateBody` at every number of extern `let`s: an extern `let` after a
covered node is not taken. -/
theorem late_rejected (context : Direct.Context) (steps : Nat) :
    checkLeafBody context (fun _ _ => none) natAddExtern 3 1 steps [] lateBody = false := by
  cases steps <;> rfl

/-- `checkLeafBodyAt true` accepts `lateBody` on no owned local at every direct context: the
projection `let w := x.0` at an object type, then the extern `let`, then `return z`. -/
theorem late_accepted (context : Direct.Context) :
    checkLeafBodyAt true context (fun _ _ => none) natAddExtern 3 1 2 [] lateBody = true := rfl

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- `checkLeafBody_sound` at `sumBody`. -/
theorem sum_leafReady {finalHeadroom : Nat}
    (externs :
      LeafExternsChecked program runtime projectionIds primitives directContext caller P
        functions extra natAddExtern)
    (covered :
      ∀ {owned : List FVarId} {code : Code .impure},
        ReturnTypeReadiness.CodeReady directContext returnType code →
        checkCoveredBody directContext (fun _ _ => none) 1 1 owned code = true →
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom (finalHeadroom + 1) owned code)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType sumBody) :
    CoveredLeafReady certified program runtime projectionIds primitives directContext returnType
      caller signatures frame finalHeadroom P functions extra (finalHeadroom + 1) [] sumBody :=
  checkLeafBody_sound (steps := 1) externs covered (Nat.le_add_left 1 finalHeadroom) ready
    (sum_accepted directContext)

/-- `checkLeafBody_sound` at the extern check that accepts nothing: a body that passes is a
covered run. -/
theorem none_leafReady {finalHeadroom fuel budget steps : Nat} {owned : List FVarId}
    {code : Code .impure}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (covered :
      ∀ {owned : List FVarId} {code : Code .impure},
        ReturnTypeReadiness.CodeReady directContext returnType code →
        checkCoveredBody directContext call fuel budget owned code = true →
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom (finalHeadroom + budget) owned code)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType code)
    (checked : checkLeafBody directContext call (fun _ _ => none) fuel budget steps owned code =
      true) :
    CoveredLeafReady certified program runtime projectionIds primitives directContext returnType
      caller signatures frame finalHeadroom P functions extra (finalHeadroom + budget) owned code :=
  checkLeafBody_sound LeafExternsChecked.none covered (Nat.le_add_left budget finalHeadroom)
    ready checked

/-- The premise `checked` of `CoveredLeafModule.of_checked false` at a signature follows from the
one of `CoveredModule.of_checked`, at the extern check that accepts nothing and no extern `let`. -/
theorem checked_none {signature : CountedSignature certified program runtime}
    (checked :
      ∃ (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
        (fuel budget : Nat), budget ≤ signature.cost ∧
        CoveredCallsChecked signature.callee.directContext signature.callee.lowered.function
          signatures call ∧
        checkCoveredBody signature.callee.directContext call fuel budget
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code = true) :
    ∃ (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
      (extern : LetDecl .impure → Code .impure → Option (List FVarId))
      (fuel budget steps : Nat), budget ≤ signature.cost ∧
      CoveredCallsChecked signature.callee.directContext signature.callee.lowered.function
        signatures call ∧
      LeafExternsChecked program runtime projectionIds primitives
        signature.callee.directContext signature.callee.lowered.function P functions extra
        extern ∧
      checkLeafBody signature.callee.directContext call extern fuel budget steps
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow))
          (signature.callee.declaration.params.toList.map (·.fvarId)))
        signature.callee.code = true :=
  let ⟨call, fuel, budget, within, calls, body⟩ := checked
  ⟨call, fun _ _ => none, fuel, budget, 0, within, calls, LeafExternsChecked.none, body⟩

/-- `CoveredLeafModule.exists_of_callees false` at the empty module, the extern check that accepts
nothing and a call table over the empty function map, at the facts of a profile whose covered
check passes. -/
theorem exists_empty
    (callProfile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))))
    (covered : callProfile.covered decHeader = true) (module : BodyModule program fun _ => none)
    (costs : Name → Nat) (input_eq : program.input = certified.program) :
    ∃ signatures : Name → Option (CountedSignature certified program runtime),
      CoveredLeafModule projectionIds primitives [] functions extra signatures := by
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
    constructors⟩ := BodyProfile.facts_of_covered covered
  obtain ⟨signatures, leaf, -⟩ :=
    CoveredLeafModule.exists_of_callees false (P := []) (resolved := resolved)
      (runtimeBoundary := runtimeBoundary)
      callProfile module costs (fun _ _ _ => none) (fun _ => LeafExternsChecked.none) input_eq
      (fun _ member => by cases member) List.nodup_nil (fun _ _ lookup => by cases lookup)
      (fun _ _ _ _ _ _ _ member => by cases member) (fun _ member => by cases member) includes
      decrementRefinement incrementHeader decrementHeader lets literals constructors
  exact ⟨signatures, leaf⟩

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sum_accepted late_rejected sum_leafReady none_leafReady checked_none exists_empty

end CertiLeanTest.Heap.CoveredLeafCheck
