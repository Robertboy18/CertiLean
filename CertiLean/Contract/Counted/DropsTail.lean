/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsMembers

/-!
# The counted claim of a self tail recursive body with checked drops

`SelfTailCallee.countedDropsCallRefinesAt` is the claim at arguments that are big numbers at the
locals that the body drops or passes to a call of the declaration (`countedBigArguments`), on the
states below the heap frontier with big numbers at those locals: the instance at the module of one
member of `SelfTailCallee.countedDropsMembersCallRefinesAt`. It holds for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}

/--
**The counted claim of a self tail recursive body with checked drops, at a call table.** A body
of the generated function of `f` certified at `counted = true`, with self tail calls and at any
`drops` (`bodyReady`), for the module `[f.callee.declaration]` over `primitives` with the partial
applications at its arity, that passes `ContractLine.checkCountedWith drops` (`line`), over
primitives that keep the big numbers (`primitivesKeep`) and do not call the declaration's name
(`primitiveCalls`): every terminating run of the body in the model of the closed calls, from
typed arguments that are big numbers at the locals that the body drops or passes to a call of the
declaration (`countedBigArguments`), is a `ClightCallRunAt` of the generated function under
`WithCounts 0 good` from the entries of the arguments at the parameters that are not void
(`nonvoidEntries`, the arguments of the C function, which has no parameter at a void one), from
every caller world and memory with `WithCounts 0 good` to a final world and memory with it, for
every tie `good` with the laws of the drops (`keeps`, `DropsKeeps`) that gives the tie of the
headed ghost of a ghost `ghost` (`ties`) and survives the assignments of a self tail call
(`jumps`, `KeepsJump`), when, under every call relation `R` of closed calls, the `let`s of the
body evaluate to big numbers at those locals (`bigLets`, `BigLet`) and the calls refine under
`WithCounts 0 good` from the calls of `countedBigArguments` (`refined`, `CallsRefineOn`), and the
map does not map the declaration (`unmapped`).

It is `SelfTailCallee.countedDropsMembersCallRefinesAt` at the one member `[f]`: the map maps the
name of no member (`unmapped`), and the calls of the other names refine by `refined`. It holds for
every program.
-/
theorem SelfTailCallee.countedDropsCallRefinesAt (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (jumps : KeepsJump good) {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions
        f.callee true [] [] true drops f.callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked f.callee.code = true)
    (primitivesKeep : primitives.KeepsBig)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (bigLets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          ∀ declaration ∈ ContractLine.countedLets f.callee.code,
            CertiLean.Runtime.BigLet
              { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
                call := R }
              (countedDecIds f.callee.code ++
                countedCallIds [f.callee.declaration] f.callee.code)
              declaration)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CallsRefineOn (countedBigArguments [f.callee.declaration]) (WithCounts 0 good) program
            runtime projectionIds [f.callee.declaration] functions R)
    (unmapped : functions f.callee.declaration.name = none) :
    ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
      (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
      ParametersTyped f.callee.declaration.params.toList arguments →
      countedBigArguments [f.callee.declaration] f.callee.declaration.name arguments state →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls [f.callee.declaration]))
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls [f.callee.declaration])) .empty
          entryState f.callee.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds f.callee.lowered.function
        (GeneratedValueType · f.callee.declaration.type)
        (nonvoidEntries f.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  have single : ∀ {g}, g ∈ [f] → g = f := fun member => List.mem_singleton.1 member
  countedDropsMembersCallRefinesAt [f]
    (fun _ member _ gMember _ => by rw [List.mem_singleton.1 member, single gMember])
    checkedProgramInput (fun _ member => by obtain rfl := single member; exact baseContext_eq)
    keeps ties jumps (functions := fun _ => functions) (drops := fun _ => drops)
    (fun _ member => by obtain rfl := single member; exact bodyReady)
    (checked := fun _ => checked) (excluded := fun _ => excluded)
    (fun _ member => by obtain rfl := single member; exact line) primitivesKeep
    (fun _ member => by obtain rfl := single member; exact primitiveCalls)
    (fun R closedR _ member => by obtain rfl := single member; exact bigLets R closedR)
    (fun R closedR _ _ name arguments state finalState result typed =>
      refined R closedR name arguments state finalState result ⟨typed.1, typed.2.1⟩)
    (fun _ _ _ hMember _ mapped => by
      obtain rfl := single hMember
      exact nomatch unmapped.symm.trans mapped)
    f List.mem_cons_self

end CertiLean.CompCert.V318.Concrete.Runtime
