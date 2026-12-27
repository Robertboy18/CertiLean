/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CoveredHeader
public import CertiLean.Contract.Owned.BigModule

/-!
# The call tests of runs of owned locals beside big numbers

The tests `moduleCall` and `contract` of `checkOwnedBig` at the call table of a module, and their
soundness:

* `ContractLet.ofCalls`: a `ContractLet` at some primitives is one at other primitives whose calls
  of its callee are calls of the first ones;
* `BodyModule.ownedCallWith`: a test of module calls, `let y := f xs` of a declaration `f` of the
  module on locals `xs` whose name and arguments a test `accepts` accepts, whose result `y` has the
  representation of the result type of the caller, and that `BodyModule.checkCall` accepts before
  `return y`;
* `BodyModule.ownedCallWith_sound`: such a `let` before `return y` is `OwnedBigReadyWith` at every
  run class and at a profile at any primitives, from the refinement of the calls of the module from
  a precondition that the accepted calls satisfy;
* `BodyModule.ownedBigCall`: the test `moduleCall`, `BodyModule.ownedCallWith` at the arguments
  that `bigCallArguments` accepts;
* `BodyModule.ownedBigCall_sound`: such a `let` before `return y` is `OwnedBigReady`, from the
  refinement of the calls of the module from `countedBigArguments P`: the premise `moduleCallSound`
  of `checkOwnedBig_sound`;
* `BodyModule.closedContractCall`: the test `contract`, a `let` that `BodyModule.contractCall`
  accepts, of a name that no declaration of the module has;
* `BodyModule.closedContractCall_sound`: such a `let` is a `ContractLet` at the closed calls of the
  module (`Runtime.Primitives.closeCalls`) whose closed calls of its callee are calls of the
  primitives, when the calls of the primitives are the source model's: the premise `contractLet`
  of `checkOwnedBig_sound`.

All hold for every program.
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
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}

/-- A `ContractLet` at the primitives `primitives` is one at the primitives `other` whose calls of
its callee are calls of `primitives` (`calls`): its result types and its purity hold of the calls
of `other` through `calls`, and its other fields do not mention the primitives. -/
def ContractLet.ofCalls {directContext : Direct.Context} {caller : Clight.Function}
    {P : List (Decl .impure)} {other : Runtime.Primitives} {declaration : LetDecl .impure}
    {next : Code .impure}
    (contract :
      ContractLet program directContext caller functions P primitives declaration next)
    (calls :
      ∀ arguments state finalState result,
        other.call contract.target.name arguments state finalState result →
          primitives.call contract.target.name arguments state finalState result) :
    ContractLet program directContext caller functions P other declaration next :=
  { contract with
    resultTyped := fun arguments state finalState result call =>
      contract.resultTyped arguments state finalState result (calls _ _ _ _ call)
    pure := fun arguments state finalState result call =>
      contract.pure arguments state finalState result (calls _ _ _ _ call) }

/-- A test of module calls in the generated function of `callee` of the module `P` with the call
table `module`, at a test `accepts` of the callee's name and arguments: `let y := f xs` is a full
application to the locals `xs` of the name `f` of a declaration of `P`, whose name and arguments
`accepts` accepts, `y` has the representation of the result type of `callee`
(`ReturnTypeReadiness.checkReturn`), and `BodyModule.checkCall` accepts the `let` before
`return y` at the first target of the call table named `f`. The names are compared by the UTF-8
bytes of their components. -/
def BodyModule.ownedCallWith
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (accepts : Name → Array (Arg .impure) → Bool)
    (callee : GeneratedCallee program runtime) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match OwnedLocals.ofArguments arguments.toList with
      | some _ =>
          match module.targets.findIdx? fun target => Utf8.Name.bytesEq target.name name with
          | some index =>
              P.any (fun d => Utf8.Name.bytesEq d.name name) &&
                accepts name arguments &&
                (match ReturnTypeReadiness.checkReturn callee.directContext
                    callee.declaration.type declaration.fvarId with
                  | .ok _ => true
                  | .error _ => false) &&
                module.checkCall profile P callee index declaration (.return declaration.fvarId)
          | none => false
      | none => false
  | _ => false

/-- **A checked module call before its return is `OwnedBigReadyWith` from more room.**
`BodyModule.ownedCallWith_sound` at the headroom `headroom + room` at the call: the calls of `P`
refine under the counts at `headroom` (`refined`), the room `room` above them at the call is not
used (`CountedClightCallRunAboveTo.mono`), and the call runs from `headroom + room` to `headroom`
(`OwnedBigReady.callReturn` at the cost `room`). It holds for every program and every room. -/
theorem BodyModule.ownedCallWithRoom_sound
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {other : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader other}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {accepts : Name → Array (Arg .impure) → Bool} {bigs : List FVarId}
    {Run : Nat → List FVarId → List FVarId → Code .impure → Prop}
    {callee : GeneratedCallee program runtime} {declaration : LetDecl .impure}
    {finalHeadroom headroom room : Nat}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {owned borrowed : List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineOn pre (WithCounts headroom extra) program runtime projectionIds P functions
        primitives.call)
    (callsPre :
      ∀ name arguments, accepts name arguments = true →
        ∀ {source : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
          CertiLean.Runtime.OwnedLocalsReady owned borrowed source ∧ source.DropsBig bigs →
            EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values →
              pre name values source)
    (le : finalHeadroom ≤ headroom)
    (checked : module.ownedCallWith profile P accepts callee declaration = true) :
    OwnedBigReadyWith certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type callee.lowered.function finalHeadroom P functions extra bigs Run
      (headroom + room) owned borrowed (.let declaration (.return declaration.fvarId)) := by
  unfold BodyModule.ownedCallWith at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i ids idsFound
      split at checked
      · simp only [Bool.and_eq_true] at checked
        obtain ⟨⟨⟨declared, argumentsChecked⟩, returnChecked⟩, callChecked⟩ := checked
        have ready :
            ReturnTypeReadiness.ReturnReady callee.directContext callee.declaration.type
              declaration.fvarId := by
          revert returnChecked
          cases ReturnTypeReadiness.checkReturn callee.directContext callee.declaration.type
              declaration.fvarId with
          | ok proof => exact fun _ => proof.down
          | error _ => exact fun returnChecked => by cases returnChecked
        refine BodyModule.checkCall_elim callChecked ?_ ?_
        · intro call parameterTypes _ resultChecked
          obtain ⟨rfl, rfl⟩ : name = call.name ∧ arguments = call.arguments := by
            have same := valueShape.symm.trans call.value_eq
            injection same with h1 h2
            exact ⟨h1, h2⟩
          exact .callReturn (cost := room) call
            (BodyModule.checkCall_isTailCall_eq_false callChecked)
            (OwnedLocals.eq_of_ofArguments idsFound)
            (fun holds typed evaluation called =>
              have calls := OwnedBigReady.callReturnCalls_of_refinesOn
                (fact := fun state =>
                  CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs)
                refined call (CallParameterTypes.of_checkModule parameterTypes)
                (fun _ _ _ result _ typed =>
                  CallResultType.of_checkModule resultChecked result typed)
                (callsPre _ _ argumentsChecked) holds typed evaluation called
              ⟨calls.1, CountedClightCallRunAboveTo.mono id (Nat.le_add_right headroom room)
                (Nat.le_refl headroom) calls.2⟩)
            ready le
        · intro call _ _ _ resultChecked
          obtain rfl : name = call.name := by
            have same := valueShape.symm.trans call.value_eq
            injection same
          obtain ⟨d, member, named⟩ := List.any_eq_true.mp declared
          rw [CallResultType.checkExtern, EmitC.Utf8.Name.bytesBEq_eq, Bool.and_eq_true]
            at resultChecked
          have undeclared := List.all_eq_true.mp resultChecked.1 d member
          rw [Utf8.Name.bytesEq_iff.mp named, beq_self_eq_true] at undeclared
          cases undeclared
      · cases checked
    · cases checked
  · cases checked

/-- **A checked module call before its return is `OwnedBigReadyWith`.** A `let y := f xs` that
passes `BodyModule.ownedCallWith` at a test `accepts`, before `return y`, is `OwnedBigReadyWith` at
every run class `Run` in the generated function of `callee` at the result type of `callee`, on the
owned and borrowed locals `owned` and `borrowed`, when the calls of `P` refine under the counts at
`headroom` and `extra` from a precondition `pre` (`refined`), every call that `accepts` accepts
satisfies `pre` on `OwnedLocalsReady` locals beside the big numbers of `bigs` (`callsPre`) and the
headroom is at least `finalHeadroom`: `BodyModule.checkCall` gives an ordinary call (an extern call
has no declaration of `P`) with its parameter and result types, and `OwnedBigReady.callReturn` at
`OwnedBigReady.callReturnCalls_of_refinesOn` gives the route. The profile may be at any primitives
`other`: `BodyModule.checkCall` reads it only at extern calls. It holds for every program; it is
`BodyModule.ownedCallWithRoom_sound` at the room `0`. -/
theorem BodyModule.ownedCallWith_sound
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {other : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader other}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {accepts : Name → Array (Arg .impure) → Bool} {bigs : List FVarId}
    {Run : Nat → List FVarId → List FVarId → Code .impure → Prop}
    {callee : GeneratedCallee program runtime} {declaration : LetDecl .impure}
    {finalHeadroom headroom : Nat}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {owned borrowed : List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineOn pre (WithCounts headroom extra) program runtime projectionIds P functions
        primitives.call)
    (callsPre :
      ∀ name arguments, accepts name arguments = true →
        ∀ {source : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
          CertiLean.Runtime.OwnedLocalsReady owned borrowed source ∧ source.DropsBig bigs →
            EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values →
              pre name values source)
    (le : finalHeadroom ≤ headroom)
    (checked : module.ownedCallWith profile P accepts callee declaration = true) :
    OwnedBigReadyWith certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type callee.lowered.function finalHeadroom P functions extra bigs Run
      headroom owned borrowed (.let declaration (.return declaration.fvarId)) :=
  BodyModule.ownedCallWithRoom_sound (room := 0) refined callsPre le checked

/-- The test `moduleCall` of `checkOwnedBig` in the generated function of `callee` of the module
`P` with the call table `module`: `BodyModule.ownedCallWith` at the arguments that
`bigCallArguments P bigs` accepts. -/
def BodyModule.ownedBigCall
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure)) (bigs : List FVarId)
    (callee : GeneratedCallee program runtime) (declaration : LetDecl .impure) : Bool :=
  module.ownedCallWith profile P (bigCallArguments P bigs) callee declaration

/-- **A checked module call before its return is `OwnedBigReady`.** A `let y := f xs` that passes
`BodyModule.ownedBigCall`, before `return y`, is `OwnedBigReady` in the generated function of
`callee` at the result type of `callee`, at every owned and borrowed locals, when the calls of `P`
refine under the counts at `headroom` and `extra` from `countedBigArguments P` (`refined`) and the
headroom is at least `finalHeadroom`: `BodyModule.ownedCallWith_sound`, whose precondition
`countedBigArguments_of_bigCallArguments` gives from the second half of the fact. It is the premise
`moduleCallSound` of `checkOwnedBig_sound`, for every program. -/
theorem BodyModule.ownedBigCall_sound
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)} {bigs : List FVarId}
    {callee : GeneratedCallee program runtime} {declaration : LetDecl .impure}
    {finalHeadroom headroom : Nat}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {owned borrowed : List FVarId}
    (refined :
      CallsRefineOn (countedBigArguments P) (WithCounts headroom extra) program runtime
        projectionIds P functions primitives.call)
    (le : finalHeadroom ≤ headroom)
    (checked : module.ownedBigCall profile P bigs callee declaration = true) :
    OwnedBigReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type callee.lowered.function finalHeadroom P functions extra bigs headroom
      owned borrowed (.let declaration (.return declaration.fvarId)) :=
  BodyModule.ownedCallWith_sound refined
    (fun _ _ accepted _ _ holds evaluated =>
      countedBigArguments_of_bigCallArguments accepted holds.2 evaluated)
    le checked

/-- The test `contract` of `checkOwnedBig` at the closed calls of the module `P`: a `let` that
`BodyModule.contractCall` accepts, of a name that no declaration of `P` has. The names are
compared by the UTF-8 bytes of their components. -/
def BodyModule.closedContractCall
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  module.contractCall profile P callee declaration next &&
    match declaration.value with
    | .fap name _ => P.all fun d => !Utf8.Name.bytesEq d.name name
    | _ => false

/-- **A checked contract call of a name outside the module is a `ContractLet` at its closed
calls.** A `let` that passes `BodyModule.closedContractCall` is a `ContractLet` at the closed calls
of `P` over `primitives` (`Runtime.Primitives.closeCalls`) whose closed calls of its callee are
calls of `primitives`, when the calls of `primitives` are the source model's:
`BodyModule.contractCall_sound` at `primitives`, whose closed calls of a name that no declaration
of `P` has are calls of `primitives` (`Source.prim_of_closedCall_outside`). It is the premise
`contractLet` of `checkOwnedBig_sound` at the closed calls of `P` and `base = primitives.call`,
for every program. -/
theorem BodyModule.closedContractCall_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {callee : GeneratedCallee program runtime} {declaration : LetDecl .impure}
    {next : Code .impure}
    (model : primitives.call = Source.Model.prims.call)
    (checked : module.closedContractCall profile P callee declaration next = true) :
    ∃ call : ContractLet program callee.directContext callee.lowered.function functions P
        (primitives.closeCalls P) declaration next,
      ∀ arguments state finalState result,
        (primitives.closeCalls P).call call.target.name arguments state finalState result →
          primitives.call call.target.name arguments state finalState result := by
  rw [BodyModule.closedContractCall, Bool.and_eq_true] at checked
  obtain ⟨contract⟩ := BodyModule.contractCall_sound model checked.1
  have outside : ∀ d ∈ P, d.name ≠ contract.target.name := by
    intro d member named
    have undeclared := checked.2
    rw [contract.target.value_eq] at undeclared
    have atDeclaration := List.all_eq_true.mp undeclared d member
    rw [named, Utf8.Name.bytesEq_iff.mpr rfl] at atDeclaration
    cases atDeclaration
  exact ⟨contract.ofCalls fun _ _ _ _ call => Source.prim_of_closedCall_outside outside call,
    fun _ _ _ _ call => Source.prim_of_closedCall_outside outside call⟩

end CertiLean.CompCert.V318.Concrete.Runtime
