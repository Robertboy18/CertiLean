/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.TreeSize
public import CertiLean.Simulation.Concrete.Body.Covered.Check
public import CertiLean.Simulation.Concrete.Heap.Covered.Joins
public import CertiLean.Simulation.Concrete.Heap.Covered.ObjTag
public import CertiLean.Simulation.Concrete.Heap.Covered.ResetCalls
public import CertiLean.Simulation.Concrete.Heap.Covered.Run
public import CertiLean.Simulation.Concrete.Heap.Reset.HeldSteps
public import CertiLean.Simulation.Concrete.Heap.Reset.NestedReady
public import CertiLean.Source.Ownership.CallsMeetAt

import all Lean.Compiler.LCNF.Basic

/-!
# The closed calls at cost relations, from constant-cost bodies

`callContractBoundWith_closedCall` asks of each body a return under `CallContractBoundWith`, at
the cost relation of each callee. The body simulations take `CallContractWith`, a constant cost
per callee. This module joins the two:

* `callContractBoundWith_closedCall_meetAt`: a body entered at cost `cost` whose calls meet the
  relations of their callees at the constant costs of the signatures `atCost cost`
  (`CallsMeetAt`), and that returns under `CallContractWith` at those signatures, returns under
  `CallContractBoundWith`; so the closed calls keep `CallContractBoundWith`. A self call whose
  argument is a projected field of the caller's argument meets the relation `SizeCost` at a cost
  below `cost` (`SizeCost.field`), so `atCost cost` may give the self signature the cost
  `cost - step`.
* `CostsMeet`: the condition at the calls, and `CostsMeet.of_sizeCost`: a self call at a size cost
  below `cost - step`, beside callees at their constant costs, meets it.
* `CoveredRunReady.costsLe`: a covered body stays covered at signatures with the same callees
  and costs at most those it was checked at (so a body checked with a self cost `c` is covered at
  every self cost `cost - step ≤ c`).
* `SelfCallsAtMost self n code`: every path of `code` applies
  `self` at most `n` times; `CoveredRunReady.selfCostAdd`: a covered body whose paths call `self`
  at most `n` times stays covered when the cost of `self` grows by `d`, from `n * d` more headroom;
  `CoveredCasesReady.selfCostAdd`: the same for the bodies with object `cases` before them.
* `ResetBodyReady.selfCostAdd`, `ResetHeldReady.selfCostAdd`: the same for the steps of a reset
  block before its reuse switch, whose summed cost grows by at most `n * d`;
  `ResetHeldReady.selfCostSplit` gives the steps a share `k` of the bound and the reuse switch
  `n - k`.
  `SelfCallsAtMost.foldr_split` splits the bound between `let`s and the code after them, and
  `ResetBodyReady.selfCostSplit` raises the call `let`s at their share `k` of the bound.
* `CoveredCasesReady.mono` and `NestedResetReadyWith.shift`: the readiness of the bodies with
  object `cases` and of the chains of nested reset blocks at a larger headroom.
* `CoveredJoinsReadyWith.selfCostAdd`: a body with join points and reset blocks whose paths call
  `self` at most `n` times stays ready when the cost of `self` grows by `d`, from every headroom
  at least `n * d` above its own; the bound passes into join point bodies
  (`SelfCallsAtMost.joinValue`, `joinNext`, `of_foldr`), store chains
  (`ScalarSetChain.selfCalls`), reset steps (`ResetHeldReady.selfCalls`) and nested reset chains
  (`NestedResetReadyWith.selfCalls`), and byte decisions of a reset block
  (`ResetDecisionReady.selfCostAdd`, whose leaves take the bound of their own paths).
* `CoveredJoinsReadyWith.costsLe` (from `ResetBodyReady.costsLe`, `ResetHeldReady.costsLe`,
  `CoveredCasesReady.costsLe`, `ResetDecisionReady.costsLe`): the same body stays ready at
  cheaper signatures from every larger headroom; `CoveredJoinsReadyWith.atSelfCost`: it is ready
  at every self cost `c` from `n * (c - cost)` more headroom.
* `CountsFit.decrementKnown` (from `CountsFit.constructorReleaseFields`): a nonpersistent `dec`
  with a known object count keeps the room of every count, on the shared and on the exclusive path.
* `CountsFit.maskedFields`: the slow arm of a reset switch (`Source.Ownership.maskedFields`), whose
  increments use the room of its incremented locals, reaches its closing jump with the rest.

The statement holds for every program, signature, cost relation and heap kind.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}

/-- `CostsMeet signatures bounds atCost cost callee arguments state`: the condition at a call of
`callee` at `arguments` in `state` in a body entered at cost `cost`: at the flags and the constant
cost `calleeCost` of `callee` in the signatures `atCost cost`, `callee` has the same flags in
`signatures` and its relation in `bounds` holds at `calleeCost`. -/
def CostsMeet (signatures : Name → Option (CountedSignature certified program runtime))
    (bounds : CountedSignature certified program runtime → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → Nat → Prop)
    (atCost : Nat → Name → Option (CountedSignature certified program runtime)) (cost : Nat)
    (callee : Name) (arguments : List CertiLean.Runtime.Value)
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ flags calleeCost, signatureFlagsCosts (atCost cost) callee = some (flags, calleeCost) →
    ∃ bound, signatureFlagsBounds signatures bounds callee = some (flags, bound) ∧
      bound arguments state calleeCost

/-- **A self call at a smaller size meets the costs, for all programs.** Let the self signature
`signature` of `self` have the relation `SizeCost step base position`, and let the signatures
`atCost cost` give `self` the cost `cost - step` and every other callee its signature in
`signatures`, whose relation holds at its constant cost. A call of `self` whose arguments have a
size cost `cost'` with `cost' + step ≤ cost`, and every call of another callee, meet
`CostsMeet signatures bounds atCost cost`. -/
theorem CostsMeet.of_sizeCost
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {bounds : CountedSignature certified program runtime → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → Nat → Prop}
    {atCost : Nat → Name → Option (CountedSignature certified program runtime)}
    {self callee : Name} {signature : CountedSignature certified program runtime}
    {step base position cost : Nat} {arguments : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (signature_eq : signatures self = some signature)
    (bounds_eq : bounds signature = CertiLean.Runtime.SizeCost step base position)
    (self_eq : atCost cost self = some { signature with cost := cost - step })
    (others : ∀ name, name ≠ self → atCost cost name = signatures name)
    (constant : ∀ name other, name ≠ self → signatures name = some other →
      ∀ arguments state, bounds other arguments state other.cost)
    (below : callee = self → ∃ cost', CertiLean.Runtime.SizeCost step base position arguments
      state cost' ∧ cost' + step ≤ cost) :
    CostsMeet signatures bounds atCost cost callee arguments state := by
  intro flags calleeCost flags_eq
  by_cases self_callee : callee = self
  · subst self_callee
    simp only [signatureFlagsCosts, self_eq, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at flags_eq
    obtain ⟨rfl, rfl⟩ := flags_eq
    obtain ⟨cost', ⟨argument, n, argument_eq, bounded, le⟩, room⟩ := below rfl
    refine ⟨bounds signature,
      by simp only [signatureFlagsBounds, signature_eq, Option.map_some], ?_⟩
    rw [bounds_eq]
    exact ⟨argument, n, argument_eq, bounded, by omega⟩
  · simp only [signatureFlagsCosts, others _ self_callee, Option.map_eq_some_iff,
      Prod.mk.injEq] at flags_eq
    obtain ⟨other, other_eq, rfl, rfl⟩ := flags_eq
    exact ⟨_, by simp only [signatureFlagsBounds, other_eq, Option.map_some],
      constant _ _ self_callee other_eq _ _⟩

/--
**The closed calls of a module whose bodies meet the cost relations of their calls keep the
contract at those relations, for all programs.** Let `atCost cost` be signatures with constant
costs for a body entered at cost `cost`. If every body of a signature of `signatures`, entered at
`cost` with `bounds signature values callerState cost`,

* applies each callee only where the callee's relation in `bounds` holds at its constant cost in
  `atCost cost` (`calls`, a `CallsMeetAt` of the body from its entry state at `CostsMeet`), and
* returns under `CallContractWith` at the flags and costs of `atCost cost` (`body`), from room
  for `headroom + cost` with room for `headroom`,

then the closed calls of `P` over `primitives.call` keep `CallContractBoundWith` at
`State.KindHeap kind`, at the borrow flags of `signatures` and the relations `bounds`.

By `callContractBoundWith_closedCall`: the body's run transfers to the calls of the run that meet
the relations (`exec_restrictCallsAt`), where the contract at the relations gives the contract at
the constant costs of `atCost cost` (`CallContractBoundWith.restrict`).
-/
theorem callContractBoundWith_closedCall_meetAt
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {bounds : CountedSignature certified program runtime → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → Nat → Prop}
    {atCost : Nat → Name → Option (CountedSignature certified program runtime)}
    {kind : CertiLean.Runtime.Payload → Prop}
    (declaration_eq :
      ∀ name signature, signatures name = some signature →
        ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → signatures name = none)
    (distinct :
      ∀ name signature, signatures name = some signature →
        (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (calls :
      ∀ name signature, signatures name = some signature →
        ∀ (R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
            CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
          cost values callerState state,
          bounds signature values callerState cost →
          bindParams (Runtime.model { primitives with call := R })
              signature.callee.declaration.params.toList values
              (Source.Model.enter callerState) = some state →
          Source.Ownership.Invariant.CallsMeetAt (Runtime.model { primitives with call := R })
            (CostsMeet signatures bounds atCost cost) .empty state signature.callee.code)
    (body :
      ∀ name signature, signatures name = some signature →
        ∀ cost (R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
            CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop),
          (∀ name values state finalState result, R name values state finalState result →
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave name values state finalState result) →
          CertiLean.Runtime.CallContractWith (CertiLean.Runtime.State.KindHeap kind)
            (signatureFlagsCosts (atCost cost)) (signatureObjects signatures) R →
          ∀ frame headroom state finalState result,
            let owned := CertiLean.Runtime.ownedArguments
              (signature.callee.declaration.params.toList.map (·.borrow))
              (signature.callee.declaration.params.toList.map (·.fvarId))
            CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
                CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧
                state.KindHeap kind →
              ObjectLocalsBoxed signature.callee.directContext owned state →
              CountsFit (headroom + cost) state →
              1 + (headroom + cost) < 2 ^ 31 →
              Exec (Runtime.model { primitives with call := R }) .empty state
                signature.callee.code (.returned result finalState) →
              CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState
                  finalState ∧
                CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
                finalState.KindHeap kind ∧ CountsFit headroom finalState ∧
                (Direct.isObjectType signature.callee.declaration.type = true →
                  ∀ scalar, result ≠ .scalar scalar)) :
    CertiLean.Runtime.CallContractBoundWith (CertiLean.Runtime.State.KindHeap kind)
      (signatureFlagsBounds signatures bounds) (signatureObjects signatures)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) := by
  refine callContractBoundWith_closedCall declaration_eq primitive distinct ?_
  intro name signature signature_eq R sub contract frame headroom cost values callerState state
    finalState result bounded binding _ locals boxed fits room execution
  have run := Source.Ownership.Invariant.exec_restrictCallsAt execution
    (calls name signature signature_eq R cost values callerState state bounded binding)
  exact body name signature signature_eq cost
    (fun callee arguments state' finalState' result' =>
      R callee arguments state' finalState' result' ∧
        CostsMeet signatures bounds atCost cost callee arguments state')
    (fun name values state finalState result run => sub name values state finalState result
      run.1)
    (contract.restrict fun _ _ _ _ _ _ _ cost_eq run =>
      let ⟨bound, bound_eq, holds⟩ := run.2 _ _ cost_eq
      ⟨bound, bound_eq, holds, run.1⟩)
    frame headroom state finalState result locals boxed fits room run

/-- Signatures with the same callee at a name give the same callee function there, for every
name. -/
theorem CountedSignature.functions_of_callee
    {signatures signatures' : Name → Option (CountedSignature certified program runtime)}
    {name : Name} {signature signature' : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature)
    (signature'_eq : signatures' name = some signature')
    (callee_eq : signature'.callee = signature.callee) :
    CountedSignature.functions signatures' name = CountedSignature.functions signatures name := by
  simp only [CountedSignature.functions, signature_eq, signature'_eq, Option.map_some, callee_eq]

/-- **Cheaper signatures keep a covered body, for all programs.** A body that is `CoveredRunReady`
at `signatures` is `CoveredRunReady` at the same headrooms at every `signatures'` that gives each
name of `signatures` a signature with the same callee and at most the same cost. Only the `call`
constructor reads the signatures: its callee lookup is unchanged and its smaller cost leaves room
(`CoveredRunReady.mono`). -/
theorem CoveredRunReady.costsLe {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures signatures' : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure}
    (costs : ∀ name signature, signatures name = some signature →
      ∃ signature', signatures' name = some signature' ∧ signature'.callee = signature.callee ∧
        signature'.cost ≤ signature.cost)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code) :
    CoveredRunReady certified program runtime projectionIds primitives directContext
      returnType caller signatures' frame finalHeadroom headroom owned code := by
  induction ready with
  | «return» fvarId ready le owned_mem => exact .return fvarId ready le owned_mem
  | projection a b c d e f _ ih => exact .projection a b c d e f ih
  | inc includes header small _ ih => exact .inc includes header small ih
  | decCall a b c d _ ih => exact .decCall a b c d ih
  | persistentInc _ ih => exact .persistentInc ih
  | persistentDec a _ ih => exact .persistentDec a ih
  | call callLet notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds
      reorder fresh resultBoxed _ ih =>
      obtain ⟨signature', signature'_eq, callee_eq, le⟩ := costs _ _ signature_eq
      have lookup :=
        (CountedSignature.functions_of_callee signature_eq signature'_eq callee_eq).trans
          callLet.functionLookup
      rw [← callee_eq] at parameterTypes resultTyped consumed_eq resultBoxed
      exact (CoveredRunReady.call (signature := signature')
        { callLet with functionLookup := lookup } notTail signature'_eq arguments_eq
        parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed ih).mono
        (Nat.add_le_add_left le _)
  | scalarLiteral a b c d e f _ ih => exact .scalarLiteral a b c d e f ih
  | unbox a b c d e f g _ ih => exact .unbox a b c d e f g ih
  | scalarIf a b c _ ih => exact .scalarIf a b c ih
  | scalarSwitch a b c d _ ih => exact .scalarSwitch a b c d ih
  | decKnownCall a b c d e _ ih => exact .decKnownCall a b c d e ih
  | boxedScalar a b c d e f g _ ih => exact .boxedScalar a b c d e f g ih
  | natural a b c d e f g _ ih => exact .natural a b c d e f g ih
  | reference a b c d e f g h i j k l _ ih => exact .reference a b c d e f g h i j k l ih
  | unboxNarrow a b c d e f g _ ih => exact .unboxNarrow a b c d e f g ih

/-- `SelfCallsAtMost self n code`: every path of `code` applies (`fap`) `self` at most `n` times.
A `let` of a full application of `self` counts one, a `cases` bounds each alternative by `n`, and a
join point adds the bound of its body to the bound of the code after it (a path of that code jumps
at most once into the body). -/
inductive SelfCallsAtMost (self : Name) : Nat → Code .impure → Prop where
  /-- A `let` of a full application of `self`. -/
  | selfCall {n m : Nat} {declaration : LetDecl .impure} {next : Code .impure}
      {arguments : Array (Arg .impure)} (value_eq : declaration.value = .fap self arguments)
      (rest : SelfCallsAtMost self n next) (le : n + 1 ≤ m) :
      SelfCallsAtMost self m (.let declaration next)
  /-- Any other `let`. -/
  | «let» {n : Nat} {declaration : LetDecl .impure} {next : Code .impure}
      (other : ∀ arguments, declaration.value ≠ .fap self arguments)
      (rest : SelfCallsAtMost self n next) :
      SelfCallsAtMost self n (.let declaration next)
  /-- A `cases`. -/
  | cases {n : Nat} {cases : Cases .impure}
      (alternatives : ∀ alternative ∈ cases.alts.toList,
        SelfCallsAtMost self n alternative.getCode) :
      SelfCallsAtMost self n (.cases cases)
  /-- A `return`. -/
  | «return» {n : Nat} {fvarId : FVarId} : SelfCallsAtMost self n (.return fvarId)
  /-- An `unreachable`. -/
  | unreach {n : Nat} {type : Expr} : SelfCallsAtMost self n (.unreach type)
  /-- An increment. -/
  | increment {n : Nat} {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {next : Code .impure} (rest : SelfCallsAtMost self n next) :
      SelfCallsAtMost self n (.inc fvarId count check persistent next)
  /-- A decrement. -/
  | decrement {n : Nat} {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {objects : Option Nat} {next : Code .impure} (rest : SelfCallsAtMost self n next) :
      SelfCallsAtMost self n (.dec fvarId count check persistent objects next)
  /-- A deletion. -/
  | delete {n : Nat} {fvarId : FVarId} {next : Code .impure}
      (rest : SelfCallsAtMost self n next) : SelfCallsAtMost self n (.del fvarId next)
  /-- A `size_t` store. -/
  | usizeSet {n : Nat} {fvarId valueId : FVarId} {index : Nat} {next : Code .impure}
      (rest : SelfCallsAtMost self n next) :
      SelfCallsAtMost self n (.uset fvarId index valueId next)
  /-- A scalar store. -/
  | scalarSet {n : Nat} {fvarId valueId : FVarId} {index offset : Nat} {type : Expr}
      {next : Code .impure} (rest : SelfCallsAtMost self n next) :
      SelfCallsAtMost self n (.sset fvarId index offset valueId type next)
  /-- A join point: the bound of its body plus the bound of the code after it. -/
  | joinPoint {n body after : Nat} {decl : FunDecl .impure} {next : Code .impure}
      (value : SelfCallsAtMost self body decl.value) (rest : SelfCallsAtMost self after next)
      (le : body + after ≤ n) : SelfCallsAtMost self n (.jp decl next)
  /-- A jump. -/
  | jump {n : Nat} {fvarId : FVarId} {args : Array (Arg .impure)} :
      SelfCallsAtMost self n (.jmp fvarId args)
  /-- An object store. -/
  | objectSet {n : Nat} {fvarId : FVarId} {index : Nat} {arg : Arg .impure}
      {next : Code .impure} (rest : SelfCallsAtMost self n next) :
      SelfCallsAtMost self n (.oset fvarId index arg next)
  /-- A tag store. -/
  | setTag {n : Nat} {fvarId : FVarId} {tag : Nat} {next : Code .impure}
      (rest : SelfCallsAtMost self n next) : SelfCallsAtMost self n (.setTag fvarId tag next)

/-- A larger bound holds: `SelfCallsAtMost self n code` gives `SelfCallsAtMost self m code` for
every `m ≥ n`, for every name and code. -/
theorem SelfCallsAtMost.mono {self : Name} {n : Nat} {code : Code .impure}
    (calls : SelfCallsAtMost self n code) : ∀ {m}, n ≤ m → SelfCallsAtMost self m code := by
  induction calls with
  | selfCall value_eq rest le _ => exact fun more => .selfCall value_eq rest (by omega)
  | «let» other _ ih => exact fun more => .let other (ih more)
  | cases _ ih => exact fun more => .cases fun alternative member => ih alternative member more
  | «return» => exact fun _ => .return
  | unreach => exact fun _ => .unreach
  | increment _ ih => exact fun more => .increment (ih more)
  | decrement _ ih => exact fun more => .decrement (ih more)
  | delete _ ih => exact fun more => .delete (ih more)
  | usizeSet _ ih => exact fun more => .usizeSet (ih more)
  | scalarSet _ ih => exact fun more => .scalarSet (ih more)
  | joinPoint value rest le _ _ => exact fun more => .joinPoint value rest (by omega)
  | jump => exact fun _ => .jump
  | objectSet _ ih => exact fun more => .objectSet (ih more)
  | setTag _ ih => exact fun more => .setTag (ih more)

/-- Removing the leading stores on `target` (`ScalarSetChain.strip`) keeps the bound, for every
name, bound, target and code. -/
theorem SelfCallsAtMost.strip {self : Name} {n : Nat} {code : Code .impure} (target : FVarId)
    (calls : SelfCallsAtMost self n code) :
    SelfCallsAtMost self n (ScalarSetChain.strip target code) := by
  induction calls with
  | usizeSet rest ih =>
      unfold ScalarSetChain.strip
      split
      · exact ih
      · exact .usizeSet rest
  | scalarSet rest ih =>
      unfold ScalarSetChain.strip
      split
      · exact ih
      · exact .scalarSet rest
  | selfCall value_eq rest le => exact .selfCall value_eq rest le
  | «let» other rest => exact .let other rest
  | cases alternatives => exact .cases alternatives
  | «return» => exact .return
  | unreach => exact .unreach
  | increment rest => exact .increment rest
  | decrement rest => exact .decrement rest
  | delete rest => exact .delete rest
  | joinPoint value rest le => exact .joinPoint value rest le
  | jump => exact .jump
  | objectSet rest => exact .objectSet rest
  | setTag rest => exact .setTag rest

/-- The code after a `let` calls `self` at most as often as the `let` does, for every name, bound
and code. -/
theorem SelfCallsAtMost.next_of_let {self : Name} {n : Nat} {declaration : LetDecl .impure}
    {next : Code .impure} (calls : SelfCallsAtMost self n (.let declaration next)) :
    SelfCallsAtMost self n next := by
  cases calls with
  | selfCall _ rest le => exact rest.mono (by omega)
  | «let» _ rest => exact rest

/-- Raising the cost of one signature keeps the callee functions, for every name. -/
theorem CountedSignature.functions_selfCost
    {signatures : Name → Option (CountedSignature certified program runtime)} {self : Name}
    {signature : CountedSignature certified program runtime} {d : Nat}
    (signature_eq : signatures self = some signature) (name : Name) :
    CountedSignature.functions
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name) name =
      CountedSignature.functions signatures name := by
  by_cases same : name = self
  · subst same
    simp [CountedSignature.functions, signature_eq]
  · simp [CountedSignature.functions, same]

/-- **A dearer self signature keeps a covered body, from more headroom, for all programs.** Let
`signatures self = some signature`, and let `signatures'` give `self` the cost `signature.cost + d`
and every other name its signature in `signatures`. A body that is `CoveredRunReady` at
`signatures` from `headroom`, and whose paths call `self` at most `n` times, is `CoveredRunReady`
at `signatures'` from `headroom + n * d`. -/
theorem CoveredRunReady.selfCostAdd {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure} {self : Name}
    {signature : CountedSignature certified program runtime} {d n : Nat}
    (signature_eq : signatures self = some signature)
    (calls : SelfCallsAtMost self n code)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code) :
    CoveredRunReady certified program runtime projectionIds primitives directContext returnType
      caller
      (fun name => if name = self then some { signature with cost := signature.cost + d }
        else signatures name)
      frame finalHeadroom (headroom + n * d) owned code := by
  induction ready generalizing n with
  | «return» fvarId ready le owned_mem =>
      exact .return fvarId ready (Nat.le_trans le (Nat.le_add_right _ _)) owned_mem
  | projection a b c d e f _ ih => exact .projection a b c d e f (ih calls.next_of_let)
  | inc includes header small _ ih =>
      cases calls with
      | increment rest =>
          exact (CoveredRunReady.inc includes header small (ih rest)).mono (by omega)
  | decCall a b c d _ ih =>
      cases calls with
      | decrement rest => exact .decCall a b c d (ih rest)
  | persistentInc _ ih =>
      cases calls with
      | increment rest => exact .persistentInc (ih rest)
  | persistentDec a _ ih =>
      cases calls with
      | decrement rest => exact .persistentDec a (ih rest)
  | @call headroom _ _ _ declaration _ called _ callLet notTail called_eq arguments_eq
      parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed _ ih =>
      have lookup := (CountedSignature.functions_selfCost (d := d) signature_eq _).trans
        callLet.functionLookup
      by_cases same : callLet.name = self
      · rw [same, signature_eq] at called_eq
        cases called_eq
        cases calls with
        | «let» other _ =>
            exact absurd (callLet.value_eq.trans (by rw [same])) (other _)
        | @selfCall m _ _ _ _ _ rest le =>
            have more := Nat.mul_le_mul_right d le
            rw [Nat.succ_mul] at more
            exact (CoveredRunReady.call (signature := { signature with cost := signature.cost + d })
              { callLet with functionLookup := lookup } notTail (by simp [same]) arguments_eq
              parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed
              (ih rest)).mono (by dsimp only; omega)
      · exact (CoveredRunReady.call (signature := called)
          { callLet with functionLookup := lookup } notTail (by simp [same, called_eq])
          arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed
          (ih calls.next_of_let)).mono (by omega)
  | scalarLiteral a b c d e f _ ih => exact .scalarLiteral a b c d e f (ih calls.next_of_let)
  | unbox a b c d e f g _ ih => exact .unbox a b c d e f g (ih calls.next_of_let)
  | scalarIf a b c _ ih =>
      cases calls with
      | cases alternatives =>
          exact .scalarIf a b c fun alternative member =>
            ih alternative member (alternatives alternative member)
  | scalarSwitch a b c d _ ih =>
      cases calls with
      | cases alternatives =>
          exact .scalarSwitch a b c d fun alternative member =>
            ih alternative member (alternatives alternative member)
  | decKnownCall a b c d e _ ih =>
      cases calls with
      | decrement rest => exact .decKnownCall a b c d e (ih rest)
  | boxedScalar a b c d e f g _ ih => exact .boxedScalar a b c d e f g (ih calls.next_of_let)
  | natural a b c d e f g _ ih => exact .natural a b c d e f g (ih calls.next_of_let)
  | reference a b c d e f g h i j k l _ ih =>
      exact .reference a b c d e f g h i j k l (ih (calls.next_of_let.strip _))
  | unboxNarrow a b c d e f g _ ih => exact .unboxNarrow a b c d e f g (ih calls.next_of_let)

/-- **A dearer self signature keeps the call `let`s of a reset block, for all programs.** Let
`signatures self = some signature`, and let `signatures'` give `self` the cost `signature.cost + d`
and every other name its signature in `signatures`. Call and boxed scalar `let`s `lets` that are
`ResetBodyReady` at `signatures` at the summed cost `cost`, and that call `self` at most `n` times
before any code `rest`, are `ResetBodyReady` at `signatures'` at a summed cost at most
`cost + n * d`. -/
theorem ResetBodyReady.selfCostAdd {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {held held' : List FVarId} {lets : List (LetDecl .impure)} {cost : Nat} {self : Name}
    {signature : CountedSignature certified program runtime} {d n : Nat} {rest : Code .impure}
    (signature_eq : signatures self = some signature)
    (calls :
      SelfCallsAtMost self n (lets.foldr (fun declaration code => .let declaration code) rest))
    (ready :
      ResetBodyReady certified program runtime directContext caller signatures held lets held'
        cost) :
    ∃ cost', cost' ≤ cost + n * d ∧
      ResetBodyReady certified program runtime directContext caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        held lets held' cost' := by
  induction ready generalizing n with
  | nil => exact ⟨0, Nat.zero_le _, .nil⟩
  | @call _ _ _ _ declaration _ called _ _ callLet called_eq arguments_eq parameterTypes
      resultTyped consumed_eq ownedIds reorder fresh resultBoxed _ ih =>
      have lookup := (CountedSignature.functions_selfCost (d := d) signature_eq _).trans
        callLet.functionLookup
      simp only [List.foldr_cons] at calls
      by_cases same : callLet.name = self
      · rw [same, signature_eq] at called_eq
        cases called_eq
        cases calls with
        | «let» other _ =>
            exact absurd (callLet.value_eq.trans (by rw [same])) (other _)
        | @selfCall m _ _ _ _ _ rest le =>
            have more := Nat.mul_le_mul_right d le
            rw [Nat.succ_mul] at more
            obtain ⟨cost', bound, raised⟩ := ih rest
            exact ⟨signature.cost + d + cost', by omega,
              ResetBodyReady.call (signature := { signature with cost := signature.cost + d })
                { callLet with functionLookup := lookup } (by simp [same]) arguments_eq
                parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed raised⟩
      · obtain ⟨cost', bound, raised⟩ := ih calls.next_of_let
        exact ⟨called.cost + cost', by omega,
          ResetBodyReady.call (signature := called) { callLet with functionLookup := lookup }
            (by simp [same, called_eq]) arguments_eq parameterTypes resultTyped consumed_eq
            ownedIds reorder fresh resultBoxed raised⟩
  | boxedScalar valueShape fit objectType fresh _ ih =>
      simp only [List.foldr_cons] at calls
      obtain ⟨cost', bound, raised⟩ := ih calls.next_of_let
      exact ⟨cost', bound, .boxedScalar valueShape fit objectType fresh raised⟩

/-- The self calls of `let`s before code `rest` split into those of the `let`s and those of
`rest`: a bound `n` on `lets` before `rest` gives a bound `k ≤ n` on `lets` before any code
`other` that calls nothing, and the bound `n - k` on `rest`, for every name, `let` list and
code. -/
theorem SelfCallsAtMost.foldr_split {self : Name} {other : Code .impure}
    (idle : SelfCallsAtMost self 0 other) :
    ∀ {n : Nat} {lets : List (LetDecl .impure)} {rest : Code .impure},
      SelfCallsAtMost self n (lets.foldr (fun declaration code => .let declaration code) rest) →
        ∃ k, k ≤ n ∧
          SelfCallsAtMost self k
            (lets.foldr (fun declaration code => .let declaration code) other) ∧
          SelfCallsAtMost self (n - k) rest
  | n, [], _, calls => ⟨0, Nat.zero_le _, idle, by simpa using calls⟩
  | _, _ :: _, _, calls => by
      simp only [List.foldr_cons] at calls ⊢
      cases calls with
      | selfCall value_eq rest le =>
          obtain ⟨k, bound, before, after⟩ := foldr_split idle rest
          exact ⟨k + 1, by omega, .selfCall value_eq before (Nat.le_refl _),
            after.mono (by omega)⟩
      | «let» different rest =>
          obtain ⟨k, bound, before, after⟩ := foldr_split idle rest
          exact ⟨k, bound, .let different before, after⟩

/-- **A dearer self signature keeps the call `let`s of a reset block and leaves the rest of the
self calls to the code after them, for all programs.** Under the hypotheses of
`ResetBodyReady.selfCostAdd`, the bound `n` splits as `k ≤ n` for the `let`s, whose summed cost
grows to at most `cost + k * d`, and `n - k` for the code `rest` after them. -/
theorem ResetBodyReady.selfCostSplit {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {held held' : List FVarId} {lets : List (LetDecl .impure)} {cost : Nat} {self : Name}
    {signature : CountedSignature certified program runtime} {d n : Nat} {rest : Code .impure}
    (signature_eq : signatures self = some signature)
    (calls :
      SelfCallsAtMost self n (lets.foldr (fun declaration code => .let declaration code) rest))
    (ready :
      ResetBodyReady certified program runtime directContext caller signatures held lets held'
        cost) :
    ∃ k cost', k ≤ n ∧ cost' ≤ cost + k * d ∧ SelfCallsAtMost self (n - k) rest ∧
      ResetBodyReady certified program runtime directContext caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        held lets held' cost' := by
  obtain ⟨k, bound, before, after⟩ :=
    SelfCallsAtMost.foldr_split (other := .unreach default) .unreach calls
  obtain ⟨cost', costBound, raised⟩ := ready.selfCostAdd signature_eq before
  exact ⟨k, cost', bound, costBound, after, raised⟩

/-- **A dearer self signature keeps the steps of a reset block and leaves the rest of the self
calls to the reuse switch, for all programs.** Let `signatures self = some signature`, and let
`signatures'` give `self` the cost `signature.cost + d` and every other name its signature in
`signatures`. Steps `code` before the reuse switch `inner` that are `ResetHeldReady` at
`signatures` at the summed cost `cost`, and that call `self` at most `n` times, split the bound as
`k ≤ n` for the steps, which are `ResetHeldReady` at `signatures'` at a summed cost at most
`cost + k * d`, and `n - k` for `inner`. -/
theorem ResetHeldReady.selfCostSplit {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked : List FVarId} {inner : Code .impure}
    {known held held' : List FVarId} {code : Code .impure} {cost : Nat} {self : Name}
    {signature : CountedSignature certified program runtime} {d n : Nat}
    (signature_eq : signatures self = some signature) (calls : SelfCallsAtMost self n code)
    (ready :
      ResetHeldReady certified program runtime primitives directContext caller signatures token
        flag masked inner known held code held' cost) :
    ∃ k cost', k ≤ n ∧ cost' ≤ cost + k * d ∧ SelfCallsAtMost self (n - k) inner ∧
      ResetHeldReady certified program runtime primitives directContext caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        token flag masked inner known held code held' cost' := by
  induction ready generalizing n with
  | done => exact ⟨0, 0, Nat.zero_le _, by simp, by simpa using calls, .done⟩
  | @call _ _ _ _ _ declaration _ called _ _ callLet called_eq arguments_eq parameterTypes
      resultTyped consumed_eq ownedIds reorder fresh resultBoxed notTail tokenFresh flagFresh
      maskedFresh _ ih =>
      have lookup := (CountedSignature.functions_selfCost (d := d) signature_eq _).trans
        callLet.functionLookup
      by_cases same : callLet.name = self
      · rw [same, signature_eq] at called_eq
        cases called_eq
        cases calls with
        | «let» other _ =>
            exact absurd (callLet.value_eq.trans (by rw [same])) (other _)
        | @selfCall m _ _ _ _ _ rest le =>
            obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih rest
            have more : (k + 1) * d = k * d + d := Nat.succ_mul k d
            exact ⟨k + 1, signature.cost + d + cost', by omega, by omega, after.mono (by omega),
              ResetHeldReady.call (signature := { signature with cost := signature.cost + d })
                { callLet with functionLookup := lookup } (by simp [same]) arguments_eq
                parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed notTail
                tokenFresh flagFresh maskedFresh raised⟩
      · obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih calls.next_of_let
        exact ⟨k, called.cost + cost', kBound, by omega, after,
          ResetHeldReady.call (signature := called) { callLet with functionLookup := lookup }
            (by simp [same, called_eq]) arguments_eq parameterTypes resultTyped consumed_eq
            ownedIds reorder fresh resultBoxed notTail tokenFresh flagFresh maskedFresh raised⟩
  | boxedScalar a b c e f g h _ ih =>
      obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih calls.next_of_let
      exact ⟨k, cost', kBound, bound, after, .boxedScalar a b c e f g h raised⟩
  | dec reorder _ ih =>
      cases calls with
      | decrement rest =>
          obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih rest
          exact ⟨k, cost', kBound, bound, after, .dec reorder raised⟩
  | @inc _ _ _ _ count _ _ _ member small _ ih =>
      cases calls with
      | increment rest =>
          obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih rest
          exact ⟨k, count + cost', kBound, by omega, after, .inc member small raised⟩
  | @projectionInc _ _ _ _ _ _ count _ _ _ a b c e f g h small _ ih =>
      cases calls.next_of_let with
      | increment rest =>
          obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih rest
          exact ⟨k, count + cost', kBound, by omega, after,
            .projectionInc a b c e f g h small raised⟩
  | scalarLiteral a b c e f g _ ih =>
      obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih calls.next_of_let
      exact ⟨k, cost', kBound, bound, after, .scalarLiteral a b c e f g raised⟩
  | scalarSet a b c e _ ih =>
      cases calls with
      | scalarSet rest =>
          obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih rest
          exact ⟨k, cost', kBound, bound, after, .scalarSet a b c e raised⟩
  | usizeSet a b c _ ih =>
      cases calls with
      | usizeSet rest =>
          obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih rest
          exact ⟨k, cost', kBound, bound, after, .usizeSet a b c raised⟩
  | constructor a b c e f g h i j _ ih =>
      obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih calls.next_of_let
      exact ⟨k, cost', kBound, bound, after, .constructor a b c e f g h i j raised⟩
  | natural a b c e f g h i _ ih =>
      obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih calls.next_of_let
      exact ⟨k, cost', kBound, bound, after, .natural a b c e f g h i raised⟩
  | taggedBox a b c e f g h _ ih =>
      obtain ⟨k, cost', kBound, bound, after, raised⟩ := ih calls.next_of_let
      exact ⟨k, cost', kBound, bound, after, .taggedBox a b c e f g h raised⟩

/-- **A dearer self signature keeps the steps of a reset block, for all programs.** Let
`signatures self = some signature`, and let `signatures'` give `self` the cost `signature.cost + d`
and every other name its signature in `signatures`. Steps `code` before the reuse switch `inner`
that are `ResetHeldReady` at `signatures` at the summed cost `cost`, and that call `self` at most
`n` times, are `ResetHeldReady` at `signatures'` at a summed cost at most `cost + n * d`. -/
theorem ResetHeldReady.selfCostAdd {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked : List FVarId} {inner : Code .impure}
    {known held held' : List FVarId} {code : Code .impure} {cost : Nat} {self : Name}
    {signature : CountedSignature certified program runtime} {d n : Nat}
    (signature_eq : signatures self = some signature) (calls : SelfCallsAtMost self n code)
    (ready :
      ResetHeldReady certified program runtime primitives directContext caller signatures token
        flag masked inner known held code held' cost) :
    ∃ cost', cost' ≤ cost + n * d ∧
      ResetHeldReady certified program runtime primitives directContext caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        token flag masked inner known held code held' cost' := by
  obtain ⟨k, cost', kBound, bound, -, raised⟩ := ready.selfCostSplit signature_eq calls
  exact ⟨cost', Nat.le_trans bound (Nat.add_le_add_left (Nat.mul_le_mul_right d kBound) _), raised⟩

/-- **A dearer self signature keeps a covered body with object `cases`, from more headroom, for
all programs.** `CoveredRunReady.selfCostAdd` at every covered body of a `CoveredCasesReady` body
whose paths call `self` at most `n` times: it is `CoveredCasesReady` at the signatures that give
`self` the cost `signature.cost + d` from `headroom + n * d`. -/
theorem CoveredCasesReady.selfCostAdd {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
    {self : Name} {signature : CountedSignature certified program runtime} {d n : Nat}
    (signature_eq : signatures self = some signature) (calls : SelfCallsAtMost self n code)
    (ready :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra code) :
    CoveredCasesReady certified program runtime projectionIds primitives directContext returnType
      caller
      (fun name => if name = self then some { signature with cost := signature.cost + d }
        else signatures name)
      frame finalHeadroom (headroom + n * d) owned extra code := by
  induction ready with
  | covered ready => exact .covered (ready.selfCostAdd signature_eq calls)
  | objectCases a b c e _ ih =>
      cases calls with
      | cases alternatives =>
          exact .objectCases a b c e fun alternative member =>
            ih alternative member (alternatives alternative member)
  | projection a b c e f g h _ ih => exact .projection a b c e f g h (ih calls.next_of_let)
  | decCall a b c e f _ ih =>
      cases calls with
      | decrement rest => exact .decCall a b c e f (ih rest)
  | decKnownCall a b c e f g _ ih =>
      cases calls with
      | decrement rest => exact .decKnownCall a b c e f g (ih rest)

/-- `CoveredCasesReady` at a larger headroom, for all programs: its covered bodies are covered from
more headroom (`CoveredRunReady.mono`), and no other node reads the headroom. -/
theorem CoveredCasesReady.mono {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom headroom' : Nat}
    {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (ready :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra code)
    (more : headroom ≤ headroom') :
    CoveredCasesReady certified program runtime projectionIds primitives directContext returnType
      caller signatures frame finalHeadroom headroom' owned extra code := by
  induction ready with
  | covered ready => exact .covered (ready.mono more)
  | objectCases a b c e _ ih => exact .objectCases a b c e ih
  | projection a b c e f g h _ ih => exact .projection a b c e f g h ih
  | decCall a b c e f _ ih => exact .decCall a b c e f ih
  | decKnownCall a b c e f g _ ih => exact .decKnownCall a b c e f g ih


/-- A chain of nested reset blocks stays ready when the headroom of the block and that of its
reuse body both grow by `e`, for every chain: no premise reads the headroom. -/
theorem NestedResetReadyWith.shift {directContext : Direct.Context} {caller : Clight.Function}
    {scalar : Bool} {headroom : Nat} {outerToken outerFlag origin : FVarId}
    {outerMasked guarded masked owned bodyHeld : List FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {pre : CertiLean.Runtime.State → Prop} {block body : Code .impure}
    {bodyJoins : JoinEnv → JoinEnv} {bodyHeadroom : Nat} (e : Nat)
    (ready :
      NestedResetReadyWith certified program runtime primitives directContext caller scalar
        headroom outerToken outerFlag outerMasked guarded origin released masked indices owned pre
        block bodyJoins bodyHeadroom bodyHeld body) :
    NestedResetReadyWith certified program runtime primitives directContext caller scalar
      (headroom + e) outerToken outerFlag outerMasked guarded origin released masked indices owned
      pre block bodyJoins (bodyHeadroom + e) bodyHeld body := by
  induction ready with
  | held =>
      rw [Nat.add_right_comm _ _ e, Nat.add_right_comm _ _ e]
      apply NestedResetReadyWith.held <;> assumption
  | holder =>
      rw [Nat.add_right_comm _ _ e]
      apply NestedResetReadyWith.holder <;> assumption


/-- The bound on the code that declares a join point bounds the body of the join point, for every
name, bound and join point. -/
theorem SelfCallsAtMost.joinValue {self : Name} {n : Nat} {decl : FunDecl .impure}
    {next : Code .impure} (calls : SelfCallsAtMost self n (.jp decl next)) :
    SelfCallsAtMost self n decl.value := by
  cases calls with
  | joinPoint value _ le => exact value.mono (by omega)

/-- The bound on the code that declares a join point bounds the code after the join point, for
every name, bound and join point. -/
theorem SelfCallsAtMost.joinNext {self : Name} {n : Nat} {decl : FunDecl .impure}
    {next : Code .impure} (calls : SelfCallsAtMost self n (.jp decl next)) :
    SelfCallsAtMost self n next := by
  cases calls with
  | joinPoint _ rest le => exact rest.mono (by omega)

/-- The bound on `let`s before code `rest` bounds `rest`, for every name, bound, `let` list and
code. -/
theorem SelfCallsAtMost.of_foldr {self : Name} {n : Nat} {lets : List (LetDecl .impure)}
    {rest : Code .impure}
    (calls :
      SelfCallsAtMost self n (lets.foldr (fun declaration code => .let declaration code) rest)) :
    SelfCallsAtMost self n rest := by
  obtain ⟨k, -, -, after⟩ :=
    SelfCallsAtMost.foldr_split (other := .unreach default) .unreach calls
  exact after.mono (Nat.sub_le _ _)

/-- A chain of stores (`ScalarSetChain`) keeps the bound on its tail, for every name, bound,
target and chain. -/
theorem ScalarSetChain.selfCalls {self : Name} {n : Nat} {target : FVarId}
    {tail code : Code .impure} (chain : ScalarSetChain target tail code)
    (calls : SelfCallsAtMost self n code) : SelfCallsAtMost self n tail := by
  induction chain with
  | nil => exact calls
  | scalarSet _ _ _ ih =>
      cases calls with
      | scalarSet rest => exact ih rest
  | usizeSet _ _ ih =>
      cases calls with
      | usizeSet rest => exact ih rest

/-- The steps of a reset block keep the bound on the reuse switch `inner` after them, at every
signature map, for all programs: no step is a join point. -/
theorem ResetHeldReady.selfCalls {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked : List FVarId} {inner : Code .impure}
    {known held held' : List FVarId} {code : Code .impure} {cost : Nat} {self : Name} {n : Nat}
    (ready :
      ResetHeldReady certified program runtime primitives directContext caller signatures token
        flag masked inner known held code held' cost)
    (calls : SelfCallsAtMost self n code) : SelfCallsAtMost self n inner := by
  induction ready generalizing n with
  | done => exact calls
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih calls.next_of_let
  | boxedScalar _ _ _ _ _ _ _ _ ih => exact ih calls.next_of_let
  | dec _ _ ih =>
      cases calls with
      | decrement rest => exact ih rest
  | inc _ _ _ ih =>
      cases calls with
      | increment rest => exact ih rest
  | projectionInc _ _ _ _ _ _ _ _ _ ih =>
      cases calls.next_of_let with
      | increment rest => exact ih rest
  | scalarLiteral _ _ _ _ _ _ _ ih => exact ih calls.next_of_let
  | scalarSet _ _ _ _ _ ih =>
      cases calls with
      | scalarSet rest => exact ih rest
  | usizeSet _ _ _ _ ih =>
      cases calls with
      | usizeSet rest => exact ih rest
  | constructor _ _ _ _ _ _ _ _ _ _ ih => exact ih calls.next_of_let
  | natural _ _ _ _ _ _ _ _ _ ih => exact ih calls.next_of_let
  | taggedBox _ _ _ _ _ _ _ _ ih => exact ih calls.next_of_let

/-- A chain of nested reset blocks keeps the bound on the reuse body `body` of its innermost
block, for every chain. -/
theorem NestedResetReadyWith.selfCalls {directContext : Direct.Context} {caller : Clight.Function}
    {scalar : Bool} {headroom : Nat} {outerToken outerFlag origin : FVarId}
    {outerMasked guarded masked owned bodyHeld : List FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {pre : CertiLean.Runtime.State → Prop} {block body : Code .impure}
    {bodyJoins : JoinEnv → JoinEnv} {bodyHeadroom : Nat} {self : Name} {n : Nat}
    (ready :
      NestedResetReadyWith certified program runtime primitives directContext caller scalar
        headroom outerToken outerFlag outerMasked guarded origin released masked indices owned pre
        block bodyJoins bodyHeadroom bodyHeld body)
    (calls : SelfCallsAtMost self n block) : SelfCallsAtMost self n body := by
  induction ready with
  | @held _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ steps _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact (steps.selfCalls calls.joinValue).joinValue
  | @holder _ _ decl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bodyValue _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih_inner =>
      have body : SelfCallsAtMost self n decl.value := calls.joinValue
      rw [bodyValue] at body
      exact (ih_inner (SelfCallsAtMost.of_foldr body)).joinValue

/-- **A dearer self signature keeps a reset decision, from more headroom, for all programs.** Let
`signatures self = some signature`, and let `signatures'` give `self` the cost `signature.cost + d`
and every other name its signature in `signatures`. A byte decision of a reset block that is
`ResetDecisionReady` at `signatures` from `room`, whose paths call `self` at most `n` times, is
`ResetDecisionReady` at `signatures'` from every room `room' ≥ room + n * d`, at leaf predicates
`reuse'` and `covered'` that hold wherever `reuse` and `covered` hold at a leaf that calls `self` at
most `m` times, from `m * d` more room: each step prefix keeps its share `k` of the bound
(`ResetHeldReady.selfCostSplit`) and leaves `n - k` to the rest of the decision. -/
theorem ResetDecisionReady.selfCostAdd {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked known held : List FVarId} {room : Nat} {code : Code .impure}
    {reuse covered reuse' covered' : List FVarId → Nat → Code .impure → Prop}
    {self : Name} {signature : CountedSignature certified program runtime} {d : Nat}
    (signature_eq : signatures self = some signature)
    (reuseMap : ∀ {live budget budget' m tail}, SelfCallsAtMost self m tail →
      budget + m * d ≤ budget' → reuse live budget tail → reuse' live budget' tail)
    (coveredMap : ∀ {live budget budget' m tail}, SelfCallsAtMost self m tail →
      budget + m * d ≤ budget' → covered live budget tail → covered' live budget' tail)
    (tree : ResetDecisionReady certified program runtime primitives directContext caller signatures
      token flag masked reuse covered known held room code) :
    ∀ {n room'}, SelfCallsAtMost self n code → room + n * d ≤ room' →
      ResetDecisionReady certified program runtime primitives directContext caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        token flag masked reuse' covered' known held room' code := by
  induction tree with
  | reuseLeaf leaf => exact fun calls more => .reuseLeaf (reuseMap calls more leaf)
  | deleteLeaf leaf =>
      intro n room' calls more
      cases calls with
      | delete rest => exact .deleteLeaf (coveredMap rest more leaf)
  | byteCases byte route _ ih =>
      intro n room' calls more
      cases calls with
      | cases alternatives =>
          exact .byteCases byte route fun alternative member =>
            ih alternative member (alternatives alternative member) more
  | @steps _ _ _ room cost _ _ prefixSteps _ ih =>
      intro n room' calls more
      obtain ⟨k, cost', kBound, costBound, after, raised⟩ :=
        prefixSteps.selfCostSplit (d := d) signature_eq calls
      have split : (n - k) * d + k * d = n * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel kBound]
      obtain ⟨rest, rfl⟩ : ∃ rest, room' = rest + cost' := ⟨room' - cost', by omega⟩
      exact .steps raised (ih after (by omega))

/-- **A dearer self signature keeps a body with join points, from more headroom, for all
programs.** Let `signatures self = some signature`, and let `signatures'` give `self` the cost
`signature.cost + d` and every other name its signature in `signatures`. A body `code` that is
`CoveredJoinsReadyWith` at `signatures` from `headroom` and calls `self` at most `n` times
(`SelfCallsAtMost`) is `CoveredJoinsReadyWith` at `signatures'` from every headroom
`room ≥ headroom + n * d`: each reset block charges the self calls of its steps to its own cost
(`ResetBodyReady.selfCostSplit`, `ResetHeldReady.selfCostSplit`) and leaves the others to its
reuse body. -/
theorem CoveredJoinsReadyWith.selfCostAdd {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    {self : Name} {signature : CountedSignature certified program runtime} {d : Nat}
    (signature_eq : signatures self = some signature)
    (ready :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact code) :
    ∀ {n room : Nat}, SelfCallsAtMost self n code → headroom + n * d ≤ room →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        frame finalHeadroom resetCalls room fact code := by
  induction ready with
  | @cases _ _ _ _ _ ready joinPoints implies =>
      intro n room selfCalls more
      exact CoveredJoinsReadyWith.cases ((ready.selfCostAdd signature_eq selfCalls).mono more)
        joinPoints implies
  | @objectCases _ _ _ _ _ alternatives _ discriminantLookup objectType discriminantShape route _
      ih_armsReady =>
      intro n room selfCalls more
      have armCalls : ∀ alternative ∈ alternatives,
          SelfCallsAtMost self n alternative.getCode := by
        cases selfCalls with
        | cases armCalls => exact armCalls
      exact CoveredJoinsReadyWith.objectCases discriminantLookup objectType discriminantShape route
        (fun alternative member => ih_armsReady alternative member (armCalls alternative member)
        more)
  | @projection _ _ _ _ _ _ _ valueShape objectType factWrite _ ih_nextReady =>
      intro n room selfCalls more
      exact CoveredJoinsReadyWith.projection valueShape objectType factWrite
        (ih_nextReady selfCalls.next_of_let more)
  | @resetReuse _ _ _ decl _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ switch value chain literals
      params typed declarationType discriminantType releasedFresh checkReleased checkFresh
      tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
      consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh
      entry _ ih_bodyReady =>
      intro n room selfCalls more
      have body : SelfCallsAtMost self n decl.value := selfCalls.joinValue
      rw [value] at body
      have reuse := (SelfCallsAtMost.of_foldr body).joinValue
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + sw.masked.length :=
        ⟨room - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuse (headroom := room') switch value chain literals params
        typed declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
        flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
        consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry
        (ih_bodyReady reuse (by omega))
  | @resetReuseCalls _ _ _ _ decl _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed switch value
      chain literals calls bodyLiterals namesFresh params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry _ ih_bodyReady =>
      intro n room selfCalls more
      have body : SelfCallsAtMost self n decl.value := selfCalls.joinValue
      rw [value] at body
      obtain ⟨k, cost', kBound, costBound, after, raised⟩ :=
        calls.selfCostSplit (d := d) signature_eq (SelfCallsAtMost.of_foldr body)
      have reuse := after.joinValue
      have split : (n - k) * d + k * d = n * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel kBound]
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + cost' + sw.masked.length :=
        ⟨room - cost' - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuseCalls (headroom := room') (cost := cost') allowed switch
        value chain literals raised bodyLiterals namesFresh params typed declarationType
        discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
        reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
        slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry
        (ih_bodyReady reuse (by omega))
  | @resetReuseHeld _ _ _ _ decl _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed switch value
      chain literals steps literalRefinement params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry stores storesJoins _ ih_bodyReady =>
      intro n room selfCalls more
      have body : SelfCallsAtMost self n decl.value := selfCalls.joinValue
      rw [value] at body
      obtain ⟨k, cost', kBound, costBound, after, raised⟩ :=
        steps.selfCostSplit (d := d) signature_eq (SelfCallsAtMost.of_foldr body)
      have reuse := ScalarSetChain.selfCalls stores after.joinValue
      have split : (n - k) * d + k * d = n * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel kBound]
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + cost' + sw.masked.length :=
        ⟨room - cost' - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuseHeld (headroom := room') (cost := cost') allowed switch
        value chain literals raised literalRefinement params typed declarationType discriminantType
        releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
        reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
        keptPairs storedPositions fastReorder zFresh entry stores storesJoins
        (ih_bodyReady reuse (by omega))
  | @increment _ count _ _ _ _ next allowed small transport _ ih_nextReady =>
      intro n room selfCalls more
      have rest : SelfCallsAtMost self n next := by
        cases selfCalls with
        | increment rest => exact rest
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + count := ⟨room - count, by omega⟩
      exact CoveredJoinsReadyWith.increment (headroom := room') allowed small transport
        (ih_nextReady rest (by omega))
  | @decrement _ _ _ _ _ next _ allowed live transport _ ih_nextReady =>
      intro n room selfCalls more
      have rest : SelfCallsAtMost self n next := by
        cases selfCalls with
        | decrement rest => exact rest
      exact CoveredJoinsReadyWith.decrement allowed live transport (ih_nextReady rest more)
  | @decrementKnown _ _ _ _ _ _ next allowed fit live transport _ ih_nextReady =>
      intro n room selfCalls more
      have rest : SelfCallsAtMost self n next := by
        cases selfCalls with
        | decrement rest => exact rest
      exact CoveredJoinsReadyWith.decrementKnown allowed fit live transport (ih_nextReady rest more)
  | @resetNested _ _ allowed _ decl _ sw _ _ _ _ switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct _ _
      guardedFresh _ _ _ _ _ innerDecl _ inner _ _ _ value readValue readType member sized positions
      reorder sub readFresh readTokenFresh readFlagFresh innerSwitch innerMasked innerParams
      innerTyped innerDeclarationType innerDiscriminantType innerReleasedFresh innerCheckReleased
      innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh innerReuse _ _ _ _ _ _
      _ _ _ innerValue innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType
      innerReference innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh
      innerKeptPairs innerStoredPositions innerFastReorder innerZFresh innerReuseFresh
      innerOwnedAllocFresh innerRestKept _ _ _ _ _ _ _ _ _ _ innerReuseValue reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry _ ih_bodyReady =>
      intro n room selfCalls more
      have body : SelfCallsAtMost self n decl.value := selfCalls.joinValue
      rw [value] at body
      have innerBody : SelfCallsAtMost self n innerDecl.value := body.next_of_let.joinValue
      rw [innerValue] at innerBody
      have innerReuseBody : SelfCallsAtMost self n innerReuse.value := innerBody.joinValue
      rw [innerReuseValue] at innerReuseBody
      have reuse := innerReuseBody.joinValue
      obtain ⟨room', rfl⟩ :
          ∃ room', room = room' + inner.masked.length + sw.masked.length :=
        ⟨room - inner.masked.length - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetNested (headroom := room') allowed switch params typed
        declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh
        distinct guardedFresh value readValue readType member sized positions reorder sub readFresh
        readTokenFresh readFlagFresh innerSwitch innerMasked innerParams innerTyped
        innerDeclarationType innerDiscriminantType innerReleasedFresh innerCheckReleased
        innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh innerValue
        innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference innerFits
        innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs
        innerStoredPositions innerFastReorder innerZFresh innerReuseFresh innerOwnedAllocFresh
        innerRestKept innerReuseValue reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh entry (ih_bodyReady reuse (by omega))
  | @scalarCases _ _ _ _ _ alternatives allowed discriminantType route _ ih_armsReady =>
      intro n room selfCalls more
      have armCalls : ∀ alternative ∈ alternatives,
          SelfCallsAtMost self n alternative.getCode := by
        cases selfCalls with
        | cases armCalls => exact armCalls
      exact CoveredJoinsReadyWith.scalarCases allowed discriminantType route (fun alternative member
        => ih_armsReady alternative member (armCalls alternative member) more)
  | @resetArms _ _ _ _ decl _ sw _ _ _ _ _ keepJoin deleteJoin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      allowed switch value keepValue keepParams deleteParams joinsDistinct armsReady deleteHeader
      chain literals steps literalRefinement params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry stores storesJoins _ _ ih_bodyReady
      ih_deleteReady =>
      intro n room selfCalls more
      have body : SelfCallsAtMost self n decl.value := selfCalls.joinValue
      rw [value] at body
      have keepBody : SelfCallsAtMost self n keepJoin.value := body.joinValue
      rw [keepValue] at keepBody
      have deleteBody : SelfCallsAtMost self n deleteJoin.value := body.joinNext.joinValue
      obtain ⟨k, cost', kBound, costBound, after, raised⟩ :=
        steps.selfCostSplit (d := d) signature_eq (SelfCallsAtMost.of_foldr keepBody)
      have reuse := ScalarSetChain.selfCalls stores after.joinValue
      have split : (n - k) * d + k * d = n * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel kBound]
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + cost' + sw.masked.length :=
        ⟨room - cost' - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetArms (headroom := room') (cost := cost') allowed switch value
        keepValue keepParams deleteParams joinsDistinct armsReady deleteHeader chain literals raised
        literalRefinement params typed declarationType discriminantType releasedFresh checkReleased
        checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType
        reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
        fastReorder zFresh entry stores storesJoins (ih_bodyReady reuse (by omega))
        (ih_deleteReady deleteBody (by omega))
  | @resetReuseNestedHeld _ _ _ allowed _ decl _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ innerSw _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ innerCost switch params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh value reads nonempty positions readsFresh
      holderReorder innerSwitch innerParams innerTyped innerDeclarationType innerDiscriminantType
      innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
      innerDistinct outerFresh innerPre innerReuseSwitch innerReuseTarget innerReuseParams
      innerFlagType innerReference innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder
      innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder innerZFresh reuseFresh
      ownedAllocFresh restKept innerSteps literalRefinement entry _ ih_bodyReady =>
      intro n room selfCalls more
      have body : SelfCallsAtMost self n decl.value := selfCalls.joinValue
      rw [value] at body
      have innerBody := (SelfCallsAtMost.of_foldr body).joinValue
      obtain ⟨k, cost', kBound, costBound, after, raised⟩ :=
        innerSteps.selfCostSplit (d := d) signature_eq (innerPre.selfCalls innerBody).joinValue
      have reuse := after.joinValue
      have split : (n - k) * d + k * d = n * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel kBound]
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + cost' + innerCost +
          innerSw.masked.length + sw.masked.length :=
        ⟨room - cost' - innerCost - innerSw.masked.length - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuseNestedHeld (headroom := room') (cost := cost') allowed
        switch params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh value reads nonempty positions readsFresh holderReorder innerSwitch innerParams
        innerTyped innerDeclarationType innerDiscriminantType innerReleasedFresh innerCheckReleased
        innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh innerPre
        innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference innerFits
        innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs
        innerStoredPositions innerFastReorder innerZFresh reuseFresh ownedAllocFresh restKept raised
        literalRefinement entry (ih_bodyReady reuse (by omega))
  | @resetReuseNestedChain headroom innerHeadroom _ allowed _ decl _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct value reads nonempty positions
      readsFresh innerPreWrite innerPreErasure holderReorder inner literalRefinement reuseSwitch
      reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes slowReorder
      allocFresh keptPairs storedPositions fastReorder zFresh entry _ ih_bodyReady =>
      intro n room selfCalls more
      have body : SelfCallsAtMost self n decl.value := selfCalls.joinValue
      rw [value] at body
      have reuse := (NestedResetReadyWith.selfCalls inner (SelfCallsAtMost.of_foldr body)).joinValue
      obtain ⟨e, rfl⟩ : ∃ e, room = innerHeadroom + e + sw.masked.length :=
        ⟨room - innerHeadroom - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuseNestedChain (headroom := headroom + e)
        (innerHeadroom := innerHeadroom + e) allowed switch params typed declarationType
        discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value
        reads nonempty positions readsFresh innerPreWrite innerPreErasure holderReorder
        (NestedResetReadyWith.shift e inner) literalRefinement reuseSwitch reuseTarget reuseParams
        flagType reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
        storedPositions fastReorder zFresh entry (ih_bodyReady reuse (by omega))
  | @resetDecision room _ _ decl _ sw _ _ _ _ allowed deleteHeader literalRefinement switch params
      typed declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct entry tree =>
      intro n room' selfCalls more
      obtain ⟨rest, rfl⟩ : ∃ rest, room' = rest + sw.masked.length :=
        ⟨room' - sw.masked.length, by omega⟩
      refine CoveredJoinsReadyWith.resetDecision allowed deleteHeader literalRefinement switch
        params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct entry
        (ResetDecisionReady.selfCostAdd signature_eq ?_ ?_ tree selfCalls.joinValue (by omega))
      · intro live budget budget' m tail calls bound leaf
        cases leaf with
        | join switch target params byte reference fits args types slow allocFresh kept positions
            fast fresh ready =>
            exact .join switch target params byte reference fits args types slow allocFresh kept
              positions fast fresh
              ⟨ready.1, (ready.2.selfCostAdd (d := d) signature_eq
                (calls.joinValue.strip _)).mono bound⟩
      · exact fun calls bound leaf =>
          ⟨leaf.1, (leaf.2.selfCostAdd (d := d) signature_eq calls).mono bound⟩

/-- **Cheaper signatures keep the call `let`s of a reset block, for all programs.** `let`s that are
`ResetBodyReady` at `signatures` at the summed cost `cost` are `ResetBodyReady` at a summed cost at
most `cost` at every `signatures'` that gives each name of `signatures` a signature with the same
callee and at most the same cost. -/
theorem ResetBodyReady.costsLe {directContext : Direct.Context} {caller : Clight.Function}
    {signatures signatures' : Name → Option (CountedSignature certified program runtime)}
    {held held' : List FVarId} {lets : List (LetDecl .impure)} {cost : Nat}
    (costs : ∀ name signature, signatures name = some signature →
      ∃ signature', signatures' name = some signature' ∧ signature'.callee = signature.callee ∧
        signature'.cost ≤ signature.cost)
    (ready :
      ResetBodyReady certified program runtime directContext caller signatures held lets held'
        cost) :
    ∃ cost', cost' ≤ cost ∧
      ResetBodyReady certified program runtime directContext caller signatures' held lets held'
        cost' := by
  induction ready with
  | nil => exact ⟨0, Nat.zero_le _, .nil⟩
  | call callLet called_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder
      fresh resultBoxed _ ih =>
      obtain ⟨signature', signature'_eq, callee_eq, le⟩ := costs _ _ called_eq
      have lookup :=
        (CountedSignature.functions_of_callee called_eq signature'_eq callee_eq).trans
          callLet.functionLookup
      rw [← callee_eq] at parameterTypes resultTyped consumed_eq resultBoxed
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨signature'.cost + cost', by omega,
        ResetBodyReady.call (signature := signature') { callLet with functionLookup := lookup }
          signature'_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh
          resultBoxed cheaper⟩
  | boxedScalar valueShape fit objectType fresh _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .boxedScalar valueShape fit objectType fresh cheaper⟩

/-- **Cheaper signatures keep the steps of a reset block, for all programs.** Steps before the
reuse switch that are `ResetHeldReady` at `signatures` at the summed cost `cost` are
`ResetHeldReady` at a summed cost at most `cost` at every `signatures'` that gives each name of
`signatures` a signature with the same callee and at most the same cost. -/
theorem ResetHeldReady.costsLe {directContext : Direct.Context} {caller : Clight.Function}
    {signatures signatures' : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked : List FVarId} {inner : Code .impure}
    {known held held' : List FVarId} {code : Code .impure} {cost : Nat}
    (costs : ∀ name signature, signatures name = some signature →
      ∃ signature', signatures' name = some signature' ∧ signature'.callee = signature.callee ∧
        signature'.cost ≤ signature.cost)
    (ready :
      ResetHeldReady certified program runtime primitives directContext caller signatures token
        flag masked inner known held code held' cost) :
    ∃ cost', cost' ≤ cost ∧
      ResetHeldReady certified program runtime primitives directContext caller signatures' token
        flag masked inner known held code held' cost' := by
  induction ready with
  | done => exact ⟨0, Nat.zero_le _, .done⟩
  | call callLet called_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder
      fresh resultBoxed notTail tokenFresh flagFresh maskedFresh _ ih =>
      obtain ⟨signature', signature'_eq, callee_eq, le⟩ := costs _ _ called_eq
      have lookup :=
        (CountedSignature.functions_of_callee called_eq signature'_eq callee_eq).trans
          callLet.functionLookup
      rw [← callee_eq] at parameterTypes resultTyped consumed_eq resultBoxed
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨signature'.cost + cost', by omega,
        ResetHeldReady.call (signature := signature') { callLet with functionLookup := lookup }
          signature'_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh
          resultBoxed notTail tokenFresh flagFresh maskedFresh cheaper⟩
  | boxedScalar a b c e f g h _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .boxedScalar a b c e f g h cheaper⟩
  | dec reorder _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .dec reorder cheaper⟩
  | @inc _ _ _ _ count _ _ _ member small _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨count + cost', by omega, .inc member small cheaper⟩
  | @projectionInc _ _ _ _ _ _ count _ _ _ a b c e f g h small _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨count + cost', by omega, .projectionInc a b c e f g h small cheaper⟩
  | scalarLiteral a b c e f g _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .scalarLiteral a b c e f g cheaper⟩
  | scalarSet a b c e _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .scalarSet a b c e cheaper⟩
  | usizeSet a b c _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .usizeSet a b c cheaper⟩
  | constructor a b c e f g h i j _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .constructor a b c e f g h i j cheaper⟩
  | natural a b c e f g h i _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .natural a b c e f g h i cheaper⟩
  | taggedBox a b c e f g h _ ih =>
      obtain ⟨cost', bound, cheaper⟩ := ih
      exact ⟨cost', bound, .taggedBox a b c e f g h cheaper⟩

/-- **Cheaper signatures keep a covered body with object `cases`, for all programs.**
`CoveredRunReady.costsLe` at every covered body of a `CoveredCasesReady` body: it is
`CoveredCasesReady` at the same headrooms at every `signatures'` that gives each name of
`signatures` a signature with the same callee and at most the same cost. -/
theorem CoveredCasesReady.costsLe {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures signatures' : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (costs : ∀ name signature, signatures name = some signature →
      ∃ signature', signatures' name = some signature' ∧ signature'.callee = signature.callee ∧
        signature'.cost ≤ signature.cost)
    (ready :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned extra code) :
    CoveredCasesReady certified program runtime projectionIds primitives directContext returnType
      caller signatures' frame finalHeadroom headroom owned extra code := by
  induction ready with
  | covered ready => exact .covered (ready.costsLe costs)
  | objectCases a b c e _ ih => exact .objectCases a b c e ih
  | projection a b c e f g h _ ih => exact .projection a b c e f g h ih
  | decCall a b c e f _ ih => exact .decCall a b c e f ih
  | decKnownCall a b c e f g _ ih => exact .decKnownCall a b c e f g ih

/-- **Cheaper signatures keep a reset decision, from more headroom, for all programs.** A byte
decision of a reset block that is `ResetDecisionReady` at `signatures` from `room` is
`ResetDecisionReady` from every room `room' ≥ room` at every `signatures'` that gives each name of
`signatures` a signature with the same callee and at most the same cost, at leaf predicates
`reuse'` and `covered'` that hold wherever `reuse` and `covered` hold, from more room: each step
prefix keeps a cost at most its own (`ResetHeldReady.costsLe`). -/
theorem ResetDecisionReady.costsLe {directContext : Direct.Context} {caller : Clight.Function}
    {signatures signatures' : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked known held : List FVarId} {room : Nat} {code : Code .impure}
    {reuse covered reuse' covered' : List FVarId → Nat → Code .impure → Prop}
    (costs : ∀ name signature, signatures name = some signature →
      ∃ signature', signatures' name = some signature' ∧ signature'.callee = signature.callee ∧
        signature'.cost ≤ signature.cost)
    (reuseMap : ∀ {live budget budget' tail}, budget ≤ budget' → reuse live budget tail →
      reuse' live budget' tail)
    (coveredMap : ∀ {live budget budget' tail}, budget ≤ budget' → covered live budget tail →
      covered' live budget' tail)
    (tree : ResetDecisionReady certified program runtime primitives directContext caller signatures
      token flag masked reuse covered known held room code) :
    ∀ {room'}, room ≤ room' →
      ResetDecisionReady certified program runtime primitives directContext caller signatures'
        token flag masked reuse' covered' known held room' code := by
  induction tree with
  | reuseLeaf leaf => exact fun more => .reuseLeaf (reuseMap more leaf)
  | deleteLeaf leaf => exact fun more => .deleteLeaf (coveredMap more leaf)
  | byteCases byte route _ ih =>
      exact fun more => .byteCases byte route fun alternative member => ih alternative member more
  | @steps _ _ _ room cost _ _ prefixSteps _ ih =>
      intro room' more
      obtain ⟨cost', costBound, cheaper⟩ := prefixSteps.costsLe costs
      obtain ⟨rest, rfl⟩ : ∃ rest, room' = rest + cost' := ⟨room' - cost', by omega⟩
      exact .steps cheaper (ih (by omega))

/-- **Cheaper signatures keep a body with join points and reset blocks, from more headroom, for all
programs.** A body that is `CoveredJoinsReadyWith` at `signatures` from `headroom` is
`CoveredJoinsReadyWith` from every headroom `room ≥ headroom` at every `signatures'` that gives each
name of `signatures` a signature with the same callee and at most the same cost: each reset block
keeps its steps at a cost at most theirs (`ResetBodyReady.costsLe`, `ResetHeldReady.costsLe`) and
passes the slack on to its reuse body. -/
theorem CoveredJoinsReadyWith.costsLe {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures signatures' : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (costs : ∀ name signature, signatures name = some signature →
      ∃ signature', signatures' name = some signature' ∧ signature'.callee = signature.callee ∧
        signature'.cost ≤ signature.cost)
    (ready :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact code) :
    ∀ {room : Nat}, headroom ≤ room →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures' frame finalHeadroom resetCalls room fact code := by
  induction ready with
  | @cases _ _ _ _ _ ready joinPoints implies =>
      intro room more
      exact CoveredJoinsReadyWith.cases ((ready.costsLe costs).mono more) joinPoints implies
  | @objectCases _ _ _ _ _ _ _ discriminantLookup objectType discriminantShape route _ ih_armsReady
      =>
      intro room more
      exact CoveredJoinsReadyWith.objectCases discriminantLookup objectType discriminantShape route
        (fun alternative member => ih_armsReady alternative member more)
  | @projection _ _ _ _ _ _ _ valueShape objectType factWrite _ ih_nextReady =>
      intro room more
      exact CoveredJoinsReadyWith.projection valueShape objectType factWrite (ih_nextReady more)
  | @resetReuse _ _ _ _ _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ switch value chain literals params
      typed declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry _
      ih_bodyReady =>
      intro room more
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + sw.masked.length :=
        ⟨room - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuse (headroom := room') switch value chain literals params
        typed declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
        flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
        consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry
        (ih_bodyReady (by omega))
  | @resetReuseCalls _ _ _ _ _ _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed switch value
      chain literals calls bodyLiterals namesFresh params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry _ ih_bodyReady =>
      intro room more
      obtain ⟨cost', costBound, cheaper⟩ := calls.costsLe costs
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + cost' + sw.masked.length :=
        ⟨room - cost' - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuseCalls (headroom := room') (cost := cost') allowed switch
        value chain literals cheaper bodyLiterals namesFresh params typed declarationType
        discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
        reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
        slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry
        (ih_bodyReady (by omega))
  | @resetReuseHeld _ _ _ _ _ _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed switch value
      chain literals steps literalRefinement params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry stores storesJoins _ ih_bodyReady =>
      intro room more
      obtain ⟨cost', costBound, cheaper⟩ := steps.costsLe costs
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + cost' + sw.masked.length :=
        ⟨room - cost' - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuseHeld (headroom := room') (cost := cost') allowed switch
        value chain literals cheaper literalRefinement params typed declarationType discriminantType
        releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
        reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
        keptPairs storedPositions fastReorder zFresh entry stores storesJoins
        (ih_bodyReady (by omega))
  | @increment _ count _ _ _ _ _ allowed small transport _ ih_nextReady =>
      intro room more
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + count := ⟨room - count, by omega⟩
      exact CoveredJoinsReadyWith.increment (headroom := room') allowed small transport
        (ih_nextReady (by omega))
  | @decrement _ _ _ _ _ _ _ allowed live transport _ ih_nextReady =>
      intro room more
      exact CoveredJoinsReadyWith.decrement allowed live transport (ih_nextReady more)
  | @decrementKnown _ _ _ _ _ _ _ allowed fit live transport _ ih_nextReady =>
      intro room more
      exact CoveredJoinsReadyWith.decrementKnown allowed fit live transport (ih_nextReady more)
  | @resetNested _ _ allowed _ _ _ sw _ _ _ _ switch params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct _ _ guardedFresh _ _ _ _
      _ _ _ inner _ _ _ value readValue readType member sized positions reorder sub readFresh
      readTokenFresh readFlagFresh innerSwitch innerMasked innerParams innerTyped
      innerDeclarationType innerDiscriminantType innerReleasedFresh innerCheckReleased
      innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh _ _ _ _ _ _ _ _ _ _
      innerValue innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference
      innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs
      innerStoredPositions innerFastReorder innerZFresh innerReuseFresh innerOwnedAllocFresh
      innerRestKept _ _ _ _ _ _ _ _ _ _ innerReuseValue reuseSwitch reuseTarget reuseParams flagType
      reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
      fastReorder zFresh entry _ ih_bodyReady =>
      intro room more
      obtain ⟨room', rfl⟩ :
          ∃ room', room = room' + inner.masked.length + sw.masked.length :=
        ⟨room - inner.masked.length - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetNested (headroom := room') allowed switch params typed
        declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh
        distinct guardedFresh value readValue readType member sized positions reorder sub readFresh
        readTokenFresh readFlagFresh innerSwitch innerMasked innerParams innerTyped
        innerDeclarationType innerDiscriminantType innerReleasedFresh innerCheckReleased
        innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh innerValue
        innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference innerFits
        innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs
        innerStoredPositions innerFastReorder innerZFresh innerReuseFresh innerOwnedAllocFresh
        innerRestKept innerReuseValue reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh entry (ih_bodyReady (by omega))
  | @scalarCases _ _ _ _ _ _ allowed discriminantType route _ ih_armsReady =>
      intro room more
      exact CoveredJoinsReadyWith.scalarCases allowed discriminantType route
        (fun alternative member => ih_armsReady alternative member more)
  | @resetArms _ _ _ _ _ _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed switch value
      keepValue keepParams deleteParams joinsDistinct armsReady deleteHeader chain literals steps
      literalRefinement params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType
      reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
      fastReorder zFresh entry stores storesJoins _ _ ih_bodyReady ih_deleteReady =>
      intro room more
      obtain ⟨cost', costBound, cheaper⟩ := steps.costsLe costs
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + cost' + sw.masked.length :=
        ⟨room - cost' - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetArms (headroom := room') (cost := cost') allowed switch value
        keepValue keepParams deleteParams joinsDistinct armsReady deleteHeader chain literals
        cheaper literalRefinement params typed declarationType discriminantType releasedFresh
        checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams
        flagType reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
        storedPositions fastReorder zFresh entry stores storesJoins (ih_bodyReady (by omega))
        (ih_deleteReady (by omega))
  | @resetReuseNestedHeld _ _ _ allowed _ _ _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ innerSw _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ innerCost switch params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh value reads nonempty positions readsFresh
      holderReorder innerSwitch innerParams innerTyped innerDeclarationType innerDiscriminantType
      innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
      innerDistinct outerFresh innerPre innerReuseSwitch innerReuseTarget innerReuseParams
      innerFlagType innerReference innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder
      innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder innerZFresh reuseFresh
      ownedAllocFresh restKept innerSteps literalRefinement entry _ ih_bodyReady =>
      intro room more
      obtain ⟨cost', costBound, cheaper⟩ := innerSteps.costsLe costs
      obtain ⟨room', rfl⟩ : ∃ room', room = room' + cost' + innerCost +
          innerSw.masked.length + sw.masked.length :=
        ⟨room - cost' - innerCost - innerSw.masked.length - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuseNestedHeld (headroom := room') (cost := cost') allowed
        switch params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh value reads nonempty positions readsFresh holderReorder innerSwitch innerParams
        innerTyped innerDeclarationType innerDiscriminantType innerReleasedFresh innerCheckReleased
        innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh innerPre
        innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference innerFits
        innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs
        innerStoredPositions innerFastReorder innerZFresh reuseFresh ownedAllocFresh restKept
        cheaper literalRefinement entry (ih_bodyReady (by omega))
  | @resetReuseNestedChain headroom innerHeadroom _ allowed _ _ _ sw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct value reads nonempty positions
      readsFresh innerPreWrite innerPreErasure holderReorder inner literalRefinement reuseSwitch
      reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes slowReorder
      allocFresh keptPairs storedPositions fastReorder zFresh entry _ ih_bodyReady =>
      intro room more
      obtain ⟨e, rfl⟩ : ∃ e, room = innerHeadroom + e + sw.masked.length :=
        ⟨room - innerHeadroom - sw.masked.length, by omega⟩
      exact CoveredJoinsReadyWith.resetReuseNestedChain (headroom := headroom + e)
        (innerHeadroom := innerHeadroom + e) allowed switch params typed declarationType
        discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value
        reads nonempty positions readsFresh innerPreWrite innerPreErasure holderReorder
        (NestedResetReadyWith.shift e inner) literalRefinement reuseSwitch reuseTarget reuseParams
        flagType reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
        storedPositions fastReorder zFresh entry (ih_bodyReady (by omega))
  | @resetDecision room _ _ _ _ sw _ _ _ _ allowed deleteHeader literalRefinement switch params
      typed declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct entry tree =>
      intro room' more
      obtain ⟨rest, rfl⟩ : ∃ rest, room' = rest + sw.masked.length :=
        ⟨room' - sw.masked.length, by omega⟩
      refine CoveredJoinsReadyWith.resetDecision allowed deleteHeader literalRefinement switch
        params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct entry
        (ResetDecisionReady.costsLe costs ?_ ?_ tree (by omega))
      · intro live budget budget' tail bound leaf
        cases leaf with
        | join switch target params byte reference fits args types slow allocFresh kept positions
            fast fresh ready =>
            exact .join switch target params byte reference fits args types slow allocFresh kept
              positions fast fresh ⟨ready.1, (ready.2.costsLe costs).mono bound⟩
      · exact fun bound leaf => ⟨leaf.1, (leaf.2.costsLe costs).mono bound⟩

/-- **Every self cost keeps a body with join points and reset blocks, for all programs.** A body
that is `CoveredJoinsReadyWith` at `signatures` from `headroom`, with
`signatures self = some signature` and at most `n` self calls on each path, is
`CoveredJoinsReadyWith` at the signatures that give `self` any cost `c` from every headroom
`room ≥ headroom + n * (c - signature.cost)`: by `selfCostAdd` when `c` is larger than
`signature.cost` and by `costsLe` otherwise. -/
theorem CoveredJoinsReadyWith.atSelfCost {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom room n : Nat}
    {resetCalls : Bool} {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    {self : Name} {signature : CountedSignature certified program runtime} (c : Nat)
    (signature_eq : signatures self = some signature) (calls : SelfCallsAtMost self n code)
    (ready :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact code)
    (more : headroom + n * (c - signature.cost) ≤ room) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller
      (fun name => if name = self then some { signature with cost := c } else signatures name)
      frame finalHeadroom resetCalls room fact code := by
  by_cases le : c ≤ signature.cost
  · refine ready.costsLe (fun name found found_eq => ?_) (by omega)
    by_cases same : name = self
    · subst same
      rw [signature_eq] at found_eq
      cases found_eq
      exact ⟨{ signature with cost := c }, by simp, rfl, le⟩
    · exact ⟨found, by simp [same, found_eq], rfl, Nat.le_refl _⟩
  · have raised := ready.selfCostAdd (d := c - signature.cost) signature_eq calls more
    have cost_eq : signature.cost + (c - signature.cost) = c := by omega
    rw [cost_eq] at raised
    exact raised

/-- Releasing a prefix of the object fields of a constructor keeps `CountsFit`: each field is a
release (`CountsFit.release`), and the object written back keeps its header. -/
theorem CountsFit.constructorReleaseFields {headroom : Nat}
    {address : CertiLean.Runtime.Address} {start count : Nat}
    {source later : CertiLean.Runtime.State} (fits : CountsFit headroom source)
    (fields : CertiLean.Runtime.ConstructorReleaseFields address start count source later) :
    CountsFit headroom later := by
  induction fields with
  | zero => exact fits
  | succ field _ ih =>
      apply ih
      cases field with
      | intro _ _ _ release releasedLookup _ _ =>
          have released := fits.release release
          refine released.replaceObject ?_
          have own := released _ _ releasedLookup
          unfold CertiLean.Runtime.HeapObject.withObjectField
          split <;> exact own

/-- A nonpersistent `dec` with a known object count keeps `CountsFit`: the shared path is a
release, and the exclusive path releases a prefix of the fields
(`CountsFit.constructorReleaseFields`) and erases the object. -/
theorem CountsFit.decrementKnown {headroom objects : Nat} {value : CertiLean.Runtime.Value}
    {check : Bool} {source later : CertiLean.Runtime.State} (fits : CountsFit headroom source)
    (step :
      CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) source later) :
    CountsFit headroom later := by
  cases step with
  | knownShared _ _ _ release => exact fits.release release
  | knownExclusive _ _ _ _ _ fields =>
      have released := fits.constructorReleaseFields fields
      exact fun _ _ lookup =>
        released _ _ (CertiLean.Runtime.State.eraseObject_heap_some lookup).2


/-- The counts of the slow arm of a reset switch: its increments of `masked` use room
`masked.length`, and the run continues at the closing jump with room for `headroom`. -/
theorem CountsFit.maskedFields
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    {j x c : FVarId} {fuel : Nat} {code : Code .impure} :
    ∀ {masked : List FVarId} {joins : JoinEnv}
      {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
      {headroom : Nat},
      Source.Ownership.maskedFields j x c fuel code = some masked →
      CountsFit (headroom + masked.length) state →
      Exec (Runtime.model primitives) joins state code outcome →
      ∃ later args, CountsFit headroom later ∧
        Exec (Runtime.model primitives) joins later (.jmp j args) outcome := by
  fun_induction Source.Ownership.maskedFields j x c fuel code <;>
    intro masked joins state outcome headroom shape fits execution
  · cases shape
  · rename_i ih
    obtain ⟨rest, restShape, rfl⟩ := Option.map_eq_some_iff.mp shape
    obtain ⟨value, later, read, step, nextExecution⟩ :=
      (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
    have room : CountsFit (headroom + rest.length + 1) state := by
      simpa [Nat.add_assoc, Nat.add_comm 1] using fits
    exact ih restShape (room.increment step) nextExecution
  · rename_i same
    cases shape
    obtain ⟨value, later, read, step, nextExecution⟩ :=
      (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨⟨_, rfl⟩, _⟩ := same
    exact ⟨later, _, fits.decrement (decrementRefinement.decrement step), nextExecution⟩
  · cases shape
  · cases shape

end CertiLean.CompCert.V318.Concrete.Runtime
