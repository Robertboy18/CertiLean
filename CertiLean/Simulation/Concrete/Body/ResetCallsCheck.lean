/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Check
public import CertiLean.Simulation.Concrete.Heap.Covered.ResetCalls

/-!
# The check of the call `let`s before the reuse switch of a reset block

In the body `let y := g x; jp reusejp z := body; cases f ...` of a `resetjp` join point, the call
`let`s between the constructor and literal `let`s and the reuse switch meet `ResetCallsReady`
(Simulation/Concrete/Heap/Covered/ResetCalls.lean). This module computes them:

* `resetCallLets call held code`: the call `let`s at the head of `code` that the call check `call`
  accepts on the owned locals `held`, the owned locals after them, the sum of their costs and the
  rest of `code`. The owned locals after a call are computed by `consumeOwned`, so the check needs
  no permutation search.
* `resetCallLets_sound`: when `call` is `CoveredCallsChecked`, the `let`s it returns meet
  `ResetCallsReady` and `code` is those `let`s followed by the rest.
* `resetBodyLets call held code`: the call `let`s and boxed scalar `let`s at the head of `code`,
  in any order (`resetCallStep` takes one call `let`).
* `resetBodyLets_sound`: when `call` is `CoveredCallsChecked`, the `let`s it returns meet
  `ResetBodyReady` and `code` is those `let`s followed by the rest.

It holds for every direct context, generated function, signatures, call check, list of owned
locals and code.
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

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `resetCallLets call held code`: the call `let`s at the head of `code`, from the owned locals
`held`, with the owned locals after them, the sum of their costs and the rest of `code`. A
`let y := f ids` is taken when the call check `call` accepts it with the borrow flags `flags` and
the cost `cost`, `y` is none of `held`, every local of `ids` is in `held`, and `held` holds one
copy of each local of `ids` at an owned parameter (`consumeOwned` of
`ownedArguments flags ids`); `y` is owned in front of the locals that remain. The first other code
ends the list. The locals are compared by the UTF-8 bytes of their names. -/
def resetCallLets
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) :
    List FVarId → Code .impure → List (LetDecl .impure) × List FVarId × Nat × Code .impure
  | held, .let declaration next =>
      match call declaration next with
      | some (flags, ids, cost) =>
          if !(held.elem declaration.fvarId) && ids.all (fun id => held.elem id) then
            match CertiLean.Runtime.consumeOwned
                (CertiLean.Runtime.ownedArguments flags ids) held with
            | some kept =>
                let tail := resetCallLets call (declaration.fvarId :: kept) next
                (declaration :: tail.1, tail.2.1, cost + tail.2.2.1, tail.2.2.2)
            | none => ([], held, 0, .let declaration next)
          else ([], held, 0, .let declaration next)
      | none => ([], held, 0, .let declaration next)
  | held, code => ([], held, 0, code)

/-- `resetCallLets` is sound: when the call check `call` is `CoveredCallsChecked`, the `let`s it
returns meet `ResetCallsReady` from the owned locals it starts from to the owned locals it returns,
at the cost it returns, and `code` is those `let`s followed by the rest it returns, for every
direct context, generated function, signatures, call check, list of owned locals and code. -/
theorem resetCallLets_sound {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked directContext caller signatures call) :
    ∀ {held : List FVarId} {code : Code .impure} {lets : List (LetDecl .impure)}
      {held' : List FVarId} {cost : Nat} {rest : Code .impure},
      resetCallLets call held code = (lets, held', cost, rest) →
        ResetCallsReady certified program runtime directContext caller signatures held lets
            held' cost ∧
          code = lets.foldr (fun declaration code => .let declaration code) rest
  | held, .let declaration next, lets, held', cost, rest, found => by
      unfold resetCallLets at found
      split at found
      · rename_i flags ids callCost accepted
        split at found
        · rename_i checks
          simp only [Bool.and_eq_true, List.all_eq_true] at checks
          obtain ⟨notHeld, allHeld⟩ := checks
          split at found
          · rename_i kept consumed
            generalize tailEq : resetCallLets call (declaration.fvarId :: kept) next =
              tail at found
            obtain ⟨tailLets, tailHeld, tailCost, tailRest⟩ := tail
            simp only [Prod.mk.injEq] at found
            obtain ⟨rfl, rfl, rfl, rfl⟩ := found
            obtain ⟨chain, code_eq⟩ := resetCallLets_sound calls tailEq
            obtain ⟨callLet, signature, _notTail, signature_eq, arguments_eq, parameterTypes,
              resultTyped, flags_eq, signatureCost, resultBoxed⟩ := calls accepted
            subst signatureCost
            have reorder := CertiLean.Runtime.consumeOwned_perm consumed
            have fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name := by
              intro other member same
              have same : other = declaration.fvarId := congrArg FVarId.mk same
              subst same
              simp at notHeld
              exact notHeld member
            refine ⟨.call callLet signature_eq arguments_eq parameterTypes resultTyped
              (congrArg (fun flags => CertiLean.Runtime.ownedArguments flags ids) flags_eq)
              (fun id member => List.elem_iff.mp (allHeld id member)) reorder
              (fun other member =>
                fresh other (reorder.symm.subset (List.mem_append_right _ member)))
              resultBoxed chain, ?_⟩
            rw [List.foldr_cons, ← code_eq]
          · simp only [Prod.mk.injEq] at found
            obtain ⟨rfl, rfl, rfl, rfl⟩ := found
            exact ⟨.nil, rfl⟩
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl⟩ := found
          exact ⟨.nil, rfl⟩
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl, rfl⟩ := found
        exact ⟨.nil, rfl⟩
  | _, .fun .., _, _, _, _, found
  | _, .jp .., _, _, _, _, found
  | _, .jmp .., _, _, _, _, found
  | _, .cases .., _, _, _, _, found
  | _, .return .., _, _, _, _, found
  | _, .unreach .., _, _, _, _, found
  | _, .oset .., _, _, _, _, found
  | _, .uset .., _, _, _, _, found
  | _, .sset .., _, _, _, _, found
  | _, .setTag .., _, _, _, _, found
  | _, .inc .., _, _, _, _, found
  | _, .dec .., _, _, _, _, found
  | _, .del .., _, _, _, _, found => by
      simp only [resetCallLets, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl, rfl⟩ := found
      exact ⟨.nil, rfl⟩

/-- `resetCallStep call held declaration next`: when the call check `call` accepts
`let y := f ids` (`declaration`, before `next`) with the borrow flags `flags` and the cost `cost`,
`y` is none of `held`, every local of `ids` is in `held`, and `held` holds one copy of each local
of `ids` at an owned parameter, the owned locals that remain after the call (`consumeOwned` of
`ownedArguments flags ids`) and `cost`; otherwise `none`. -/
def resetCallStep
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (held : List FVarId) (declaration : LetDecl .impure) (next : Code .impure) :
    Option (List FVarId × Nat) :=
  match call declaration next with
  | some (flags, ids, cost) =>
      if !(held.elem declaration.fvarId) && ids.all (fun id => held.elem id) then
        match CertiLean.Runtime.consumeOwned
            (CertiLean.Runtime.ownedArguments flags ids) held with
        | some kept => some (kept, cost)
        | none => none
      else none
  | none => none

/-- A call `let` that `resetCallStep` takes, when the call check `call` is
`CoveredCallsChecked`, starts a `ResetBodyReady` chain from the owned locals `held` before every
chain from the owned locals it returns with the result in front, at its cost plus the chain's,
for every direct context, generated function, signatures, call check, owned locals, `let` and
chain. -/
theorem resetCallStep_sound {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked directContext caller signatures call)
    {held kept : List FVarId} {declaration : LetDecl .impure} {next : Code .impure} {cost : Nat}
    (stepped : resetCallStep call held declaration next = some (kept, cost))
    {lets : List (LetDecl .impure)} {held' : List FVarId} {restCost : Nat}
    (rest :
      ResetBodyReady certified program runtime directContext caller signatures
        (declaration.fvarId :: kept) lets held' restCost) :
    ResetBodyReady certified program runtime directContext caller signatures held
      (declaration :: lets) held' (cost + restCost) := by
  unfold resetCallStep at stepped
  split at stepped
  · rename_i flags ids callCost accepted
    split at stepped
    · rename_i checks
      simp only [Bool.and_eq_true, List.all_eq_true] at checks
      obtain ⟨notHeld, allHeld⟩ := checks
      split at stepped
      · rename_i remaining consumed
        simp only [Option.some.injEq, Prod.mk.injEq] at stepped
        obtain ⟨rfl, rfl⟩ := stepped
        obtain ⟨callLet, signature, _notTail, signature_eq, arguments_eq, parameterTypes,
          resultTyped, flags_eq, signatureCost, resultBoxed⟩ := calls accepted
        subst signatureCost
        have reorder := CertiLean.Runtime.consumeOwned_perm consumed
        have fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name := by
          intro other member same
          have same : other = declaration.fvarId := congrArg FVarId.mk same
          subst same
          simp at notHeld
          exact notHeld member
        exact .call callLet signature_eq arguments_eq parameterTypes resultTyped
          (congrArg (fun flags => CertiLean.Runtime.ownedArguments flags ids) flags_eq)
          (fun id member => List.elem_iff.mp (allHeld id member)) reorder
          (fun other member =>
            fresh other (reorder.symm.subset (List.mem_append_right _ member)))
          resultBoxed rest
      · cases stepped
    · cases stepped
  · cases stepped

/-- `resetBodyLets call held code`: the call `let`s and boxed scalar `let`s at the head of
`code`, in any order, from the owned locals `held`, with the owned locals after them, the sum of
the costs of the calls and the rest of `code`. A `let` that passes `boxedScalarLet` and binds none
of the owned locals is taken first, costs nothing and puts its local in front of them; otherwise a
call `let` is taken when `resetCallStep` accepts it. The first other code ends the list. -/
def resetBodyLets
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) :
    List FVarId → Code .impure → List (LetDecl .impure) × List FVarId × Nat × Code .impure
  | held, .let declaration next =>
      if boxedScalarLet declaration && !(held.elem declaration.fvarId) then
        let tail := resetBodyLets call (declaration.fvarId :: held) next
        (declaration :: tail.1, tail.2.1, tail.2.2.1, tail.2.2.2)
      else
        match resetCallStep call held declaration next with
        | some (kept, cost) =>
            let tail := resetBodyLets call (declaration.fvarId :: kept) next
            (declaration :: tail.1, tail.2.1, cost + tail.2.2.1, tail.2.2.2)
        | none => ([], held, 0, .let declaration next)
  | held, code => ([], held, 0, code)

/-- `resetBodyLets` is sound: when the call check `call` is `CoveredCallsChecked`, the `let`s it
returns meet `ResetBodyReady` from the owned locals it starts from to the owned locals it returns,
at the cost it returns, and `code` is those `let`s followed by the rest it returns, for every
direct context, generated function, signatures, call check, list of owned locals and code. -/
theorem resetBodyLets_sound {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked directContext caller signatures call) :
    ∀ {held : List FVarId} {code : Code .impure} {lets : List (LetDecl .impure)}
      {held' : List FVarId} {cost : Nat} {rest : Code .impure},
      resetBodyLets call held code = (lets, held', cost, rest) →
        ResetBodyReady certified program runtime directContext caller signatures held lets
            held' cost ∧
          code = lets.foldr (fun declaration code => .let declaration code) rest
  | held, .let declaration next, lets, held', cost, rest, found => by
      unfold resetBodyLets at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true] at checks
        obtain ⟨scalar, notHeld⟩ := checks
        generalize tailEq : resetBodyLets call (declaration.fvarId :: held) next = tail at found
        obtain ⟨tailLets, tailHeld, tailCost, tailRest⟩ := tail
        simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl, rfl⟩ := found
        obtain ⟨chain, code_eq⟩ := resetBodyLets_sound calls tailEq
        obtain ⟨⟨index, valueShape, fit⟩, objectType⟩ := boxedScalarLet_sound scalar
        have fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name := by
          intro other member same
          have same : other = declaration.fvarId := congrArg FVarId.mk same
          subst same
          simp at notHeld
          exact notHeld member
        refine ⟨.boxedScalar valueShape fit objectType fresh chain, ?_⟩
        rw [List.foldr_cons, ← code_eq]
      · split at found
        · rename_i kept callCost stepped
          generalize tailEq : resetBodyLets call (declaration.fvarId :: kept) next = tail at found
          obtain ⟨tailLets, tailHeld, tailCost, tailRest⟩ := tail
          simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl⟩ := found
          obtain ⟨chain, code_eq⟩ := resetBodyLets_sound calls tailEq
          refine ⟨resetCallStep_sound calls stepped chain, ?_⟩
          rw [List.foldr_cons, ← code_eq]
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl⟩ := found
          exact ⟨.nil, rfl⟩
  | _, .fun .., _, _, _, _, found
  | _, .jp .., _, _, _, _, found
  | _, .jmp .., _, _, _, _, found
  | _, .cases .., _, _, _, _, found
  | _, .return .., _, _, _, _, found
  | _, .unreach .., _, _, _, _, found
  | _, .oset .., _, _, _, _, found
  | _, .uset .., _, _, _, _, found
  | _, .sset .., _, _, _, _, found
  | _, .setTag .., _, _, _, _, found
  | _, .inc .., _, _, _, _, found
  | _, .dec .., _, _, _, _, found
  | _, .del .., _, _, _, _, found => by
      simp only [resetBodyLets, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl, rfl⟩ := found
      exact ⟨.nil, rfl⟩

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
