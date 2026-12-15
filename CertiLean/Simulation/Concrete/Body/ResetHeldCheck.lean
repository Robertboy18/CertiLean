/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredCheck
import CertiLean.Simulation.Concrete.Heap.ResetHeldSteps

/-!
# The check of the calls and releases before the reuse switch of a reset block

In the body `let y := g m; dec m; jp reusejp z := body; cases f ...` of a `resetjp` join point,
the call `let`s and the releases between the constructor and literal `let`s and the reuse switch
meet `ResetHeldReady` (Simulation/Concrete/Heap/ResetHeldSteps.lean). This module computes them:

* `resetHeldSteps call token flag masked held code`: the call `let`s, boxed scalar `let`s,
  releases, `inc`s of owned locals, field projections of owned locals with their `inc` and unboxed
  scalar literal `let`s at the head of `code`, in any order, from the owned locals `held`, with the
  owned locals after them, the sum of the costs of the calls and of the `inc`s and the rest of
  `code`. A release `dec x` takes
  one copy of `x` out of the owned locals (`consumeOwned [x]`), so the check needs no permutation
  search.
* `resetHeldSteps_sound`: when `call` is `CoveredCallsChecked`, the steps it accepts meet
  `ResetHeldReady` before the rest it returns.

It holds for every direct context, generated function, signatures, call check, token, flag, list
of masked locals, list of owned locals and code.
-/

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

/-- `resetHeldSteps call token flag masked held code`: the call `let`s, boxed scalar `let`s and
releases at the head of `code`, in any order, from the owned locals `held`, with the owned locals
after them, the sum of the costs of the calls and the rest of `code`. A `let` that passes
`boxedScalarLet` and binds none of `held`, `token`, `flag` and `masked` is taken first, costs
nothing and puts its local in front of the owned locals. Otherwise a `let y := f ids` is taken when
the call check `call` accepts it with the borrow flags `flags` and the cost `cost`, `y` is none of
`held`, of `token`, of `flag` and of `masked`, every local of `ids` is in `held`, and `held` holds
one copy of each local of `ids` at an owned parameter (`consumeOwned` of `ownedArguments flags
ids`); `y` is owned in front of the locals that remain. A `dec x` of count `1`, not persistent
and with no known object count, is taken when `held` holds a copy of `x`, which it then loses
(`consumeOwned [x]`). A nonpersistent `inc x n` with `n ≤ 0x10000` of a local `x` of `held` costs
`n` and puts `n` copies of `x` in front of the owned locals. A `let y := oproj[i] m` that the call
check does not take, at an object type, of a local `m` of `held`, followed by a nonpersistent
`inc y n` with `n ≤ 0x10000`, where `y` is none of `held`, of `token`, of `flag` and of `masked`,
costs `n` and puts `n` copies of `y` in front of the owned locals. A `let y := l` of an unboxed
scalar literal (`uint8` to `usize`) that the call check does not take, where `y` is none of
`held`, of `token`, of `flag` and of `masked`, costs nothing and keeps the owned locals. The first
other code ends the steps. The locals are compared by the UTF-8 bytes of their names. -/
def resetHeldSteps
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (token flag : FVarId) (masked : List FVarId) :
    List FVarId → Code .impure → List FVarId × Nat × Code .impure
  | held, .let declaration next =>
      if boxedScalarLet declaration && !(held.elem declaration.fvarId) &&
          token != declaration.fvarId && flag != declaration.fvarId &&
          masked.all (fun other => other != declaration.fvarId) then
        resetHeldSteps call token flag masked (declaration.fvarId :: held) next
      else
        match call declaration next with
        | some (flags, ids, cost) =>
            if !(held.elem declaration.fvarId) && ids.all (fun id => held.elem id) &&
                token != declaration.fvarId && flag != declaration.fvarId &&
                masked.all (fun other => other != declaration.fvarId) then
              match CertiLean.Runtime.consumeOwned
                  (CertiLean.Runtime.ownedArguments flags ids) held with
              | some kept =>
                  let tail :=
                    resetHeldSteps call token flag masked (declaration.fvarId :: kept) next
                  (tail.1, cost + tail.2.1, tail.2.2)
              | none => (held, 0, .let declaration next)
            else (held, 0, .let declaration next)
        | none =>
            match declaration.value, next with
            | .oproj _ holder, .inc objectId count _ persistent rest =>
                if Direct.isObjectType declaration.type && held.elem holder &&
                    !(held.elem declaration.fvarId) && objectId == declaration.fvarId &&
                    !persistent && decide (count ≤ 0x10000) &&
                    token != declaration.fvarId && flag != declaration.fvarId &&
                    masked.all (fun other => other != declaration.fvarId) then
                  let tail := resetHeldSteps call token flag masked
                    (List.replicate count declaration.fvarId ++ held) rest
                  (tail.1, count + tail.2.1, tail.2.2)
                else (held, 0, .let declaration next)
            | .lit literal, after =>
                if isScalarLiteral literal && !(held.elem declaration.fvarId) &&
                    token != declaration.fvarId && flag != declaration.fvarId &&
                    masked.all (fun other => other != declaration.fvarId) then
                  resetHeldSteps call token flag masked held after
                else (held, 0, .let declaration after)
            | _, _ => (held, 0, .let declaration next)
  | held, .inc objectId count check persistent next =>
      if !persistent && decide (count ≤ 0x10000) && held.elem objectId then
        let tail :=
          resetHeldSteps call token flag masked (List.replicate count objectId ++ held) next
        (tail.1, count + tail.2.1, tail.2.2)
      else (held, 0, .inc objectId count check persistent next)
  | held, .dec objectId count check persistent objects next =>
      if count == 1 && !persistent && objects.isNone then
        match CertiLean.Runtime.consumeOwned [objectId] held with
        | some kept => resetHeldSteps call token flag masked kept next
        | none => (held, 0, .dec objectId count check persistent objects next)
      else (held, 0, .dec objectId count check persistent objects next)
  | held, code => (held, 0, code)

/-- `resetHeldSteps` is sound: when the call check `call` is `CoveredCallsChecked`, the code it
accepts meets `ResetHeldReady` before the rest it returns, from the owned locals it starts from to
the owned locals it returns, at the cost it returns, for every direct context, generated function,
signatures, call check, token, flag, list of masked locals, list of owned locals and code. -/
theorem resetHeldSteps_sound {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked directContext caller signatures call)
    {token flag : FVarId} {masked : List FVarId} :
    ∀ {held : List FVarId} {code : Code .impure} {held' : List FVarId} {cost : Nat}
      {rest : Code .impure},
      resetHeldSteps call token flag masked held code = (held', cost, rest) →
        ResetHeldReady certified program runtime directContext caller signatures token flag
          masked rest held code held' cost
  | held, .let declaration next, held', cost, rest, found => by
      have nameFresh : ∀ {other : FVarId}, (other != declaration.fvarId) = true →
          other.name ≠ declaration.fvarId.name := by
        intro other differs same
        have same : other = declaration.fvarId := congrArg FVarId.mk same
        subst same
        simp at differs
      have freshOf : (!(held.elem declaration.fvarId)) = true →
          ∀ other ∈ held, other.name ≠ declaration.fvarId.name := by
        intro notHeld other member same
        have same : other = declaration.fvarId := congrArg FVarId.mk same
        subst same
        simp at notHeld
        exact notHeld member
      unfold resetHeldSteps at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true, List.all_eq_true] at checks
        obtain ⟨⟨⟨⟨scalar, notHeld⟩, tokenOther⟩, flagOther⟩, maskedOther⟩ := checks
        obtain ⟨⟨_, valueShape, fit⟩, objectType⟩ := boxedScalarLet_sound scalar
        exact .boxedScalar valueShape fit objectType (freshOf notHeld) (nameFresh tokenOther)
          (nameFresh flagOther) (fun other member => nameFresh (maskedOther other member))
          (resetHeldSteps_sound calls found)
      · split at found
        · rename_i flags ids callCost accepted
          split at found
          · rename_i checks
            simp only [Bool.and_eq_true, List.all_eq_true] at checks
            obtain ⟨⟨⟨⟨notHeld, allHeld⟩, tokenOther⟩, flagOther⟩, maskedOther⟩ := checks
            split at found
            · rename_i kept consumed
              generalize tailEq :
                resetHeldSteps call token flag masked (declaration.fvarId :: kept) next = tail
                at found
              obtain ⟨tailHeld, tailCost, tailRest⟩ := tail
              simp only [Prod.mk.injEq] at found
              obtain ⟨rfl, rfl, rfl⟩ := found
              have restReady := resetHeldSteps_sound calls tailEq
              obtain ⟨callLet, signature, notTail, signature_eq, arguments_eq, parameterTypes,
                resultTyped, flags_eq, signatureCost, resultBoxed⟩ := calls accepted
              subst signatureCost
              have reorder := CertiLean.Runtime.consumeOwned_perm consumed
              have fresh := freshOf notHeld
              exact .call callLet signature_eq arguments_eq parameterTypes resultTyped
                (congrArg (fun flags => CertiLean.Runtime.ownedArguments flags ids) flags_eq)
                (fun id member => List.elem_iff.mp (allHeld id member)) reorder
                (fun other member =>
                  fresh other (reorder.symm.subset (List.mem_append_right _ member)))
                resultBoxed notTail (nameFresh tokenOther) (nameFresh flagOther)
                (fun other member => nameFresh (maskedOther other member)) restReady
            · simp only [Prod.mk.injEq] at found
              obtain ⟨rfl, rfl, rfl⟩ := found
              exact .done
          · simp only [Prod.mk.injEq] at found
            obtain ⟨rfl, rfl, rfl⟩ := found
            exact .done
        · split at found
          · split at found
            · rename_i checks
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
                Bool.not_eq_true'] at checks
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨objectType, holderHeld⟩, notHeld⟩, sameId⟩, notPersistent⟩, small⟩,
                tokenOther⟩, flagOther⟩, maskedOther⟩ := checks
              subst sameId
              subst notPersistent
              simp only [Prod.mk.injEq] at found
              obtain ⟨rfl, rfl, rfl⟩ := found
              exact .projectionInc (by assumption) objectType (List.elem_iff.mp holderHeld)
                (freshOf (by simpa using notHeld)) (nameFresh tokenOther) (nameFresh flagOther)
                (fun other member => nameFresh (maskedOther other member)) small
                (resetHeldSteps_sound calls rfl)
            · simp only [Prod.mk.injEq] at found
              obtain ⟨rfl, rfl, rfl⟩ := found
              exact .done
          · split at found
            · rename_i checks
              simp only [Bool.and_eq_true, List.all_eq_true] at checks
              obtain ⟨⟨⟨⟨scalar, notHeld⟩, tokenOther⟩, flagOther⟩, maskedOther⟩ := checks
              exact .scalarLiteral (by assumption) (isScalarLiteral_sound scalar)
                (freshOf notHeld) (nameFresh tokenOther) (nameFresh flagOther)
                (fun other member => nameFresh (maskedOther other member))
                (resetHeldSteps_sound calls found)
            · simp only [Prod.mk.injEq] at found
              obtain ⟨rfl, rfl, rfl⟩ := found
              exact .done
          · simp only [Prod.mk.injEq] at found
            obtain ⟨rfl, rfl, rfl⟩ := found
            exact .done
  | held, .inc objectId count check persistent next, held', cost, rest, found => by
      unfold resetHeldSteps at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checks
        obtain ⟨⟨notPersistent, small⟩, member⟩ := checks
        subst notPersistent
        simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact .inc (List.elem_iff.mp member) small (resetHeldSteps_sound calls rfl)
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact .done
  | held, .dec objectId count check persistent objects next, held', cost, rest, found => by
      unfold resetHeldSteps at found
      split at found
      · rename_i shape
        simp only [Bool.and_eq_true] at shape
        obtain ⟨⟨countOne, notPersistent⟩, noObjects⟩ := shape
        obtain rfl : count = 1 := by simpa using countOne
        obtain rfl : persistent = false := by simpa using notPersistent
        obtain rfl : objects = none := by simpa using noObjects
        split at found
        · rename_i kept consumed
          exact .dec (CertiLean.Runtime.consumeOwned_perm consumed)
            (resetHeldSteps_sound calls found)
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl⟩ := found
          exact .done
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact .done
  | _, .fun .., _, _, _, found
  | _, .jp .., _, _, _, found
  | _, .jmp .., _, _, _, found
  | _, .cases .., _, _, _, found
  | _, .return .., _, _, _, found
  | _, .unreach .., _, _, _, found
  | _, .oset .., _, _, _, found
  | _, .uset .., _, _, _, found
  | _, .sset .., _, _, _, found
  | _, .setTag .., _, _, _, found
  | _, .del .., _, _, _, found => by
      simp only [resetHeldSteps, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      exact .done

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
