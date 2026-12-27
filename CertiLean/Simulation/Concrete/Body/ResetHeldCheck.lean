/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Check
public import CertiLean.Simulation.Concrete.Cases.Check
public import CertiLean.Simulation.Concrete.Heap.Reset.HeldSteps

/-!
# The check of the calls and releases before the reuse switch of a reset block

In the body `let y := g m; dec m; jp reusejp z := body; cases f ...` of a `resetjp` join point,
the call `let`s and the releases between the constructor and literal `let`s and the reuse switch
meet `ResetHeldReady` (Simulation/Concrete/Heap/Reset/HeldSteps.lean). This module computes them:

* `resetHeldSteps context call token flag masked known held code`: the call `let`s, boxed scalar
  `let`s, releases, `inc`s of owned locals, field projections of owned locals with their `inc`,
  unboxed scalar literal `let`s, scalar sets and machine-word sets into owned locals known to read
  counted objects (`known`) and constructor `let`s of owned locals at the head of `code`, in any
  order, from the owned locals `held`, with the owned locals after them, the sum of the costs of the
  calls and of the `inc`s and the rest of `code`. A release `dec x` takes one copy of `x` out of the
  owned locals (`consumeOwned [x]`), and so does a constructor `let` of its arguments, so the check
  needs no permutation search.
* `resetHeldSteps_sound`: when `call` is `CoveredCallsChecked`, the steps it accepts meet
  `ResetHeldReady` before the rest it returns.

It holds for every direct context, generated function, signatures, call check, token, flag, list
of masked locals, list of owned locals and code.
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
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context}

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `resetHeldStepsAt naturals boxes context call token flag masked known held code`: the call
`let`s, boxed scalar `let`s and releases at the head of `code`, in any order, from the owned locals
`held` and the locals `known` that read counted objects, with the owned locals after them, the sum
of the costs of the calls and the rest of `code`. A `let` that passes `boxedScalarLet` and binds
none of `held`, `token`, `flag` and `masked` is taken first, costs nothing and puts its local in
front of the owned locals. Otherwise a `let y := f ids` is taken when the call check `call` accepts
it with the borrow flags `flags` and the cost `cost`, `y` is none of `held`, of `token`, of `flag`
and of `masked`, every local of `ids` is in `held`, and `held` holds one copy of each local of `ids`
at an owned parameter (`consumeOwned` of `ownedArguments flags ids`); `y` is owned in front of the
locals that remain. A `dec x` of count `1`, not persistent and with no known object count, is taken
when `held` holds a copy of `x`, which it then loses (`consumeOwned [x]`). A nonpersistent `inc x n`
with `n ≤ 0x10000` of a local `x` of `held` costs `n` and puts `n` copies of `x` in front of the
owned locals. A `let y := oproj[i] m` that the call check does not take, at an object type, of a
local `m` of `held`, followed by a nonpersistent `inc y n` with `n ≤ 0x10000`, where `y` is none of
`held`, of `token`, of `flag` and of `masked`, costs `n` and puts `n` copies of `y` in front of the
owned locals. A `let y := l` of an unboxed scalar literal (`uint8` to `usize`) that the call check
does not take, where `y` is none of `held`, of `token`, of `flag` and of `masked`, costs nothing and
keeps the owned locals. A scalar set `sset x[n, offset] : type := y` into a local `x` of `held` and
of `known`, at a byte offset that fits in 32 bits and is aligned for `type`, costs nothing and keeps
the owned locals; so does a machine-word set `uset x[n] := y` into a local `x` of `held` and of
`known` at an index that fits in 32 bits. A `let y := ctor info xs` that the call check does not
take, with a runtime field, whose arguments `xs` are locals of object type in `context`
(`objectArguments`) of which `held` holds one copy each (`consumeOwned`), where `y` is none of the
locals that remain, of `token`, of `flag` and of `masked`, costs nothing and puts `y` in front of
the locals that remain. At `naturals = true`, a `let y := n` of a `Nat` literal below `UInt32.size`
at an object type that the call check does not take, where `y` is none of `held`, of `token`, of
`flag` and of `masked`, costs nothing and puts `y` in front of the owned locals. At `boxes = true`,
a `let y := box x` at a type of `taggedBoxType?` (`UInt8`, `UInt16`, `UInt32`) that the call check
does not take, where `y` is none of `held`, of `token`, of `flag` and of `masked`, costs nothing and
puts `y` in front of the owned locals. Scalar literals and sets keep `known`; every other step
empties it. The first other code ends the steps. The locals are compared by the UTF-8 bytes of their
names. -/
def resetHeldStepsAt (naturals boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (token flag : FVarId) (masked : List FVarId) :
    List FVarId → List FVarId → Code .impure → List FVarId × Nat × Code .impure
  | known, held, .let declaration next =>
      if boxedScalarLet declaration && !(held.elem declaration.fvarId) &&
          token != declaration.fvarId && flag != declaration.fvarId &&
          masked.all (fun other => other != declaration.fvarId) then
        resetHeldStepsAt naturals boxes context call token flag masked []
          (declaration.fvarId :: held) next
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
                    resetHeldStepsAt naturals boxes context call token flag masked []
                      (declaration.fvarId :: kept) next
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
                  let tail := resetHeldStepsAt naturals boxes context call token flag masked []
                    (List.replicate count declaration.fvarId ++ held) rest
                  (tail.1, count + tail.2.1, tail.2.2)
                else (held, 0, .let declaration next)
            | .lit literal, after =>
                if isScalarLiteral literal && !(held.elem declaration.fvarId) &&
                    token != declaration.fvarId && flag != declaration.fvarId &&
                    masked.all (fun other => other != declaration.fvarId) then
                  resetHeldStepsAt naturals boxes context call token flag masked known held after
                else
                  match literal with
                  | .nat value =>
                      if naturals && decide (value < UInt32.size) &&
                          Direct.isObjectType declaration.type &&
                          !(held.elem declaration.fvarId) &&
                          token != declaration.fvarId && flag != declaration.fvarId &&
                          masked.all (fun other => other != declaration.fvarId) then
                        resetHeldStepsAt naturals boxes context call token flag masked []
                          (declaration.fvarId :: held) after
                      else (held, 0, .let declaration after)
                  | _ => (held, 0, .let declaration after)
            | .ctor info arguments, after =>
                match objectArguments context arguments.toList with
                | some consumed =>
                    match CertiLean.Runtime.consumeOwned consumed held with
                    | some kept =>
                        if decide (¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) &&
                            !(kept.elem declaration.fvarId) &&
                            token != declaration.fvarId && flag != declaration.fvarId &&
                            masked.all (fun other => other != declaration.fvarId) then
                          resetHeldStepsAt naturals boxes context call token flag masked []
                            (declaration.fvarId :: kept) after
                        else (held, 0, .let declaration after)
                    | none => (held, 0, .let declaration after)
                | none => (held, 0, .let declaration after)
            | .box type _, after =>
                if boxes && taggedBoxType? type && !(held.elem declaration.fvarId) &&
                    token != declaration.fvarId && flag != declaration.fvarId &&
                    masked.all (fun other => other != declaration.fvarId) then
                  resetHeldStepsAt naturals boxes context call token flag masked []
                    (declaration.fvarId :: held) after
                else (held, 0, .let declaration after)
            | _, _ => (held, 0, .let declaration next)
  | _, held, .inc objectId count check persistent next =>
      if !persistent && decide (count ≤ 0x10000) && held.elem objectId then
        let tail :=
          resetHeldStepsAt naturals boxes context call token flag masked []
            (List.replicate count objectId ++ held) next
        (tail.1, count + tail.2.1, tail.2.2)
      else (held, 0, .inc objectId count check persistent next)
  | _, held, .dec objectId count check persistent objects next =>
      if count == 1 && !persistent && objects.isNone then
        match CertiLean.Runtime.consumeOwned [objectId] held with
        | some kept => resetHeldStepsAt naturals boxes context call token flag masked [] kept next
        | none => (held, 0, .dec objectId count check persistent objects next)
      else (held, 0, .dec objectId count check persistent objects next)
  | known, held, .sset objectId wordIndex offset valueId type next =>
      if held.elem objectId && known.elem objectId &&
          decide (8 * wordIndex + offset < UInt32.size) &&
          decide (Int.ofNat (8 + 8 * wordIndex + offset) %
            ScalarSetRuntimeLayer.storeAlignment type = 0) then
        resetHeldStepsAt naturals boxes context call token flag masked known held next
      else (held, 0, .sset objectId wordIndex offset valueId type next)
  | known, held, .uset objectId index valueId next =>
      if held.elem objectId && known.elem objectId && decide (index < UInt32.size) then
        resetHeldStepsAt naturals boxes context call token flag masked known held next
      else (held, 0, .uset objectId index valueId next)
  | _, held, code => (held, 0, code)

/-- `resetHeldStepsWith naturals context call token flag masked known held code`:
`resetHeldStepsAt` at `boxes = false`, which takes no box. -/
def resetHeldStepsWith (naturals : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (token flag : FVarId) (masked : List FVarId) :
    List FVarId → List FVarId → Code .impure → List FVarId × Nat × Code .impure :=
  resetHeldStepsAt naturals false context call token flag masked

/-- `resetHeldSteps context call token flag masked known held code`: `resetHeldStepsWith` at
`naturals = false`, which takes no `Nat` literal `let`. -/
def resetHeldSteps (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (token flag : FVarId) (masked : List FVarId) :
    List FVarId → List FVarId → Code .impure → List FVarId × Nat × Code .impure :=
  resetHeldStepsWith false context call token flag masked

/-- `resetHeldStepsAt naturals boxes` is sound, under the literal runtime header when
`naturals = true` and the facts of the runtime, its header and `primitives` that a tagged box
needs (`TaggedBoxFacts`) when `boxes = true`: when the call check `call` is `CoveredCallsChecked`,
the code it accepts meets `ResetHeldReady` before the rest it returns, from the owned locals it
starts from to the owned locals it returns, at the cost it returns, for every direct context,
primitives, generated function, signatures, call check, token, flag, list of masked locals, list of
locals known counted, list of owned locals and code. -/
theorem resetHeldStepsAt_sound {naturals boxes : Bool} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (header :
      naturals = true →
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    (calls : CoveredCallsChecked directContext caller signatures call)
    {token flag : FVarId} {masked : List FVarId} :
    ∀ {known held : List FVarId} {code : Code .impure} {held' : List FVarId} {cost : Nat}
      {rest : Code .impure},
      resetHeldStepsAt naturals boxes directContext call token flag masked known held code =
          (held', cost, rest) →
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked rest known held code held' cost
  | known, held, .let declaration next, held', cost, rest, found => by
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
      unfold resetHeldStepsAt at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true, List.all_eq_true] at checks
        obtain ⟨⟨⟨⟨scalar, notHeld⟩, tokenOther⟩, flagOther⟩, maskedOther⟩ := checks
        obtain ⟨⟨_, valueShape, fit⟩, objectType⟩ := boxedScalarLet_sound scalar
        exact .boxedScalar valueShape fit objectType (freshOf notHeld) (nameFresh tokenOther)
          (nameFresh flagOther) (fun other member => nameFresh (maskedOther other member))
          (resetHeldStepsAt_sound header boxFacts calls found)
      · split at found
        · rename_i flags ids callCost accepted
          split at found
          · rename_i checks
            simp only [Bool.and_eq_true, List.all_eq_true] at checks
            obtain ⟨⟨⟨⟨notHeld, allHeld⟩, tokenOther⟩, flagOther⟩, maskedOther⟩ := checks
            split at found
            · rename_i kept consumed
              generalize tailEq :
                resetHeldStepsAt naturals boxes directContext call token flag masked []
                  (declaration.fvarId :: kept) next = tail
                at found
              obtain ⟨tailHeld, tailCost, tailRest⟩ := tail
              simp only [Prod.mk.injEq] at found
              obtain ⟨rfl, rfl, rfl⟩ := found
              have restReady := resetHeldStepsAt_sound header boxFacts calls tailEq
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
                (resetHeldStepsAt_sound header boxFacts calls rfl)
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
                (resetHeldStepsAt_sound header boxFacts calls found)
            · split at found
              · split at found
                · rename_i checks
                  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checks
                  obtain ⟨⟨⟨⟨⟨⟨on, range⟩, objectType⟩, notHeld⟩, tokenOther⟩, flagOther⟩,
                    maskedOther⟩ := checks
                  exact .natural (by assumption) range objectType (header on) (freshOf notHeld)
                    (nameFresh tokenOther) (nameFresh flagOther)
                    (fun other member => nameFresh (maskedOther other member))
                    (resetHeldStepsAt_sound header boxFacts calls found)
                · simp only [Prod.mk.injEq] at found
                  obtain ⟨rfl, rfl, rfl⟩ := found
                  exact .done
              · simp only [Prod.mk.injEq] at found
                obtain ⟨rfl, rfl, rfl⟩ := found
                exact .done
          · rename_i info arguments _ _
            split at found
            · rename_i consumed objects
              split at found
              · rename_i kept taken
                split at found
                · rename_i checks
                  simp only [Bool.and_eq_true, List.all_eq_true] at checks
                  obtain ⟨⟨⟨⟨reference, notKept⟩, tokenOther⟩, flagOther⟩, maskedOther⟩ := checks
                  obtain ⟨arguments_eq, objectTypes⟩ := objectArguments_sound objects
                  have nonzero : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) := by
                    simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
                  exact .constructor (by assumption) arguments_eq nonzero objectTypes
                    (CertiLean.Runtime.consumeOwned_perm taken)
                    (fun other member same => by
                      have same : other = declaration.fvarId := congrArg FVarId.mk same
                      subst same
                      simp at notKept
                      exact notKept member)
                    (nameFresh tokenOther) (nameFresh flagOther)
                    (fun other member => nameFresh (maskedOther other member))
                    (resetHeldStepsAt_sound header boxFacts calls found)
                · simp only [Prod.mk.injEq] at found
                  obtain ⟨rfl, rfl, rfl⟩ := found
                  exact .done
              · simp only [Prod.mk.injEq] at found
                obtain ⟨rfl, rfl, rfl⟩ := found
                exact .done
            · simp only [Prod.mk.injEq] at found
              obtain ⟨rfl, rfl, rfl⟩ := found
              exact .done
          · split at found
            · rename_i checks
              simp only [Bool.and_eq_true, List.all_eq_true] at checks
              obtain ⟨⟨⟨⟨⟨on, tagged⟩, notHeld⟩, tokenOther⟩, flagOther⟩, maskedOther⟩ := checks
              exact .taggedBox (boxFacts on) (by assumption) tagged (freshOf notHeld)
                (nameFresh tokenOther) (nameFresh flagOther)
                (fun other member => nameFresh (maskedOther other member))
                (resetHeldStepsAt_sound header boxFacts calls found)
            · simp only [Prod.mk.injEq] at found
              obtain ⟨rfl, rfl, rfl⟩ := found
              exact .done
          · simp only [Prod.mk.injEq] at found
            obtain ⟨rfl, rfl, rfl⟩ := found
            exact .done
  | _, held, .inc objectId count check persistent next, held', cost, rest, found => by
      unfold resetHeldStepsAt at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checks
        obtain ⟨⟨notPersistent, small⟩, member⟩ := checks
        subst notPersistent
        simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact .inc (List.elem_iff.mp member) small
          (resetHeldStepsAt_sound header boxFacts calls rfl)
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact .done
  | _, held, .dec objectId count check persistent objects next, held', cost, rest, found => by
      unfold resetHeldStepsAt at found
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
            (resetHeldStepsAt_sound header boxFacts calls found)
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl⟩ := found
          exact .done
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact .done
  | _, held, .sset objectId wordIndex offset valueId type next, held', cost, rest, found => by
      unfold resetHeldStepsAt at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
        obtain ⟨⟨⟨member, counted⟩, offsetFit⟩, aligned⟩ := checks
        exact .scalarSet (List.elem_iff.mp member) (List.elem_iff.mp counted) offsetFit aligned
          (resetHeldStepsAt_sound header boxFacts calls found)
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact .done
  | _, held, .uset objectId index valueId next, held', cost, rest, found => by
      unfold resetHeldStepsAt at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
        obtain ⟨⟨member, counted⟩, indexFit⟩ := checks
        exact .usizeSet (List.elem_iff.mp member) (List.elem_iff.mp counted) indexFit
          (resetHeldStepsAt_sound header boxFacts calls found)
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact .done
  | _, _, .fun .., _, _, _, found
  | _, _, .jp .., _, _, _, found
  | _, _, .jmp .., _, _, _, found
  | _, _, .cases .., _, _, _, found
  | _, _, .return .., _, _, _, found
  | _, _, .unreach .., _, _, _, found
  | _, _, .oset .., _, _, _, found
  | _, _, .setTag .., _, _, _, found
  | _, _, .del .., _, _, _, found => by
      simp only [resetHeldStepsAt, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      exact .done

/-- `resetHeldStepsWith naturals` is sound, under the literal runtime header when
`naturals = true`: `resetHeldStepsAt_sound` at `boxes = false`, for every direct context,
primitives, generated function, signatures, call check, token, flag, list of masked locals, list
of locals known counted, list of owned locals and code. -/
theorem resetHeldStepsWith_sound {naturals : Bool} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (header :
      naturals = true →
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (calls : CoveredCallsChecked directContext caller signatures call)
    {token flag : FVarId} {masked : List FVarId} {known held : List FVarId} {code : Code .impure}
    {held' : List FVarId} {cost : Nat} {rest : Code .impure}
    (found :
      resetHeldStepsWith naturals directContext call token flag masked known held code =
        (held', cost, rest)) :
    ResetHeldReady certified program runtime primitives directContext caller signatures token
      flag masked rest known held code held' cost :=
  resetHeldStepsAt_sound (boxes := false) header nofun calls found

/-- `resetHeldSteps` is sound: when the call check `call` is `CoveredCallsChecked`, the code it
accepts meets `ResetHeldReady` before the rest it returns, from the owned locals it starts from to
the owned locals it returns, at the cost it returns, for every direct context, generated function,
signatures, call check, token, flag, list of masked locals, list of owned locals and code. -/
theorem resetHeldSteps_sound {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked directContext caller signatures call)
    {token flag : FVarId} {masked : List FVarId} :
    ∀ {known held : List FVarId} {code : Code .impure} {held' : List FVarId} {cost : Nat}
      {rest : Code .impure},
      resetHeldSteps directContext call token flag masked known held code = (held', cost, rest) →
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked rest known held code held' cost :=
  fun found => resetHeldStepsWith_sound (naturals := false) nofun calls found

/-- Inspect the linear prefix at each node; only a reuse join, deletion of this token, or a byte
decision may follow. The leaf checks receive the actual remaining locals and budget. -/
def checkResetDecision (boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (token flag : FVarId) (masked : List FVarId)
    (reuse covered : List FVarId → Nat → Code .impure → Bool) :
    Nat → List FVarId → List FVarId → Nat → Code .impure → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, known, held, budget, code =>
    let (live, cost, tail) := resetHeldStepsAt false boxes context call token flag
      (masked ++ [token, flag]) known held code
    if cost ≤ budget then
      let remaining := budget - cost
      match tail with
      | .jp .. => reuse live remaining tail
      | .del victim next => victim == token && covered live remaining next
      | .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
        CasesLineReady.isUInt8 (context.localType discriminant) &&
          !SemanticBridge.caseAlternativesUseSwitch alternatives && alternatives.all fun alt =>
            checkResetDecision boxes context call token flag masked reuse covered fuel [] live
              remaining alt.getCode
      | .let .. | .return .. | .jmp .. | .unreach .. | .inc .. | .dec ..
      | .oset .. | .uset .. | .sset .. | .setTag .. => false
    else false

/-- A successful decision check supplies the ownership and headroom proof on every path. The
fixed reserve `finalHeadroom` is never available to the checker. -/
theorem checkResetDecision_sound {boxes : Bool} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    (calls : CoveredCallsChecked directContext caller signatures call)
    {token flag : FVarId} {masked : List FVarId} {finalHeadroom : Nat}
    {reuse covered : List FVarId → Nat → Code .impure → Bool}
    {reuseReady coveredReady : List FVarId → Nat → Code .impure → Prop}
    (reuseSound : ∀ {live room body}, reuse live room body = true →
      reuseReady live (finalHeadroom + room) body)
    (coveredSound : ∀ {live room body}, covered live room body = true →
      coveredReady live (finalHeadroom + room) body)
    {fuel : Nat} {known held : List FVarId} {budget : Nat} {code : Code .impure}
    (checked : checkResetDecision boxes directContext call token flag masked reuse covered fuel
      known held budget code = true) :
    ResetDecisionReady certified program runtime primitives directContext caller signatures token
      flag masked reuseReady coveredReady known held (finalHeadroom + budget) code := by
  induction fuel generalizing known held budget code with
  | zero => simp [checkResetDecision] at checked
  | succ fuel ih =>
    rw [checkResetDecision] at checked
    generalize prefixEq : resetHeldStepsAt false boxes directContext call token flag
      (masked ++ [token, flag]) known held code = prefixResult at checked
    obtain ⟨live, cost, tail⟩ := prefixResult
    dsimp only at checked
    split at checked
    · rename_i within
      have prefixReady := resetHeldStepsAt_sound (certified := certified) (naturals := false)
        nofun boxFacts calls prefixEq
      rw [show finalHeadroom + budget = (finalHeadroom + (budget - cost)) + cost by omega]
      refine .steps prefixReady ?_
      cases tail with
      | jp decl cont => exact .reuseLeaf (reuseSound checked)
      | del victim next =>
        simp only [Bool.and_eq_true, beq_iff_eq] at checked
        obtain ⟨rfl, body⟩ := checked
        exact .deleteLeaf (coveredSound body)
      | cases split =>
        rcases split with ⟨typeName, resultType, discriminant, ⟨alts⟩⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at checked
        exact .byteCases (CasesLineReady.eq_of_isUInt8 checked.1.1) checked.1.2 fun alt member =>
          ih (checked.2 alt member)
      | «let» | «return» | jmp | unreach | inc | dec | oset | uset | sset | setTag => cases checked
      | «fun» _ _ pure => cases pure
    · cases checked

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
