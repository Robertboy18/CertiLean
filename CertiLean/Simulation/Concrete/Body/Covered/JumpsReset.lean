/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.JumpsCheck

import all Lean.Compiler.LCNF.Basic

/-!
# The check of reset blocks whose bodies jump to enclosing join points

`checkResetBlockWith boxes context call resetCalls body` is the check `checkResetBlockAt` of a reset
block whose reuse body passes the check `body` in place of `checkCoveredBody`; `body` also sees the
reuse switch and the reuse join point. `checkResetArmsJumpsAt` checks a reset block with a keep and
a delete join point, as `checkResetArmsBlockAt` does, whose delete body and reuse body pass
`checkCoveredJumpsOnAt` under the enclosing join declarations `joins`, whose join points are not
bound by `joins`, and whose constructors are small when `scalarReads = true`.
`checkResetPrefixJumpsAt` checks the field reads of the reset local before such a block.
`checkShapedJumpsOnAt` checks the code before the join declarations at the known layouts and
selected arms of `checkCoveredJoinsOnAt`, whose bodies it accepts as leaves, and, when its flag
`resetEntry` is set, reset blocks whose bodies jump to its join points (`checkResetPrefixJumpsAt`).
Its join bodies pass `checkCoveredJumpsOnAt`.

* `checkResetBlockWith_elim`: the facts that a reset block that passes `checkResetBlockWith` gives,
  for every body check.
* `CoveredJumpsReadyAt.of_checkResetArmsAt`: at the premises of `checkCoveredBody_sound`, a reset
  block that passes `checkResetArmsJumpsAt` is the constructor `resetArms` of `CoveredJumpsReadyAt`,
  for every program, frame, fact that gives the reset positions, enclosing join declarations, budget
  and code.
* `CoveredJumpsReadyAt.of_checkResetPrefixAt`: the same for the field reads before the block that
  pass `checkResetPrefixJumpsAt`.
* `CoveredJumpsReadyAt.of_checkShapedOnAt`: the same for `checkShapedJumpsOnAt` at every fact that
  gives `ScalarJoinsFact` and `FieldShapes` (before a `dec`) or `OwnedJoinsFact` (after one); the
  deletion header is asked only when `resetEntry = true`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `checkResetBlockWith boxes context call resetCalls body budget fuel x owned masked indices
pending decl next`: the check `checkResetBlockAt` of the reset block `jp resetjp t f := decl.value;
next` of `x`, whose reuse body, after the front chain of stores into `z` when `resetCalls = true`,
passes `body rsw reuseJoin` on `z` and the owned locals left by the allocation within `budget` less
the number of increments and less the callee cost, where `rsw` is the reuse switch and `reuseJoin`
the reuse join point; `checkResetBlockAt` is the case `body := fun _ _ => checkCoveredBody context
call fuel`. -/
def checkResetBlockWith (boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (body :
      Source.Ownership.ReuseSwitch → FunDecl .impure → Nat → List FVarId → Code .impure → Bool)
    (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId)
    (indices pending : List Nat)
    (decl : FunDecl .impure) (next : Code .impure) : Bool :=
  match Source.Ownership.resetSwitchOf? fuel decl next, decl.params.toList with
  | some sw, [token, flag] =>
    match resetLets context token.fvarId flag.fvarId sw.masked indices owned decl.value with
    | (lets, masked', indices', owned', afterLets) =>
    match bif resetCalls then
        resetHeldStepsAt false boxes context call token.fvarId flag.fvarId masked'
          (lets.map (·.fvarId)) (masked' ++ owned') afterLets
      else (masked' ++ owned', 0, afterLets) with
    | (live, cost, .jp reuseJoin (.cases (.mk _ _ discriminant ⟨alternatives⟩))) =>
      match Source.Ownership.reuseSwitchOf? fuel token.fvarId alternatives with
      | some rsw =>
          match reuseJoin.params.toList, objectArguments context rsw.args with
          | [z], some consumed =>
              let restOwned := consumed.foldl List.erase live
              let pairs := (masked'.zip indices').filter fun pair =>
                !(rsw.stores.map Prod.fst).contains pair.2
              sw.origin == x && sw.masked == masked && sw.released.map Prod.snd == pending &&
                discriminant == flag.fvarId && Source.Ownership.resetArmsTyped next &&
                (match next with
                  | .let declaration _ => CasesLineReady.isUInt8 (some declaration.type)
                  | _ => true) &&
                CasesLineReady.isUInt8 (context.localType sw.check) &&
                sw.released.all (fun pair => sw.origin != pair.1 &&
                  (sw.masked ++ sw.origin :: owned).all (· != pair.1) && pair.1 != sw.check) &&
                (sw.masked ++ owned).all (· != sw.check) &&
                (sw.masked ++ sw.origin :: owned).all (· != token.fvarId) &&
                (sw.masked ++ sw.origin :: owned).all (· != flag.fvarId) &&
                token.fvarId != flag.fvarId && rsw.target == reuseJoin.fvarId &&
                CasesLineReady.isUInt8 (context.localType flag.fvarId) &&
                decide (¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0)) &&
                rsw.scalars.all (fun y => scalarSlotFits y.1) &&
                live.isPerm (consumed ++ restOwned) &&
                restOwned.all (· != rsw.alloc.fvarId) &&
                (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).isPerm (List.range sw.size) &&
                (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).isPerm live &&
                restOwned.all (· != z.fvarId) &&
                decide (sw.masked.length + cost ≤ budget) &&
                JoinBodyReady.joinFreeArm context reuseJoin.value &&
                body rsw reuseJoin (budget - sw.masked.length - cost) (z.fvarId :: restOwned)
                  (bif resetCalls then ScalarSetChain.strip z.fvarId reuseJoin.value
                    else reuseJoin.value)
          | _, _ => false
      | none => false
    | _ => false
  | _, _ => false


/-- **The facts of a reset block that passes `checkResetBlockWith`, for every body check.** At
`TaggedBoxFacts` when `boxes = true` and a call check `call` that is `CoveredCallsChecked`, a join
point `decl` whose body has the result representation and that passes `checkResetBlockWith boxes
… resetCalls body budget fuel x owned masked indices pending decl next` gives every `motive` that
follows from the premises of the reset constructors of `CoveredJoinsReadyWith` that the check
decides: its `isShared` switch `sw` on `x` with the masked locals `masked` and the positions
`pending` released, its parameters `[token, flag]`, its constructor and literal `let`s `lets`
(`ResetLets`), its steps (`ResetHeldReady`, none when `resetCalls = false`) to the owned locals
`live` at the callee cost `cost`, the reuse switch `rsw` on `flag` to the reuse join point
`reuseJoin` with the parameter `z`, the fresh names, the reorderings of `live`, the room
`sw.masked.length + cost ≤ budget`, a reuse body that emits no join point, and the reuse body after
its front chain of stores into `z` (when `resetCalls = true`), which has the result representation
and passes `body rsw reuseJoin` within `budget - sw.masked.length - cost`. -/
theorem checkResetBlockWith_elim {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {boxes resetCalls : Bool}
    {body : Source.Ownership.ReuseSwitch → FunDecl .impure → Nat → List FVarId → Code .impure →
      Bool}
    {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId} {indices pending : List Nat}
    {decl : FunDecl .impure} {next : Code .impure} {motive : Prop}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    (calls : CoveredCallsChecked directContext caller signatures call)
    (valueReady : ReturnTypeReadiness.CodeReady directContext returnType decl.value)
    (checked :
      checkResetBlockWith boxes directContext call resetCalls body budget fuel x owned masked
        indices pending decl next = true)
    (found :
      ∀ (sw : Source.Ownership.ResetSwitch) (token flag : Param .impure)
        (lets : List (LetDecl .impure)) (masked' : List FVarId) (indices' : List Nat)
        (owned' : List FVarId) (code : Code .impure) (live : List FVarId) (cost : Nat)
        (reuseJoin : FunDecl .impure) (typeName : Name) (resultType : Expr)
        (alternatives : List (Alt .impure)) (rsw : Source.Ownership.ReuseSwitch)
        (z : Param .impure) (consumed : List FVarId),
        Source.Ownership.resetSwitchOf? fuel decl next = some sw →
        decl.params.toList = [token, flag] →
        decl.value = lets.foldr (fun declaration code => .let declaration code) code →
        ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
          indices' owned' →
        ResetHeldReady certified program runtime primitives directContext caller signatures
          token.fvarId flag.fvarId masked'
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
          (lets.map (·.fvarId)) (masked' ++ owned') code live cost →
        (resetCalls = false →
          code = .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)) ∧
            live = masked' ++ owned' ∧ cost = 0) →
        sw.origin = x → sw.masked = masked → sw.released.map Prod.snd = pending →
        Source.Ownership.resetArmsTyped next = true →
        (∀ {declaration : LetDecl .impure} {rest : Code .impure},
          next = .let declaration rest → declaration.type = ImpureType.uint8) →
        directContext.localType sw.check = some ImpureType.uint8 →
        (∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
          ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name) →
        (∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name) →
        (∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name) →
        (∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name) →
        (∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name) →
        token.fvarId.name ≠ flag.fvarId.name →
        Source.Ownership.reuseSwitchOf? fuel token.fvarId alternatives = some rsw →
        rsw.target = reuseJoin.fvarId →
        reuseJoin.params.toList = [z] →
        directContext.localType flag.fvarId = some ImpureType.uint8 →
        ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0) →
        (∀ y ∈ rsw.scalars, ScalarSlotFits y.1) →
        rsw.args = consumed.map (fun id => (.fvar id : Arg .impure)) →
        (∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true) →
        live.Perm (consumed ++ consumed.foldl List.erase live) →
        (∀ other ∈ consumed.foldl List.erase live, other.name ≠ rsw.alloc.fvarId.name) →
        (rsw.stores.map Prod.fst ++ ((masked'.zip indices').filter fun pair =>
            !(rsw.stores.map Prod.fst).contains pair.2).map Prod.snd).Perm
          (List.range sw.size) →
        (reuseStoredLocals rsw.stores ++ (((masked'.zip indices').filter fun pair =>
            !(rsw.stores.map Prod.fst).contains pair.2).map Prod.fst ++
              consumed.foldl List.erase live)).Perm live →
        (∀ other ∈ consumed.foldl List.erase live, other.name ≠ z.fvarId.name) →
        sw.masked.length + cost ≤ budget →
        Direct.emitJoinPoints directContext reuseJoin.value = .ok [] →
        ReturnTypeReadiness.CodeReady directContext returnType
          (bif resetCalls then ScalarSetChain.strip z.fvarId reuseJoin.value
            else reuseJoin.value) →
        body rsw reuseJoin (budget - sw.masked.length - cost)
            (z.fvarId :: consumed.foldl List.erase live)
            (bif resetCalls then ScalarSetChain.strip z.fvarId reuseJoin.value
              else reuseJoin.value) = true →
        motive) :
    motive := by
  unfold checkResetBlockWith at checked
  split at checked
  · rename_i sw token flag switch params
    split at checked
    rename_i constructorLets masked' indices' owned' afterLets foundLets
    obtain ⟨chain, value⟩ := resetLets_sound foundLets
    split at checked
    · rename_i live cost reuseJoin typeName resultType discriminant alternatives foundCalls
      have callsFound :
          ResetHeldReady certified program runtime primitives directContext caller signatures
              token.fvarId flag.fvarId masked'
              (.jp reuseJoin (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
              (constructorLets.map (·.fvarId)) (masked' ++ owned') afterLets live cost ∧
            (resetCalls = false →
              afterLets = .jp reuseJoin (.cases (.mk typeName resultType discriminant
                ⟨alternatives⟩)) ∧ live = masked' ++ owned' ∧ cost = 0) := by
        cases resetCalls
        · simp only [Bool.cond_false, Prod.mk.injEq] at foundCalls
          obtain ⟨rfl, rfl, rfl⟩ := foundCalls
          exact ⟨.done, fun _ => ⟨rfl, rfl, rfl⟩⟩
        · simp only [Bool.cond_true] at foundCalls
          exact ⟨resetHeldStepsAt_sound (naturals := false) (fun no => nomatch no) boxFacts calls
              foundCalls,
            fun no => nomatch no⟩
      obtain ⟨callsReady, noCalls⟩ := callsFound
      split at checked
      · rename_i rsw reuseSwitch
        split at checked
        · rename_i z consumed reuseParams arguments
          simp only [Bool.and_eq_true, and_assoc] at checked
          obtain ⟨origin, maskedEq, releasedEq, discriminantEq, typed, nextType, checkType,
            releasedOk, checkOk, tokenOk, flagOk, distinct, target, flagType, reference, scalars,
            slow, allocOk, stored, fast, zOk, within, joins, bodyChecked⟩ := checked
          simp only [beq_iff_eq] at origin maskedEq releasedEq discriminantEq target
          subst discriminantEq
          have nonzero : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0) := by
            simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
          obtain ⟨consumedArgs, consumedTypes⟩ := objectArguments_sound arguments
          have reuseReady :
              ReturnTypeReadiness.CodeReady directContext returnType reuseJoin.value := by
            have peel : ∀ (decls : List (LetDecl .impure)) (code : Code .impure),
                ReturnTypeReadiness.CodeReady directContext returnType
                    (decls.foldr (fun declaration code => .let declaration code) code) →
                  ReturnTypeReadiness.CodeReady directContext returnType code := by
              intro decls code outer
              induction decls with
              | nil => exact outer
              | cons declaration decls ih =>
                  rw [List.foldr_cons] at outer
                  exact ih outer.letDecl_next
            have outer := valueReady
            rw [value] at outer
            exact (codeReady_of_resetHeldReady callsReady (peel constructorLets _
              outer)).joinPoint_body
          have declarationType :
              ∀ {declaration : LetDecl .impure} {rest : Code .impure},
                next = .let declaration rest → declaration.type = ImpureType.uint8 := by
            intro declaration rest same
            rw [same] at nextType
            exact Option.some.inj (CasesLineReady.eq_of_isUInt8 nextType)
          have releasedFresh :
              ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
                ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name := by
            intro pair member
            have test := List.all_eq_true.mp releasedOk pair member
            simp only [Bool.and_eq_true] at test
            exact ⟨name_ne_of_bne test.1.1, names_ne_of_all test.1.2⟩
          have checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name := by
            intro pair member
            have test := List.all_eq_true.mp releasedOk pair member
            simp only [Bool.and_eq_true] at test
            exact name_ne_of_bne test.2
          have stripReady :
              ReturnTypeReadiness.CodeReady directContext returnType
                (bif resetCalls then ScalarSetChain.strip z.fvarId reuseJoin.value
                  else reuseJoin.value) := by
            cases resetCalls with
            | false => exact reuseReady
            | true =>
                exact (ScalarSetChain.strip_chain z.fvarId reuseJoin.value).codeReady_tail
                  reuseReady
          exact found sw token flag constructorLets masked' indices' owned' afterLets live cost
            reuseJoin typeName resultType alternatives rsw z consumed switch params value chain
            callsReady noCalls origin maskedEq releasedEq typed declarationType
            (CasesLineReady.eq_of_isUInt8 checkType) releasedFresh checkReleased
            (names_ne_of_all checkOk) (names_ne_of_all tokenOk) (names_ne_of_all flagOk)
            (name_ne_of_bne distinct) reuseSwitch target reuseParams
            (CasesLineReady.eq_of_isUInt8 flagType) nonzero
            (fun y member => scalarSlotFits_sound (List.all_eq_true.mp scalars y member))
            consumedArgs consumedTypes (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
            (List.isPerm_iff.mp stored) (List.isPerm_iff.mp fast) (names_ne_of_all zOk)
            (of_decide_eq_true within) (JoinBodyReady.joinFreeArm_sound joins) stripReady bodyChecked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `checkResetArmsJumpsAt boxes scalarReads context call ownedAt roomAt final joins budget fuel x
owned masked indices pending decl next`: the reset block `jp resetjp t f := (jp keepjp := value;
jp deletejp := arms); next` of the reset local `x`, under the join declarations `joins`, whose join
points take no parameter and differ, whose `arms` pass `checkResetArms` on `t`, `keepjp` and
`deletejp`, where `joins` binds none of `resetjp`, `keepjp`, `deletejp` and the reuse join point,
whose `deletejp` body passes `checkCoveredJumpsOnAt scalarReads` on `masked ++ owned` within
`budget` less the number of masked locals, and whose `value` passes `checkResetBlockWith boxes …
true` in place of the body of `resetjp` with a reuse body that passes `checkCoveredJumpsOnAt
scalarReads`; when `scalarReads = true`, the constructor `let`s of `value` and the reuse constructor
have no `size_t` field and fewer than eight scalar bytes. -/
def checkResetArmsJumpsAt (boxes scalarReads : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (ownedAt : FVarId → List FVarId) (roomAt : FVarId → Nat) (final : Nat)
    (joins : List (FunDecl .impure)) (budget fuel : Nat) (x : FVarId)
    (owned masked : List FVarId) (indices pending : List Nat) (decl : FunDecl .impure)
    (next : Code .impure) : Bool :=
  match decl.value, decl.params.toList with
  | .jp keepJoin (.jp deleteJoin arms), [token, _] =>
      keepJoin.params.toList.isEmpty && deleteJoin.params.toList.isEmpty &&
        keepJoin.fvarId != deleteJoin.fvarId &&
        checkResetArms context token.fvarId keepJoin.fvarId deleteJoin.fvarId fuel arms &&
        (JoinEnv.ofList joins decl.fvarId).isNone &&
        (JoinEnv.ofList joins keepJoin.fvarId).isNone &&
        (JoinEnv.ofList joins deleteJoin.fvarId).isNone &&
        (!scalarReads || smallConstructorLets keepJoin.value) &&
        checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel
          (budget - masked.length) (masked ++ owned) deleteJoin.value &&
        checkResetBlockWith boxes context call true
          (fun rsw reuseJoin headroom live code =>
            (JoinEnv.ofList joins reuseJoin.fvarId).isNone &&
              (!scalarReads || (rsw.info.usize == 0 && decide (rsw.info.ssize < 8))) &&
              checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel
                headroom live code)
          budget fuel x owned masked indices pending
          (.mk decl.fvarId decl.binderName decl.params decl.type keepJoin.value) next
  | _, _ => false

/-- `checkResetPrefixJumpsAt boxes scalarReads context call ownedAt roomAt final joins budget fuel x
owned masked indices pending code`: the field reads of the reset local `x` before its reset block,
after the reads of `masked` at `indices`, with the positions `pending` not read, under the join
declarations `joins`. Each `let` binds a local whose name no local of `masked ++ x :: owned` has:
a field read `let y := x.i` of object type reads the head `i` of `pending`, and, when
`scalarReads = true`, a scalar field read `let y := sproj[n, k] z` at a scalar field type with `k` a
multiple of the field's width and `8 * n + k < 2 ^ 32` reads no position. The block passes
`checkResetArmsJumpsAt`. -/
def checkResetPrefixJumpsAt (boxes scalarReads : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (ownedAt : FVarId → List FVarId) (roomAt : FVarId → Nat) (final : Nat)
    (joins : List (FunDecl .impure)) (budget fuel : Nat) (x : FVarId) (owned : List FVarId) :
    List FVarId → List Nat → List Nat → Code .impure → Bool
  | masked, indices, pending, .let declaration next =>
      (masked ++ x :: owned).all (· != declaration.fvarId) &&
        match declaration.value with
        | .oproj read objectId =>
            match pending with
            | index :: pending =>
                objectId == x && read == index && Direct.isObjectType declaration.type &&
                  checkResetPrefixJumpsAt boxes scalarReads context call ownedAt roomAt final joins
                    budget fuel x owned (declaration.fvarId :: masked) (index :: indices) pending
                    next
            | [] => false
        | .sproj wordIndex offset _ =>
            scalarReads &&
              (match scalarFieldTypeOf? declaration.type with
                | some fieldType =>
                    decide (offset % Memory.chunkSize
                        (ScalarSetRuntimeLayer.valueChunk fieldType) = 0) &&
                      decide (8 * wordIndex + offset < UInt32.size)
                | none => false) &&
              checkResetPrefixJumpsAt boxes scalarReads context call ownedAt roomAt final joins
                budget fuel x owned masked indices pending next
        | _ => false
  | masked, indices, pending, .jp decl next =>
      checkResetArmsJumpsAt boxes scalarReads context call ownedAt roomAt final joins budget fuel x
        owned masked indices pending decl next
  | _, _, _, _ => false

/-- `checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry context call ownedAt roomAt final
shaped fieldLayoutsOf whole joins fuel headroom layoutsOf owned selected code`, with at most `fuel`
nested nodes, checks the code before the join declarations at the known layouts `layoutsOf` and
selected arms `selected` of `checkCoveredJoinsOnAt`: a `jumpLeaf`; a `jp j := body; next` as in
`checkCoveredJumpsOnAt`, whose `body` passes `checkCoveredJumpsOnAt scalarReads` and whose `next`
passes this check with `j :: joins`; when `resetEntry = true` and `resetCalls = true`, the first
field read `let y := x.i` of object type of an owned local `x` with layouts `layoutsOf x = some
layouts` to a local not in `owned`, whose layouts have the `count` fields of the positions `i ::
resetPending fuel x next` (`fieldsSized`), before field reads and a reset block that pass
`checkResetPrefixJumpsAt` on `owned.erase x` within `headroom`; with `whole = true`, a field read
`let y := x.i` of object type to a local not in `owned`, `selected` or the domain of
`fieldLayoutsOf` before code checked at the layouts `layoutsAtField layoutsOf fieldLayoutsOf y x i`,
and a nonpersistent `inc x n` with `n ≤ LEAN_RC_INC_MAX` and `n ≤ headroom` before code checked from
`headroom - n` with `n` more copies of `x` owned; a nonpersistent single `dec x` with no known
object count of a local `x` of `owned` before code checked with `whole = false` on `owned.erase x`
and the pairs of `selected` on those locals; a `cases` on a `UInt8` local emitted as an `if` whose
arms pass; or, with `final ≤ headroom`, a body that passes `checkCoveredJoinsOnAt boxes … resetCalls
whole` within `headroom - final`. -/
def checkShapedJumpsOnAt (boxes scalarReads resetCalls resetEntry : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (ownedAt : FVarId → List FVarId) (roomAt : FVarId → Nat) (final : Nat)
    (shaped : List FVarId)
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) :
    Bool → List (FunDecl .impure) → Nat → Nat → (FVarId → Option (List ConstructorLayout)) →
      List FVarId → List (FVarId × CtorInfo) → Code .impure → Bool
  | _, _, 0, _, _, _, _, _ => false
  | whole, joins, fuel + 1, headroom, layoutsOf, owned, selected, code =>
      jumpLeaf ownedAt roomAt joins headroom owned code ||
        (match code with
          | .jp declaration next =>
              (JoinEnv.ofList joins declaration.fvarId).isNone &&
                decide (1 + roomAt declaration.fvarId < 2 ^ 31) &&
                checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel
                  (roomAt declaration.fvarId) (ownedAt declaration.fvarId) declaration.value &&
                !JoinBodyReady.joinFreeArm context next &&
                checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry context call ownedAt
                  roomAt final shaped fieldLayoutsOf whole (declaration :: joins) fuel headroom
                  layoutsOf owned selected next
          | .let declaration next =>
              match declaration.value with
              | .oproj index x =>
                  (resetEntry && resetCalls &&
                    match layoutsOf x with
                    | some layouts =>
                        let pending := resetPending fuel x next
                        owned.elem x && Direct.isObjectType declaration.type &&
                          owned.all (· != declaration.fvarId) &&
                          fieldsSized x layouts selected (pending.length + 1) &&
                          (index :: pending).isPerm (List.range (pending.length + 1)) &&
                          checkResetPrefixJumpsAt boxes scalarReads context call ownedAt roomAt
                            final joins headroom fuel x (owned.erase x) [declaration.fvarId]
                            [index] pending next
                    | none => false) ||
                  whole && Direct.isObjectType declaration.type &&
                    owned.all (· != declaration.fvarId) &&
                    selected.all (fun pair => pair.1 != declaration.fvarId) &&
                    (fieldLayoutsOf declaration.fvarId).isNone &&
                    checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry context call
                      ownedAt roomAt final shaped fieldLayoutsOf whole joins fuel headroom
                      (layoutsAtField layoutsOf fieldLayoutsOf declaration.fvarId x index) owned
                      selected next
              | _ => false
          | .inc x count _ persistent next =>
              whole && !persistent && decide (count ≤ 0x10000) && decide (count ≤ headroom) &&
                checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry context call ownedAt
                  roomAt final shaped fieldLayoutsOf whole joins fuel (headroom - count) layoutsOf
                  (List.replicate count x ++ owned) selected next
          | .dec x count _ persistent knownObjects next =>
              count == 1 && !persistent && knownObjects.isNone && owned.elem x &&
                checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry context call ownedAt
                  roomAt final shaped fieldLayoutsOf false joins fuel headroom layoutsOf
                  (owned.erase x) (selected.filter fun pair => (owned.erase x).elem pair.1) next
          | .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
              JoinBodyReady.byteCheck context discriminant &&
                !caseAlternativesUseSwitch alternatives &&
                alternatives.all fun alternative =>
                  checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry context call ownedAt
                    roomAt final shaped fieldLayoutsOf whole joins fuel headroom layoutsOf owned
                    selected alternative.getCode
          | _ => false) ||
        (decide (final ≤ headroom) &&
          checkCoveredJoinsOnAt boxes context call resetCalls whole (headroom - final) shaped
            layoutsOf fieldLayoutsOf owned selected (fuel + 1) code)

section Sound

variable
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (calls : CoveredCallsChecked directContext caller signatures call) (finalHeadroom : Nat)

include includes decrementRefinement incrementHeader decrementHeader lets literals constructors
    calls

/-- **Soundness of `checkResetArmsJumpsAt`, for all programs.** At the premises of
`checkCoveredBody_sound`, `TaggedBoxFacts` when `boxes = true` and a runtime header that declares
the deletion, a reset block whose body has the result representation and that passes
`checkResetArmsJumpsAt boxes scalarReads … finalHeadroom joins budget fuel x owned masked indices
pending` is `CoveredJumpsReadyAt … true scalarReads ownedAt roomAt (JoinEnv.ofList joins) budget`
at every fact that gives the covered fact of `x :: owned`, the positions `ResetPositions x released
masked indices` with the positions `pending` of `released`, and no unboxed scalar in an object
local of `masked ++ owned`: the constructor `resetArms`, with the facts of the block from
`checkResetBlockWith_elim`, its arms from `checkResetArms_sound`, and its reuse and delete bodies
from `CoveredJumpsReadyAt.of_checkOnAt`, for every frame, map of owned locals, map of rooms, join
declarations, budget and fact. -/
theorem CoveredJumpsReadyAt.of_checkResetArmsAt
    (deleteHeader :
      Nonempty
        (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {boxes scalarReads : Bool} {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    {joins : List (FunDecl .impure)} {budget fuel : Nat} {x : FVarId}
    {owned masked : List FVarId} {indices pending : List Nat} {decl : FunDecl .impure}
    {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetArmsJumpsAt boxes scalarReads directContext call ownedAt roomAt finalHeadroom
        joins budget fuel x owned masked indices pending decl next = true) :
    CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom true scalarReads ownedAt roomAt
      (JoinEnv.ofList joins) budget fact (.jp decl next) := by
  unfold checkResetArmsJumpsAt at checked
  split at checked
  · rename_i keepJoin deleteJoin arms token flag value params
    simp only [Bool.and_eq_true, and_assoc, List.isEmpty_iff] at checked
    obtain ⟨keepParams, deleteParams, joinsDistinct, armsChecked, declFresh, keepFresh,
      deleteFresh, smallChecked, deleteChecked, block⟩ := checked
    have blockReady := ready.joinPoint_body
    rw [value] at blockReady
    refine checkResetBlockWith_elim boxFacts calls (decl :=
        .mk decl.fvarId decl.binderName decl.params decl.type keepJoin.value)
      blockReady.joinPoint_body block ?_
    intro sw token' flag' keepLets masked' indices' owned' code live cost reuseJoin typeName
      resultType alternatives rsw z consumed switch params' keepValue chain steps _ origin
      maskedEq releasedEq typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct reuseSwitch target reuseParams flagType
      reference fits consumedArgs consumedTypes slowReorder allocFresh storedPositions
      fastReorder zFresh within reuseJoins stripReady bodyChecked
    simp only [Bool.and_eq_true, Bool.cond_true] at bodyChecked stripReady
    obtain ⟨⟨reuseFresh, reuseSmall⟩, reuseChecked⟩ := bodyChecked
    have same : [token, flag] = [token', flag'] := params.symm.trans params'
    cases same
    have spent : budget = budget - sw.masked.length - cost + cost + sw.masked.length := by
      omega
    have deleteRoom : budget - masked.length = budget - sw.masked.length - cost + cost := by
      rw [maskedEq] at within ⊢
      omega
    rw [deleteRoom, ← maskedEq] at deleteChecked
    rw [spent]
    exact .resetArms (owned := owned) (indices := indices)
      (pairs := (masked'.zip indices').filter fun pair =>
        !(rsw.stores.map Prod.fst).contains pair.2)
      rfl
      (fun scalar => by simpa [scalar] using smallChecked)
      (fun scalar => by simpa [scalar] using reuseSmall)
      switch value keepValue keepParams deleteParams
      (fun same => name_ne_of_bne joinsDistinct (congrArg FVarId.name same))
      (checkResetArms_sound armsChecked) deleteHeader chain
      (.of_refinement literals.2.1 literals.2.2) steps literals.2.1 params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
      reuseSwitch target reuseParams flagType reference fits consumedArgs consumedTypes
      slowReorder allocFresh (fun _ member => (List.mem_filter.mp member).1) storedPositions
      fastReorder zFresh
      (fun state held => by
        obtain ⟨covered, positions, boxed⟩ := implies state held
        rw [origin, maskedEq]
        exact ⟨covered, positions.of_released (by rw [names, releasedEq]), boxed⟩)
      (ScalarSetChain.strip_chain z.fvarId reuseJoin.value) (.inr reuseJoins)
      (Option.isNone_iff_eq_none.mp declFresh) (Option.isNone_iff_eq_none.mp keepFresh)
      (Option.isNone_iff_eq_none.mp deleteFresh) (Option.isNone_iff_eq_none.mp reuseFresh)
      (CoveredJumpsReadyAt.of_checkOnAt includes decrementRefinement incrementHeader
        decrementHeader lets literals constructors calls finalHeadroom stripReady reuseChecked)
      (CoveredJumpsReadyAt.of_checkOnAt includes decrementRefinement incrementHeader
        decrementHeader lets literals constructors calls finalHeadroom
        blockReady.joinPoint_next.joinPoint_body deleteChecked)
  · cases checked

/-- **Soundness of `checkResetPrefixJumpsAt`, for all programs.** At the premises of
`CoveredJumpsReadyAt.of_checkResetArmsAt`, field reads and a reset block that pass
`checkResetPrefixJumpsAt boxes scalarReads … finalHeadroom joins budget fuel x owned masked indices
pending` are `CoveredJumpsReadyAt … true scalarReads ownedAt roomAt (JoinEnv.ofList joins) budget`
at every fact that gives the covered fact of `x :: owned`, the positions
`ResetPositions x released masked indices` with the positions `pending` of `released`, and no
unboxed scalar in an object local of `masked ++ owned`: a field read of `x` is the constructor
`projection` (`ResetPositions.write_entry`), a scalar field read the constructor `scalarProjection`
(`OwnedLocalsCovered.write`, `ResetPositions.write`, `ObjectLocalsBoxed.write_fresh`), and the block
`CoveredJumpsReadyAt.of_checkResetArmsAt`, for every frame, map of owned locals, map of rooms, join
declarations, budget and fact. -/
theorem CoveredJumpsReadyAt.of_checkResetPrefixAt
    (deleteHeader :
      Nonempty
        (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {boxes scalarReads : Bool} {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    {joins : List (FunDecl .impure)} {budget fuel : Nat} {x : FVarId} {owned : List FVarId}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives) :
    ∀ {masked : List FVarId} {indices pending : List Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)},
      released.map Prod.snd = pending →
      (∀ state, fact state → CoveredFact frame (x :: owned) state ∧
        ResetPositions x released masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkResetPrefixJumpsAt boxes scalarReads directContext call ownedAt roomAt finalHeadroom
          joins budget fuel x owned masked indices pending code = true →
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom true scalarReads ownedAt roomAt
        (JoinEnv.ofList joins) budget fact code
  | masked, indices, pending, .let declaration next, fact, released, names, implies, ready,
      checked => by
      simp only [checkResetPrefixJumpsAt, Bool.and_eq_true] at checked
      obtain ⟨freshChecked, valueChecked⟩ := checked
      have fresh := names_ne_of_all freshChecked
      split at valueChecked
      · rename_i read objectId valueShape
        cases pending with
        | nil => simp at valueChecked
        | cons index pending =>
          simp only [Bool.and_eq_true, beq_iff_eq] at valueChecked
          obtain ⟨⟨⟨sameObject, sameRead⟩, objectType⟩, nextChecked⟩ := valueChecked
          subst sameObject sameRead
          cases released with
          | nil => cases names
          | cons pair released =>
            obtain ⟨pendingName, pairIndex⟩ := pair
            simp only [List.map_cons, List.cons.injEq] at names
            obtain ⟨same, names⟩ := names
            subst same
            exact .projection valueShape objectType
              (fun held xRead projection =>
                ResetPositions.write_entry (implies _ held) fresh xRead projection)
              (CoveredJumpsReadyAt.of_checkResetPrefixAt deleteHeader boxFacts names
                (fun _ held => held) ready.letDecl_next nextChecked)
      · rename_i wordIndex offset objectId valueShape
        simp only [Bool.and_eq_true] at valueChecked
        obtain ⟨⟨reads, typed⟩, nextChecked⟩ := valueChecked
        split at typed
        · rename_i fieldType found
          simp only [Bool.and_eq_true, decide_eq_true_eq] at typed
          refine .scalarProjection reads valueShape (scalarFieldTypeOf?_sound found) typed.1
            typed.2 (fun held _ => ?_)
            (CoveredJumpsReadyAt.of_checkResetPrefixAt deleteHeader boxFacts names
              (fun _ held => held) ready.letDecl_next nextChecked)
          obtain ⟨covered, positions, boxed⟩ := implies _ held
          exact ⟨⟨covered.1.write fun other member =>
              fresh other (List.mem_append.mpr (.inr member)),
            covered.2.1.write _ _, covered.2.2.write _ _⟩,
            positions.write (fresh x (List.mem_append.mpr (.inr List.mem_cons_self)))
              (fun other member => fresh other (List.mem_append.mpr (.inl member))),
            boxed.write_fresh fun other member => fresh other (by
              rcases List.mem_append.mp member with inMasked | inOwned
              · exact List.mem_append.mpr (.inl inMasked)
              · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ inOwned)))⟩
        · cases typed
      · cases valueChecked
  | _, _, _, .jp decl next, _, _, names, implies, ready, checked => by
      simp only [checkResetPrefixJumpsAt] at checked
      exact CoveredJumpsReadyAt.of_checkResetArmsAt includes decrementRefinement incrementHeader
        decrementHeader lets literals constructors calls finalHeadroom deleteHeader boxFacts names
        implies ready checked
  | _, _, _, .jmp _ _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .cases _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .return _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .unreach _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .oset _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .uset _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .sset _ _ _ _ _ _, _, _, _, _, _, checked =>
      by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .setTag _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .inc _ _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .dec _ _ _ _ _ _, _, _, _, _, _, checked =>
      by simp [checkResetPrefixJumpsAt] at checked
  | _, _, _, .del _ _, _, _, _, _, _, checked => by simp [checkResetPrefixJumpsAt] at checked

/-- **Soundness of `checkShapedJumpsOnAt`, for all programs.** At the premises of
`checkCoveredBody_sound`, the facts that a tagged box needs (`TaggedBoxFacts`) when `boxes = true`
and a runtime header that declares the deletion when `resetEntry = true`, a code whose returns have
the result representation and that passes `checkShapedJumpsOnAt boxes scalarReads resetCalls
resetEntry … finalHeadroom shaped fieldLayoutsOf whole joins fuel headroom layoutsOf owned selected`
is `CoveredJumpsReadyAt … finalHeadroom resetCalls scalarReads ownedAt roomAt (JoinEnv.ofList joins)
headroom` at every fact that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected` and
`FieldShapes fieldLayoutsOf` when `whole = true`, and `OwnedJoinsFact` when `whole = false`: a jump
is `CoveredJumpsReadyAt.of_jumpLeaf` at the covered fact of the stronger fact (`weaken`), a join
declaration `joinPoint` with its body by `CoveredJumpsReadyAt.of_checkOnAt`, the first field read of
a reset local `projection` (`ResetPositions.write_first`) before
`CoveredJumpsReadyAt.of_checkResetPrefixAt`, which needs the deletion header (this case is checked
only when `resetEntry = true`), another field read `projection` (`ScalarJoinsFact.write_field`,
`FieldShapes.write`), an `inc` the constructor `increment` (`ScalarJoinsFact.increment`,
`FieldShapes.shapeStep`), a `dec` the constructor `decrement` (`DecrementReady.of_cascadeHeap`,
`OwnedJoinsFact.decrement`), a `cases` on a byte `scalarCases`, and a body that passes
`checkCoveredJoinsOnAt` the constructor `covered` of `CoveredJoinsReady.of_checkOnAt`. -/
theorem CoveredJumpsReadyAt.of_checkShapedOnAt {boxes scalarReads resetCalls resetEntry : Bool}
    (deleteHeader :
      resetEntry = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat} {shaped : List FVarId}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives) :
    ∀ {whole : Bool} {joins : List (FunDecl .impure)} {fuel headroom : Nat}
      {layoutsOf : FVarId → Option (List ConstructorLayout)} {owned : List FVarId}
      {selected : List (FVarId × CtorInfo)} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state → bif whole then
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state
        else OwnedJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry directContext call ownedAt roomAt
          finalHeadroom shaped fieldLayoutsOf whole joins fuel headroom layoutsOf owned selected
          code = true →
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
        (JoinEnv.ofList joins) headroom fact code
  | _, _, 0, _, _, _, _, _, _, _, _, checked => by simp [checkShapedJumpsOnAt] at checked
  | whole, joins, fuel + 1, headroom, layoutsOf, owned, selected, code, fact, implies, ready,
      checked => by
      have scalars : whole = true → ∀ state, fact state →
          ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
            FieldShapes fieldLayoutsOf state := by
        rintro rfl
        exact implies
      have owns : ∀ state, fact state →
          OwnedJoinsFact directContext primitives frame owned layoutsOf selected state := by
        cases whole
        · exact implies
        · exact fun state held => ScalarJoinsFact.ownedJoinsFact (scalars rfl state held).1
      simp only [checkShapedJumpsOnAt, Bool.or_eq_true] at checked
      rcases checked with (jumped | stepped) | leaf
      · exact .weaken (CoveredJumpsReadyAt.of_jumpLeaf jumped) fun state held =>
          (owns state held).covered
      · split at stepped
        · rename_i declaration next
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at stepped
          obtain ⟨⟨⟨⟨fresh, bounded⟩, body⟩, joinsEmitted⟩, rest⟩ := stepped
          exact .joinPoint (Option.isNone_iff_eq_none.mp fresh) bounded
            (CoveredJumpsReadyAt.of_checkOnAt includes decrementRefinement incrementHeader
              decrementHeader lets literals constructors calls finalHeadroom
              ready.joinPoint_body body)
            (fun none => by simp [JoinBodyReady.joinFreeArm, none] at joinsEmitted)
            (CoveredJumpsReadyAt.of_checkShapedOnAt deleteHeader boxFacts implies
              ready.joinPoint_next rest)
        · rename_i declaration next
          split at stepped
          · rename_i index x valueShape
            simp only [Bool.or_eq_true] at stepped
            rcases stepped with entryChecked | stepped
            · simp only [Bool.and_eq_true] at entryChecked
              obtain ⟨⟨entry, allowed⟩, entryChecked⟩ := entryChecked
              subst allowed
              split at entryChecked
              · rename_i layouts layoutsEq
                simp only [Bool.and_eq_true, and_assoc] at entryChecked
                obtain ⟨ownedX, objectType, freshChecked, sizedChecked, positionsChecked,
                  prefixChecked⟩ := entryChecked
                have member : x ∈ owned := by simpa using ownedX
                have names :
                    ((resetPending fuel x next).map fun index => (x, index)).map Prod.snd =
                      resetPending fuel x next := by
                  simp [List.map_map, Function.comp_def]
                refine .projection valueShape objectType ?_
                  (CoveredJumpsReadyAt.of_checkResetPrefixAt includes decrementRefinement
                    incrementHeader decrementHeader lets literals constructors calls finalHeadroom
                    (deleteHeader entry) boxFacts
                    (fact := fun state => CoveredFact frame (x :: owned.erase x) state ∧
                      ResetPositions x ((resetPending fuel x next).map fun index => (x, index))
                        [declaration.fvarId] [index] state ∧
                      ObjectLocalsBoxed directContext ([declaration.fvarId] ++ owned.erase x)
                        state)
                    names (fun _ held => held) ready.letDecl_next prefixChecked)
                intro source object result held read projection
                have joined := owns source held
                exact ResetPositions.write_first (pending := x)
                  (pairs := (resetPending fuel x next).map fun index => (x, index))
                  ⟨joined.covered.1.perm (List.perm_cons_erase member), joined.covered.2.1,
                    joined.covered.2.2⟩
                  (joined.objectLocalsBoxed.subset fun _ kept => List.mem_of_mem_erase kept)
                  (fun _ xRead => joined.shapes member layoutsEq xRead)
                  (fieldsSized_sound sizedChecked joined.chosen)
                  (by simpa [List.map_map, Function.comp_def] using
                    List.isPerm_iff.mp positionsChecked)
                  (fun other inList => names_ne_of_all freshChecked other (by
                    rcases List.mem_cons.mp inList with same | inErased
                    · rw [same]
                      exact member
                    · exact List.mem_of_mem_erase inErased))
                  read projection
              · cases entryChecked
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at stepped
            obtain ⟨⟨⟨⟨⟨entire, objectType⟩, fresh⟩, unselected⟩, unclaimed⟩, rest⟩ := stepped
            subst entire
            exact .projection valueShape objectType
              (fun held read projection =>
                ⟨(scalars rfl _ held).1.write_field (scalars rfl _ held).2
                  (names_ne_of_all fresh)
                  (fun pair member => name_ne_of_bne (List.all_eq_true.mp unselected pair member))
                  read projection, (scalars rfl _ held).2.write unclaimed⟩)
              (CoveredJumpsReadyAt.of_checkShapedOnAt deleteHeader boxFacts (whole := true)
                (layoutsOf := layoutsAtField layoutsOf fieldLayoutsOf declaration.fvarId x index)
                (fun _ held => held) ready.letDecl_next rest)
          · cases stepped
        · rename_i x count check persistent next
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at stepped
          obtain ⟨⟨⟨⟨entire, rfl⟩, small⟩, within⟩, rest⟩ := stepped
          subst entire
          have nextReady : ReturnTypeReadiness.CodeReady directContext returnType next := by
            cases ready
            assumption
          rw [show headroom = headroom - count + count from (Nat.sub_add_cancel within).symm]
          exact .increment small
            (fun held read step fits => ⟨(scalars rfl _ held).1.increment read step fits,
              (scalars rfl _ held).2.shapeStep (ShapeStep.increment step)⟩)
            (CoveredJumpsReadyAt.of_checkShapedOnAt deleteHeader boxFacts (whole := true)
              (owned := List.replicate count x ++ owned) (fun _ held => held) nextReady rest)
        · rename_i x count check persistent knownObjects next
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            Option.isNone_iff_eq_none] at stepped
          obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ownedX⟩, rest⟩ := stepped
          have member : x ∈ owned := by simpa using ownedX
          have nextReady : ReturnTypeReadiness.CodeReady directContext returnType next := by
            cases ready
            assumption
          exact .decrement
            (fun held => DecrementReady.of_cascadeHeap (owns _ held).covered.1 member
              (owns _ held).covered.2.1 (owns _ held).covered.2.2)
            (fun held read step => OwnedJoinsFact.decrement (owns _ held) member read step)
            (CoveredJumpsReadyAt.of_checkShapedOnAt deleteHeader boxFacts (whole := false)
              (owned := owned.erase x) (fun _ held => held) nextReady rest)
        · rename_i typeName resultType discriminant alternatives
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at stepped
          obtain ⟨⟨byte, route⟩, arms⟩ := stepped
          refine .scalarCases (JoinBodyReady.byteCheck_sound byte) route
            fun alternative member => ?_
          have codeReady :
              ReturnTypeReadiness.CodeReady directContext returnType alternative.getCode := by
            cases ready with
            | cases alternativesReady =>
              cases alternativesReady alternative member with
              | constructor hcode => exact hcode
              | default hcode => exact hcode
          exact CoveredJumpsReadyAt.of_checkShapedOnAt deleteHeader boxFacts implies codeReady
            (arms alternative member)
        · cases stepped
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at leaf
        obtain ⟨below, body⟩ := leaf
        have run := CoveredJoinsReady.of_checkOnAt includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom boxFacts implies ready
          body
        rw [Nat.add_sub_of_le below] at run
        exact .covered run

end Sound

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
