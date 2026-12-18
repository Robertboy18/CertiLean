/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredJoinsCheckDefs

/-!
# The check of a covered body whose object `cases` arms declare reset blocks

The functions of the check are in `Body.CoveredJoinsCheckDefs`; this module proves them sound.

The facts at the nodes of the checked tree (`JoinsFact`, `ScalarJoinsFact`, `FieldShapes`,
`OwnedJoinsFact`) and the helper tests of the check are in `Body.CoveredJoinsFacts`.

* `checkCoveredJoinsOn context call resetCalls whole budget shaped layoutsOf fieldLayoutsOf owned
  selected fuel code` (`checkCoveredJoinsWith` at `whole = true` and no field layouts,
  `checkCoveredJoins` at `resetCalls = true`): a tree of object `cases` emitted as an `if` on locals
  of object type, ending in bodies that emit no join point and pass `checkCoveredCases`, or in the
  first field read `let y := x.i` of a local `x` of `owned` with known layouts, before the other
  field reads of `x` and a reset block (`checkResetPrefix`, `checkResetBlock`), or (when `resetCalls
  = true` and `whole = true`) in a field read `let y := x.i` of object type to a local outside
  `owned`, `selected` and the domain of `fieldLayoutsOf`, before such a tree at the layouts
  `layoutsAtField` that give `y` the layouts of the position `i` of `fieldLayoutsOf x`, or (when
  `resetCalls = true`) in a nonpersistent `inc x n` that adds `n` copies of `x` to `owned` and
  spends `n` of the budget, before such a tree, or (when `resetCalls = true`) in a nonpersistent
  single `dec x` of a local `x` of `owned`, with no known object count or a known one below
  `2 ^ 32`, before such a tree with `whole = false` on the other locals of `owned` (each `cases` on
  a local of `owned`, no `inc`, and ending bodies that pass `checkCoveredBody`): the `isShared`
  switch of `Source.Ownership.resetSwitchOf?` whose slow arm increments exactly the locals read, the
  constructor `let`s on object locals and, when `resetCalls = true`, the call `let`s, boxed scalar
  `Source.Ownership.reuseSwitchOf?` whose allocation takes object locals and whose slow arm stores
  scalars only at slots that fit (`scalarSlotFits`), the reorderings of the owned locals along both
  arms, and a reuse body that passes `checkCoveredBody` within the budget left after the increments
  and the calls. The field positions are `resetPending`, an unverified oracle whose result is
  checked. The locals are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`).
* `resetLets context token flag masked indices owned code`: the constructor `let`s at the head of
  the body of a reset block, each on object locals that it consumes from the masked and owned
  locals, with the lists of locals after them; `resetLets_sound` gives `ResetLets` for them.
* `CoveredJoinsReady.of_checkOn`: at the premises of `checkCoveredBody_sound`, a body that passes
  the check from every state of a fact that gives `ScalarJoinsFact` and `FieldShapes` (`whole =
  true`) or `OwnedJoinsFact` (`whole = false`) is `CoveredJoinsReadyWith` from `finalHeadroom +
  budget` to `finalHeadroom` at that fact, for every program, frame, final headroom and fact;
  `CoveredJoinsReady.of_check` is its case `whole = true` with no field layouts.
  `checkResetPrefix_sound` and `checkResetBlock_sound` are its parts after the first read.
* `checkResetNested context call budget fuel x owned masked indices pending shapes decl next`: a
  reset block of `x` whose body reads a field of a field local `x'` of `x`, at the layouts that
  `shapes` gives `x'`, before the reset block of `x'`, whose reuse switch holds the reuse switch of
  `x`, before a reuse body that passes `checkCoveredBody`;
  `checkResetPrefix` accepts it when `resetCalls = true`, with the layouts of the locals read at
  the field layouts of `x` (`readShapes`), and `checkResetNested_sound` gives the constructor
  `resetNested` for it. `ResetFieldsShaped.write_read` passes the layouts to a field read.
  `checkCoveredJoins_sound` is its case of a fact that gives `JoinsFact`.
* `checkResetArmsBlock context call budget fuel x owned masked indices pending decl next`: a reset
  block whose body declares a join point whose body `checkResetBlock` accepts and a join point
  whose body passes `checkCoveredBody`, before byte arms that jump to them and delete the reset
  token before the second (`checkResetArms`); `checkResetArmsBlock_sound` gives the constructor
  `resetArms` for it at a runtime header that declares the deletion. `checkResetBlock_ready` is
  the part of `checkResetBlock_sound` and `checkResetArmsBlock_sound` after the join points.
* `checkResetHolder context call budget fuel x owned masked indices pending shapes decl next`: the
  same shape with several field reads of `x'` (`holderReadsChecked`), whose layouts in `shapes`
  give the count of its object fields, and the body of the inner reuse join point may start with
  the steps of `resetHeldStepsWith true` (natural literals too) before the reuse join point of the
  block; `checkResetPrefix` accepts it when `resetCalls = true`, and `checkResetHolder_sound` gives
  the constructor `resetReuseNestedHeld` for it. It is `checkResetHolderWith … false …`; at
  `scalar = true` the reads may also read scalar fields of `x'` (`holderScalarReadsChecked`), the
  counts are those of its object reads (`holderObjectReads`), the body of the inner reset join
  point may start with `let`s of unboxed scalar literals, boxed scalars and allocating constructors
  before its reuse join point, and `checkResetHolderWith_sound` gives the constructor
  `CoveredScalarJoinsReadyWith.resetHolderLiterals`.
* `checkResetChainWith context call scalar budget fuel x owned masked indices pending shapes decl
  next`: a reset block whose body reads fields of a holder before a chain of reset blocks nested at
  any depth (`resetChainWith? … scalar …`); `checkResetPrefix` accepts it at `scalar = false` when
  `resetCalls = true`, the prefix of the scalar route (`checkScalarResetPrefixWith`) at
  `scalar = true`, and `checkResetChainWith_sound` gives the constructor `resetReuseNestedChain`
  (`scalar = false`) or `CoveredScalarJoinsReadyWith.resetNestedChain` (`scalar = true`).

It holds for every program. The shape it accepts: a reset block follows at least one field read of
its reset local, the masked locals of its `isShared` switch are the locals read in the reverse order
of the reads, the constructor `let`s of its body take object locals and have a runtime field, they
are followed (when `resetCalls = true`) by covered call `let`s and boxed scalar `let`s and then by
its reuse join point, the scalar stores of its slow arm fit their slots, and its reuse body declares
no join point, except (when `resetCalls = true`) the reset block of a field local that
`checkResetNested` or `checkResetHolder` accepts, or a chain of reset blocks nested at any depth that
`checkResetChainWith` accepts.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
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

/-- The conditional field positions of a reset object before its field reads: under
`ScalarJoinsFact`, when `x` has the known layouts `layouts`, every layout of a selected constructor
has `count` object fields (`fieldsSized`), and the positions of `pairs` are those of `count` fields up
to order, `ResetPositions x pairs [] []` holds whenever `x` reads a heap cell, for every local,
layouts, pairs, count and state. -/
theorem ResetPositions.of_sized {context : Direct.Context} {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {state : CertiLean.Runtime.State} {x : FVarId} {layouts : List ConstructorLayout}
    {pairs : List (FVarId × Nat)} {count : Nat}
    (held : ScalarJoinsFact context primitives frame owned layoutsOf selected state)
    (layoutsEq : layoutsOf x = some layouts)
    (sized : fieldsSized x layouts selected count = true)
    (positions : (pairs.map Prod.snd).Perm (List.range count)) :
    ∀ cell, state.read x = some (.heap cell) → ResetPositions x pairs [] [] state := by
  intro cell read
  cases held.shapes layoutsEq read with
  | constructorHeap _ _ object lookup layout member matched =>
    refine ResetPositions.of_layout read lookup matched ?_
    rw [fieldsSized_sound sized held.chosen _ object read lookup layout member matched]
    exact positions

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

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

/-- A join point `block` with the parameters and the `isShared` switch of a join point `decl` that
passes `checkResetBlockAt boxes` (with `TaggedBoxFacts` when `boxes = true`), at the premises of
`checkCoveredBody_sound`, is `CoveredJoinsReadyWith …
resetCalls` before `next` from `finalHeadroom + budget` to `finalHeadroom` at every fact that gives
the covered fact of `x :: owned`, the positions `ResetPositions x released masked indices` with the
positions `pending` of `released` (when `resetCalls = true`, only at the states where `x` reads a
heap cell), and no unboxed scalar in an object local of `masked ++ owned`,
when the body of `block` is that of `decl` (`checkResetBlock_sound`) or, when
`resetCalls = true`, declares two join points with no parameter, the first with the body of
`decl`, before arms that are `ResetArmsReady` on the token and these join points, the runtime
header declares the deletion, and the body of the second join point is `CoveredJoinsReadyWith`
from `finalHeadroom` and `budget` less the number of masked locals at the covered fact of
`masked ++ owned` (the constructor `resetArms`), for every final headroom, frame and fact. -/
theorem checkResetBlockAt_ready
    {boxes resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId}
    {indices pending : List Nat}
    {block decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ((resetCalls = true → ∃ cell, state.read x = some (.heap cell)) →
        ResetPositions x released masked indices state) ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (valueReady : ReturnTypeReadiness.CodeReady directContext returnType decl.value)
    (checked :
      checkResetBlockAt boxes directContext call resetCalls budget fuel x owned masked indices
        pending decl next = true)
    (switchSame :
      Source.Ownership.resetSwitchOf? fuel block next =
        Source.Ownership.resetSwitchOf? fuel decl next)
    (paramsSame : block.params = decl.params)
    (shape : block.value = decl.value ∨
      ∃ (keepJoin deleteJoin : FunDecl .impure) (arms : Code .impure), resetCalls = true ∧
        block.value = .jp keepJoin (.jp deleteJoin arms) ∧ keepJoin.value = decl.value ∧
        keepJoin.params.toList = [] ∧ deleteJoin.params.toList = [] ∧
        keepJoin.fvarId ≠ deleteJoin.fvarId ∧
        (∀ token flag, decl.params.toList = [token, flag] →
          ResetArmsReady directContext token.fvarId keepJoin.fvarId deleteJoin.fvarId arms) ∧
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls
          (finalHeadroom + (budget - masked.length)) (CoveredFact frame (masked ++ owned))
          deleteJoin.value) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
      (.jp block next) := by
  unfold checkResetBlockAt at checked
  split at checked
  · rename_i sw token flag switch params
    split at checked
    rename_i constructorLets masked' indices' owned' afterLets found
    obtain ⟨chain, value⟩ := resetLets_sound found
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
            slow, allocOk, stored, fast, zOk, within, joins, body⟩ := checked
          simp only [beq_iff_eq] at origin maskedEq releasedEq discriminantEq target
          subst discriminantEq
          have nonzero : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0) := by
            simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
          obtain ⟨consumedArgs, consumedTypes⟩ := objectArguments_sound arguments
          have spent : finalHeadroom + budget =
              finalHeadroom + (budget - sw.masked.length - cost) + cost + sw.masked.length := by
            have := of_decide_eq_true within
            omega
          have valueReady :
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
          rw [spent]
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
          have fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1 :=
            fun y member => scalarSlotFits_sound (List.all_eq_true.mp scalars y member)
          have entry :
              ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
                ((resetCalls = true → ∃ cell, state.read sw.origin = some (.heap cell)) →
                  ResetPositions sw.origin sw.released sw.masked indices state) ∧
                ObjectLocalsBoxed directContext (sw.masked ++ owned) state := by
            intro state held
            obtain ⟨covered, positions, boxed⟩ := implies state held
            rw [origin, maskedEq]
            exact ⟨covered, fun heap =>
              (positions heap).of_released (by rw [names, releasedEq]),
              boxed⟩
          have stripReady :
              ReturnTypeReadiness.CodeReady directContext returnType
                (bif resetCalls then ScalarSetChain.strip z.fvarId reuseJoin.value
                  else reuseJoin.value) := by
            cases resetCalls with
            | false => exact valueReady
            | true =>
                exact (ScalarSetChain.strip_chain z.fvarId reuseJoin.value).codeReady_tail
                  valueReady
          have stripJoins :
              Direct.emitJoinPoints directContext
                  (bif resetCalls then ScalarSetChain.strip z.fvarId reuseJoin.value
                    else reuseJoin.value) = .ok [] := by
            cases resetCalls with
            | false => exact emitsNoJoins_sound joins
            | true =>
                exact (ScalarSetChain.emitJoinPoints_eq
                  (ScalarSetChain.strip_chain z.fvarId reuseJoin.value)).symm.trans
                    (emitsNoJoins_sound joins)
          have bodyReady :
              CoveredJoinsReadyWith certified program runtime projectionIds primitives
                directContext returnType caller signatures frame finalHeadroom resetCalls
                (finalHeadroom + (budget - sw.masked.length - cost))
                (CoveredFact frame (z.fvarId :: consumed.foldl List.erase live))
                (bif resetCalls then ScalarSetChain.strip z.fvarId reuseJoin.value
                  else reuseJoin.value) :=
            .cases (extra := fun _ => True)
              (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
                  decrementHeader lets literals constructors calls finalHeadroom stripReady body))
              stripJoins fun _ held => ⟨held, trivial⟩
          have blockSwitch : Source.Ownership.resetSwitchOf? fuel block next = some sw :=
            switchSame.trans switch
          have blockParams : block.params.toList = [token, flag] := by
            rw [paramsSame]
            exact params
          cases resetCalls
          · obtain ⟨rfl, rfl, rfl⟩ := noCalls rfl
            rcases shape with same | ⟨_, _, _, no, _⟩
            · rw [Nat.add_zero]
              exact .resetReuse (owned := owned) (indices := indices)
                (pairs := (masked'.zip indices').filter fun pair =>
                  !(rsw.stores.map Prod.fst).contains pair.2)
                blockSwitch (same.trans value) chain (.of_refinement literals.2.1 literals.2.2)
                blockParams typed declarationType (CasesLineReady.eq_of_isUInt8 checkType)
                releasedFresh checkReleased
                (names_ne_of_all checkOk) (names_ne_of_all tokenOk) (names_ne_of_all flagOk)
                (name_ne_of_bne distinct) reuseSwitch target reuseParams
                (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
                (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
                (fun _ member => (List.mem_filter.mp member).1) (List.isPerm_iff.mp stored)
                (List.isPerm_iff.mp fast) (names_ne_of_all zOk)
                (fun state held => ⟨(entry state held).1, (entry state held).2.1 nofun,
                  (entry state held).2.2⟩) bodyReady
            · cases no
          · rcases shape with same | ⟨keepJoin, deleteJoin, arms, -, blockValue, keepSame,
                keepParams, deleteParams, joinsDistinct, armsReady, deleteHeader, deleteReady⟩
            · exact .resetReuseHeld (owned := owned) (indices := indices)
                (pairs := (masked'.zip indices').filter fun pair =>
                  !(rsw.stores.map Prod.fst).contains pair.2)
                rfl blockSwitch (same.trans value) chain
                (.of_refinement literals.2.1 literals.2.2) callsReady literals.2.1 blockParams
                typed declarationType (CasesLineReady.eq_of_isUInt8 checkType) releasedFresh
                checkReleased
                (names_ne_of_all checkOk) (names_ne_of_all tokenOk) (names_ne_of_all flagOk)
                (name_ne_of_bne distinct) reuseSwitch target reuseParams
                (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
                (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
                (fun _ member => (List.mem_filter.mp member).1) (List.isPerm_iff.mp stored)
                (List.isPerm_iff.mp fast) (names_ne_of_all zOk)
                (fun state held => ⟨(entry state held).1,
                  fun cell read => (entry state held).2.1 fun _ => ⟨cell, read⟩,
                  (entry state held).2.2⟩)
                (ScalarSetChain.strip_chain z.fvarId reuseJoin.value)
                (.inr (emitsNoJoins_sound joins)) bodyReady
            · have deleteRoom : finalHeadroom + (budget - masked.length) =
                  finalHeadroom + (budget - sw.masked.length - cost) + cost := by
                have := of_decide_eq_true within
                rw [maskedEq] at this ⊢
                omega
              rw [deleteRoom, ← maskedEq] at deleteReady
              exact .resetArms (owned := owned) (indices := indices)
                (pairs := (masked'.zip indices').filter fun pair =>
                  !(rsw.stores.map Prod.fst).contains pair.2)
                rfl blockSwitch blockValue (keepSame.trans value) keepParams deleteParams
                joinsDistinct (armsReady token flag params) deleteHeader chain
                (.of_refinement literals.2.1 literals.2.2) callsReady literals.2.1 blockParams
                typed declarationType (CasesLineReady.eq_of_isUInt8 checkType) releasedFresh
                checkReleased
                (names_ne_of_all checkOk) (names_ne_of_all tokenOk) (names_ne_of_all flagOk)
                (name_ne_of_bne distinct) reuseSwitch target reuseParams
                (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
                (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
                (fun _ member => (List.mem_filter.mp member).1) (List.isPerm_iff.mp stored)
                (List.isPerm_iff.mp fast) (names_ne_of_all zOk)
                (fun state held => ⟨(entry state held).1,
                  fun cell read => (entry state held).2.1 fun _ => ⟨cell, read⟩,
                  (entry state held).2.2⟩)
                (ScalarSetChain.strip_chain z.fvarId reuseJoin.value)
                (.inr (emitsNoJoins_sound joins)) bodyReady deleteReady
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `checkResetBlockAt_ready` at `boxes = false`: a join point `block` with the parameters and the
`isShared` switch of a join point `decl` that passes `checkResetBlock` is `CoveredJoinsReadyWith …
resetCalls` before `next` at the same premises and for every final headroom, frame and fact. -/
theorem checkResetBlock_ready
    {resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId}
    {indices pending : List Nat}
    {block decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (valueReady : ReturnTypeReadiness.CodeReady directContext returnType decl.value)
    (checked :
      checkResetBlock directContext call resetCalls budget fuel x owned masked indices pending decl
        next = true)
    (switchSame :
      Source.Ownership.resetSwitchOf? fuel block next =
        Source.Ownership.resetSwitchOf? fuel decl next)
    (paramsSame : block.params = decl.params)
    (shape : block.value = decl.value ∨
      ∃ (keepJoin deleteJoin : FunDecl .impure) (arms : Code .impure), resetCalls = true ∧
        block.value = .jp keepJoin (.jp deleteJoin arms) ∧ keepJoin.value = decl.value ∧
        keepJoin.params.toList = [] ∧ deleteJoin.params.toList = [] ∧
        keepJoin.fvarId ≠ deleteJoin.fvarId ∧
        (∀ token flag, decl.params.toList = [token, flag] →
          ResetArmsReady directContext token.fvarId keepJoin.fvarId deleteJoin.fvarId arms) ∧
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls
          (finalHeadroom + (budget - masked.length)) (CoveredFact frame (masked ++ owned))
          deleteJoin.value) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
      (.jp block next) :=
  checkResetBlockAt_ready (boxes := false) includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom nofun names
    (fun state held =>
      ⟨(implies state held).1, fun _ => (implies state held).2.1, (implies state held).2.2⟩)
    valueReady checked switchSame paramsSame shape

/-- A reset block that passes `checkResetBlock`, at the premises of `checkCoveredBody_sound`, is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives the covered fact of `x :: owned`, the positions `ResetPositions x released masked
indices` with the positions `pending` of `released`, and no unboxed scalar in an object local of
`masked ++ owned`: the constructor `resetReuseHeld` when `resetCalls = true` (else `resetReuse`,
with no call `let`), whose reuse body is `checkCoveredBody_sound` within `budget` less the number of
masked locals and less the cost of the call `let`s, whose constructor and literal `let`s meet
`ResetLets` by `resetLets_sound` (the literal premises are those of `checkCoveredBody_sound`), and
whose steps meet `ResetHeldReady` by `resetHeldSteps_sound`, for every final headroom, frame
and fact. -/
theorem checkResetBlock_sound
    {resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId}
    {indices pending : List Nat}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetBlock directContext call resetCalls budget fuel x owned masked indices pending decl
        next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
      (.jp decl next) :=
  checkResetBlock_ready includes decrementRefinement incrementHeader decrementHeader lets literals
    constructors calls finalHeadroom names implies ready.joinPoint_body checked rfl rfl (.inl rfl)

/-- `checkResetBlock_sound` at the tagged box flag: a reset block that passes `checkResetBlockAt
boxes`, at the premises of `checkCoveredBody_sound` and the facts of the runtime, its header and
`primitives` that a tagged box needs (`TaggedBoxFacts`) when `boxes = true`, is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives the covered fact of `x :: owned`, the positions `ResetPositions x released masked
indices` with the positions `pending` of `released`, and no unboxed scalar in an object local of
`masked ++ owned` (by `checkResetBlockAt_ready`), for every final headroom, frame and fact. -/
theorem checkResetBlockAt_sound
    {boxes resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId}
    {indices pending : List Nat}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetBlockAt boxes directContext call resetCalls budget fuel x owned masked indices
        pending decl next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
      (.jp decl next) :=
  checkResetBlockAt_ready includes decrementRefinement incrementHeader decrementHeader lets literals
    constructors calls finalHeadroom boxFacts names
    (fun state held =>
      ⟨(implies state held).1, fun _ => (implies state held).2.1, (implies state held).2.2⟩)
    ready.joinPoint_body checked rfl rfl
    (.inl rfl)

/-- The switch establishes the covered entry fact. At each checked decision leaf, the return
typing of its own continuation suffices for the existing covered-body checker. -/
theorem checkResetDecisionBlockAt_sound
    (deleteHeader : Nonempty
      (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {boxes : Bool} {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId}
    {indices pending : List Nat} {decl : FunDecl .impure} {next : Code .impure}
    {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked : checkResetDecisionBlockAt boxes directContext call budget fuel x owned masked
      indices pending decl next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom true (finalHeadroom + budget) fact
      (.jp decl next) := by
  unfold checkResetDecisionBlockAt at checked
  split at checked
  · rename_i sw token flag switch params
    simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
    obtain ⟨origin, mask, releasedEq, within, block, tree⟩ := checked
    have bounds := of_decide_eq_true within
    obtain ⟨typed, declType, discType, releasedFresh, checkReleased, checkFresh, tokenFresh,
      flagFresh, distinct, _⟩ := chainBlockChecked_sound block
    rw [show finalHeadroom + budget = finalHeadroom + (budget - sw.masked.length) +
      sw.masked.length by omega]
    refine .resetDecision (indices := indices) (owned := owned) rfl deleteHeader literals.2.1
      switch params typed declType discType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct ?_ ?_
    · intro state holds
      obtain ⟨covered, positions, boxed⟩ := implies state holds
      rw [origin, mask]
      exact ⟨covered, fun _ _ => positions.of_released (by rw [names, releasedEq]), boxed⟩
    · refine ResetDecisionReady.ofCodeReady (returnType := returnType) ?_ ready.joinPoint_body
      refine checkResetDecision_sound (finalHeadroom := finalHeadroom) boxFacts calls ?_ ?_ tree
      · intro live room body leaf bodyTyped
        refine checkHeldReuseLeaf_sound (fun {param rest tail} checked tailTyped => ?_) leaf bodyTyped
        simp only [Bool.and_eq_true] at checked
        exact ⟨emitsNoJoins_sound checked.1, checkCoveredBody_sound includes decrementRefinement
          incrementHeader decrementHeader lets literals constructors calls finalHeadroom
          ((ScalarSetChain.strip_chain param tail).codeReady_tail tailTyped) checked.2⟩
      · intro live room body checked bodyTyped
        simp only [Bool.and_eq_true] at checked
        exact ⟨emitsNoJoins_sound checked.1, checkCoveredBody_sound includes decrementRefinement
          incrementHeader decrementHeader lets literals constructors calls finalHeadroom bodyTyped
          checked.2⟩
  · cases checked

/-- A reset block that passes `checkResetArmsBlockAt boxes` (with `TaggedBoxFacts` when
`boxes = true`), at the premises of `checkCoveredBody_sound`
and a runtime header that declares the deletion, is `CoveredJoinsReadyWith … true` from
`finalHeadroom + budget` to `finalHeadroom` at every fact that gives the covered fact of
`x :: owned`, the positions `ResetPositions x released masked indices` with the positions `pending`
of `released`, and no unboxed scalar in an object local of `masked ++ owned`: the constructor
`resetArms` by `checkResetBlockAt_ready`, whose arms are `ResetArmsReady` by `checkResetArms_sound`
and whose deletion body is `checkCoveredBody_sound`, for every final headroom, frame and fact. -/
theorem checkResetArmsBlockAt_sound
    (deleteHeader :
      Nonempty
        (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {boxes : Bool}
    {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId} {indices pending : List Nat}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetArmsBlockAt boxes directContext call budget fuel x owned masked indices pending decl
        next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom true (finalHeadroom + budget) fact
      (.jp decl next) := by
  unfold checkResetArmsBlockAt at checked
  split at checked
  · rename_i keepJoin deleteJoin arms token flag value params
    simp only [Bool.and_eq_true, and_assoc, List.isEmpty_iff] at checked
    obtain ⟨keepParams, deleteParams, joinsDistinct, armsChecked, joins, body, block⟩ := checked
    have bodyReady := ready.joinPoint_body
    rw [value] at bodyReady
    exact checkResetBlockAt_ready includes decrementRefinement incrementHeader decrementHeader lets
      literals constructors calls finalHeadroom boxFacts (block := decl)
      (decl := .mk decl.fvarId decl.binderName decl.params decl.type keepJoin.value) names
      (fun state held =>
        ⟨(implies state held).1, fun _ => (implies state held).2.1, (implies state held).2.2⟩)
      bodyReady.joinPoint_body block
      rfl rfl
      (.inr ⟨keepJoin, deleteJoin, arms, rfl, value, rfl, keepParams, deleteParams,
        fun same => name_ne_of_bne joinsDistinct (congrArg FVarId.name same),
        fun token' flag' same => by
          have same : [token, flag] = [token', flag'] := params.symm.trans same
          cases same
          exact checkResetArms_sound armsChecked,
        deleteHeader,
        .cases (extra := fun _ => True)
          (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom
            bodyReady.joinPoint_next.joinPoint_body body))
          (emitsNoJoins_sound joins) fun _ held => ⟨held, trivial⟩⟩)
  · cases checked

/-- `checkResetArmsBlockAt_sound` at `boxes = false`: a reset block that passes
`checkResetArmsBlock`, at the same premises, is `CoveredJoinsReadyWith … true` before `next`, for
every final headroom, frame and fact. -/
theorem checkResetArmsBlock_sound
    (deleteHeader :
      Nonempty
        (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId} {indices pending : List Nat}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetArmsBlock directContext call budget fuel x owned masked indices pending decl
        next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom true (finalHeadroom + budget) fact
      (.jp decl next) :=
  checkResetArmsBlockAt_sound (boxes := false) includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom deleteHeader nofun names implies
    ready checked

/-- A reset block that passes `checkResetNested`, at the premises of `checkCoveredBody_sound`, is
`CoveredJoinsReadyWith … true` from `finalHeadroom + budget` to `finalHeadroom` at every fact that
gives the covered fact of `x :: owned`, the positions `ResetPositions x released masked indices`
with the positions `pending` of `released`, no unboxed scalar in an object local of
`masked ++ owned`, and the layouts of the field locals `ResetFieldsShaped shapes`: the constructor
`resetNested`, with no unboxed scalar in an object local of `masked ++ owned` kept through the
enclosing block, whose reuse body is `checkCoveredBody_sound` within `budget` less one and less the
number of masked locals, for every final headroom, frame and fact. -/
theorem checkResetNested_sound
    {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId} {indices pending : List Nat}
    {shapes : List (FVarId × List ConstructorLayout)}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state ∧ ResetFieldsShaped shapes state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetNested directContext call budget fuel x owned masked indices pending shapes decl
        next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom true (finalHeadroom + budget) fact
      (.jp decl next) := by
  unfold checkResetNested at checked
  split at checked
  · rename_i sw token flag read innerDecl innerNext switch params value
    split at checked
    · rename_i index object inner innerToken innerFlag innerReuse innerTypeName innerResultType
        innerDiscriminant innerAlternatives readValue innerSwitch innerParams innerValue
      split at checked
      · rename_i found layouts innerRsw innerZ reuseJoin typeName resultType discriminant
          alternatives foundShape innerReuseSwitch innerReuseParams innerReuseValue
        split at checked
        · rename_i innerConsumed rsw innerArguments reuseSwitch
          split at checked
          · rename_i z consumed reuseParams arguments
            simp only [Bool.and_eq_true, and_assoc] at checked
            obtain ⟨origin, maskedEq, releasedEq, typed, nextType, checkType, releasedOk, checkOk,
              tokenOk, flagOk, distinct, guardedOk, objectEq, readType, sizedOk, positionsOk,
              reorderOk, readOk, readTokenOk, readFlagOk, innerMaskedEq, innerTyped,
              innerNextType, innerCheckType, innerReleasedOk, innerCheckOk, innerTokenOk,
              innerFlagOk, innerDistinct, outerOk, innerDiscriminantEq, innerTarget,
              innerFlagType, innerReference, innerScalars, innerSlow, innerAllocOk, innerStored,
              innerFast, innerZOk, innerReuseOk, innerOwnedAllocOk, innerRestOk, discriminantEq,
              target, flagType, reference, scalars, slow, allocOk, stored, fast, zOk, within,
              joins, body⟩ := checked
            simp only [beq_iff_eq] at origin maskedEq releasedEq objectEq innerMaskedEq
            simp only [beq_iff_eq] at innerDiscriminantEq innerTarget discriminantEq target
            subst objectEq innerDiscriminantEq discriminantEq
            have innerNonzero :
                ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 &&
                  innerRsw.info.ssize = 0) := by
              simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true innerReference
            have nonzero : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0) := by
              simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
            obtain ⟨innerConsumedArgs, innerConsumedTypes⟩ := objectArguments_sound innerArguments
            obtain ⟨consumedArgs, consumedTypes⟩ := objectArguments_sound arguments
            have spent : finalHeadroom + budget =
                finalHeadroom + (budget - sw.masked.length - 1) + inner.masked.length +
                  sw.masked.length := by
              have := of_decide_eq_true within
              rw [innerMaskedEq, List.length_singleton]
              omega
            have valueReady :
                ReturnTypeReadiness.CodeReady directContext returnType reuseJoin.value := by
              have outer := ready.joinPoint_body
              rw [value] at outer
              have innerReady := outer.letDecl_next.joinPoint_body
              rw [innerValue] at innerReady
              have reuseReady := innerReady.joinPoint_body
              rw [innerReuseValue] at reuseReady
              exact reuseReady.joinPoint_body
            have declarationType :
                ∀ {declaration : LetDecl .impure} {rest : Code .impure},
                  next = .let declaration rest → declaration.type = ImpureType.uint8 := by
              intro declaration rest same
              rw [same] at nextType
              exact Option.some.inj (CasesLineReady.eq_of_isUInt8 nextType)
            have innerDeclarationType :
                ∀ {declaration : LetDecl .impure} {rest : Code .impure},
                  innerNext = .let declaration rest → declaration.type = ImpureType.uint8 := by
              intro declaration rest same
              rw [same] at innerNextType
              exact Option.some.inj (CasesLineReady.eq_of_isUInt8 innerNextType)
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
            have innerReleasedFresh :
                ∀ pair ∈ inner.released, inner.origin.name ≠ pair.1.name ∧
                  ∀ other ∈ inner.masked ++ inner.origin :: (sw.masked ++ owned).erase inner.origin,
                    other.name ≠ pair.1.name := by
              intro pair member
              have test := List.all_eq_true.mp innerReleasedOk pair member
              simp only [Bool.and_eq_true] at test
              exact ⟨name_ne_of_bne test.1.1, names_ne_of_all test.1.2⟩
            have innerCheckReleased : ∀ pair ∈ inner.released, pair.1.name ≠ inner.check.name := by
              intro pair member
              have test := List.all_eq_true.mp innerReleasedOk pair member
              simp only [Bool.and_eq_true] at test
              exact name_ne_of_bne test.2
            have guardedFresh :
                ∀ other ∈ shapes.map Prod.fst ++ (sw.masked ++ owned),
                  other.name ≠ sw.check.name ∧ other.name ≠ token.fvarId.name ∧
                    other.name ≠ flag.fvarId.name ∧
                    ∀ pair ∈ sw.released, other.name ≠ pair.1.name := by
              intro other member
              have test := List.all_eq_true.mp guardedOk other member
              simp only [Bool.and_eq_true, and_assoc] at test
              exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2.1, name_ne_of_bne test.2.2.1,
                fun pair pairMember =>
                  name_ne_of_bne (List.all_eq_true.mp test.2.2.2 pair pairMember)⟩
            have outerFresh :
                ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
                  other.name ≠ inner.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
                    other.name ≠ innerFlag.fvarId.name ∧
                    ∀ pair ∈ inner.released, other.name ≠ pair.1.name := by
              intro other member
              have test := List.all_eq_true.mp outerOk other member
              simp only [Bool.and_eq_true, and_assoc] at test
              exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2.1, name_ne_of_bne test.2.2.1,
                fun pair pairMember =>
                  name_ne_of_bne (List.all_eq_true.mp test.2.2.2 pair pairMember)⟩
            have innerReuseFresh :
                ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
                  other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name := by
              intro other member
              have test := List.all_eq_true.mp innerReuseOk other member
              simp only [Bool.and_eq_true] at test
              exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2⟩
            have member : (inner.origin, layouts) ∈ shapes := by
              have same := List.find?_some foundShape
              simp only [beq_iff_eq] at same
              have found := List.mem_of_find?_eq_some foundShape
              rw [same] at found
              exact found
            have sized : ∀ layout ∈ layouts, layout.objectFields = inner.released.length + 1 :=
              fun layout layoutMember => by
                simpa using List.all_eq_true.mp sizedOk layout layoutMember
            have innerRestKept :
                ∀ id ∈ innerConsumed.foldl List.erase
                    (inner.masked ++ (sw.masked ++ owned).erase inner.origin),
                  id ∈ (sw.masked ++ owned).erase inner.origin :=
              fun id restMember => by simpa using List.all_eq_true.mp innerRestOk id restMember
            have innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1 :=
              fun y member => scalarSlotFits_sound (List.all_eq_true.mp innerScalars y member)
            have fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1 :=
              fun y member => scalarSlotFits_sound (List.all_eq_true.mp scalars y member)
            have entry :
                ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
                  ResetPositions sw.origin sw.released sw.masked indices state ∧
                  ObjectLocalsBoxed directContext (sw.masked ++ owned) state ∧
                  ResetFieldsShaped shapes state ∧
                  ObjectLocalsBoxed directContext (sw.masked ++ owned) state := by
              intro state held
              obtain ⟨covered, positions, boxed, shaped⟩ := implies state held
              rw [origin, maskedEq]
              exact ⟨covered, positions.of_released (by rw [names, releasedEq]), boxed, shaped,
                boxed⟩
            have bodyReady :
                CoveredJoinsReadyWith certified program runtime projectionIds primitives
                  directContext returnType caller signatures frame finalHeadroom true
                  (finalHeadroom + (budget - sw.masked.length - 1))
                  (CoveredFact frame (z.fvarId :: consumed.foldl List.erase
                    (innerZ.fvarId :: innerConsumed.foldl List.erase
                      (inner.masked ++ (sw.masked ++ owned).erase inner.origin))))
                  reuseJoin.value :=
              .cases (extra := fun _ => True)
                (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
                    decrementHeader lets literals constructors calls finalHeadroom valueReady body))
                (emitsNoJoins_sound joins) fun _ held => ⟨held, trivial⟩
            rw [spent]
            exact .resetNested (shapes := shapes) (boxedLocals := sw.masked ++ owned)
              (owned := owned) (indices := indices) (layouts := layouts)
              (count := inner.released.length + 1)
              (innerOwned := (sw.masked ++ owned).erase inner.origin)
              (innerPairs := (inner.masked.zip [index]).filter fun pair =>
                !(innerRsw.stores.map Prod.fst).contains pair.2)
              (pairs := (sw.masked.zip indices).filter fun pair =>
                !(rsw.stores.map Prod.fst).contains pair.2)
              rfl switch params typed declarationType (CasesLineReady.eq_of_isUInt8 checkType)
              releasedFresh checkReleased (names_ne_of_all checkOk) (names_ne_of_all tokenOk)
              (names_ne_of_all flagOk) (name_ne_of_bne distinct) guardedFresh value readValue
              readType member sized (List.isPerm_iff.mp positionsOk)
              (List.isPerm_iff.mp reorderOk) (fun _ owns => List.mem_of_mem_erase owns)
              (names_ne_of_all readOk) (name_ne_of_bne readTokenOk) (name_ne_of_bne readFlagOk)
              innerSwitch innerMaskedEq innerParams innerTyped innerDeclarationType
              (CasesLineReady.eq_of_isUInt8 innerCheckType) innerReleasedFresh
              innerCheckReleased (names_ne_of_all innerCheckOk) (names_ne_of_all innerTokenOk)
              (names_ne_of_all innerFlagOk) (name_ne_of_bne innerDistinct) outerFresh innerValue
              innerReuseSwitch innerTarget innerReuseParams
              (CasesLineReady.eq_of_isUInt8 innerFlagType) innerNonzero innerFits
              innerConsumedArgs innerConsumedTypes (List.isPerm_iff.mp innerSlow)
              (names_ne_of_all innerAllocOk) (fun _ kept => (List.mem_filter.mp kept).1)
              (List.isPerm_iff.mp innerStored) (List.isPerm_iff.mp innerFast)
              (names_ne_of_all innerZOk) innerReuseFresh (names_ne_of_all innerOwnedAllocOk)
              innerRestKept innerReuseValue reuseSwitch target reuseParams
              (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
              (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
              (fun _ kept => (List.mem_filter.mp kept).1) (List.isPerm_iff.mp stored)
              (List.isPerm_iff.mp fast) (names_ne_of_all zOk) entry bodyReady
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- A reset block that passes `checkResetHolderWith … scalar …`, at the premises of
`checkCoveredBody_sound`, is, from `finalHeadroom + budget` to `finalHeadroom` at every fact that
gives the covered fact of `x :: owned`, the positions `ResetPositions x released masked indices`
with the positions `pending` of `released`, no unboxed scalar in an object local of
`masked ++ owned`, and the layouts of the field locals `ResetFieldsShaped shapes`: at
`scalar = false`, `CoveredJoinsReadyWith`, by the constructor `resetReuseNestedHeld`, whose `let`s
are those of `holderBlock?` (`holderBlock?_some`) and a `HolderReads` (`holderReadsChecked_sound`),
and whose inner block runs the steps `ResetHeldReady` with no call before its reuse join point
(`holderInnerBlock?_some`);
at `scalar = true`, `CoveredScalarJoinsReadyWith`, by the constructor `resetHolderLiterals`, whose
`let`s are a `HolderScalarReads` (`holderScalarReadsChecked_sound`) and whose scalar literal, boxed
scalar and allocating constructor `let`s before the inner reuse join point are those of
`holderBlock?` (`JoinBodyReady.scalarLiteralValue_sound`, `boxedScalarLet_sound`,
`allocatingCtorLet_sound`). In both the steps before the
reuse join point of the block are `ResetHeldReady` (`resetHeldStepsWith_sound` at natural literals,
under the literal runtime header of `literals`). In both the count of holder fields comes from the
layouts of the holder (`HolderFields.of_shaped`) and the reuse body is `checkCoveredBody_sound`
within `budget` less the numbers of masked locals of both blocks and the costs of the steps, for
every final headroom, frame and fact. -/
theorem checkResetHolderWith_sound {scalar : Bool}
    {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId} {indices pending : List Nat}
    {shapes : List (FVarId × List ConstructorLayout)}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state ∧ ResetFieldsShaped shapes state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetHolderWith directContext call scalar budget fuel x owned masked indices pending
        shapes decl next = true) :
    (scalar = false →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom true (finalHeadroom + budget) fact
        (.jp decl next)) ∧
    (scalar = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom true (finalHeadroom + budget)
        fact (.jp decl next)) := by
  unfold checkResetHolderWith at checked
  split at checked
  · rename_i sw token flag reads innerDecl innerNext switch params found
    split at checked
    · rename_i inner innerToken innerFlag innerSwitch innerParams
      split at checked
      rotate_left
      · cases checked
      rename_i innerLets innerHeld innerCost innerReuse innerTypeName innerResultType
        innerDiscriminant innerAlternatives innerFound
      have innerBlock := holderInnerBlock?_some (certified := certified) (program := program)
        (runtime := runtime) (primitives := primitives) (directContext := directContext)
        (caller := caller) (Classical.choice literals.2.2) innerFound
      split at checked
      · rename_i holder layouts innerRsw innerZ foundShape innerReuseSwitch innerReuseParams
        split at checked
        · rename_i innerConsumed innerArguments
          split at checked
          · rename_i live cost reuseJoin typeName resultType discriminant alternatives foundSteps
            have stepsReady :=
              resetHeldStepsWith_sound (primitives := primitives)
                (fun _ => Classical.choice literals.2.2) calls foundSteps
            split at checked
            · rename_i rsw reuseSwitch
              split at checked
              · rename_i z consumed reuseParams arguments
                simp only [Bool.and_eq_true, and_assoc] at checked
                obtain ⟨origin, maskedLengths, maskedPerm, releasedEq, outerChecked, readsOk,
                  readsChecked, nonemptyOk, sizedOk, positionsOk, reorderOk, innerMaskedEq,
                  innerChecked, innerLiteralsOk, innerReadyOk,
                  innerDiscriminantEq, innerTarget, innerFlagType, innerReference, innerScalars,
                  innerSlow, innerAllocOk, innerStored, innerFast, innerZOk, innerReuseOk,
                  innerOwnedAllocOk, innerRestOk, discriminantEq, target, flagType, reference,
                  scalars, slow, allocOk, stored, fast, zOk, within, joins, body⟩ := checked
                simp only [beq_iff_eq] at origin maskedLengths releasedEq innerMaskedEq
                simp only [beq_iff_eq] at innerDiscriminantEq innerTarget discriminantEq target
                subst innerDiscriminantEq discriminantEq
                have value := holderBlock?_some found
                have innerNonzero :
                    ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 &&
                      innerRsw.info.ssize = 0) := by
                  simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true innerReference
                have nonzero :
                    ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0) := by
                  simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
                obtain ⟨innerConsumedArgs, innerConsumedTypes⟩ := objectArguments_sound
                  innerArguments
                obtain ⟨consumedArgs, consumedTypes⟩ := objectArguments_sound arguments
                have stripped : ∀ (lets : List (LetDecl .impure)) (code : Code .impure),
                    ReturnTypeReadiness.CodeReady directContext returnType
                        (lets.foldr (fun declaration code => .let declaration code) code) →
                      ReturnTypeReadiness.CodeReady directContext returnType code := by
                  intro lets code
                  induction lets with
                  | nil => exact id
                  | cons declaration lets tail => exact fun held => tail held.letDecl_next
                have valueReady :
                    ReturnTypeReadiness.CodeReady directContext returnType reuseJoin.value := by
                  have outer := ready.joinPoint_body
                  rw [value] at outer
                  have innerReady := (stripped reads _ outer).joinPoint_body
                  have blockReady :
                      ReturnTypeReadiness.CodeReady directContext returnType
                        (.jp innerReuse (.cases (.mk innerTypeName innerResultType
                          innerFlag.fvarId ⟨innerAlternatives⟩))) := by
                    cases scalar with
                    | true =>
                        rw [(innerBlock.1 rfl).1] at innerReady
                        exact stripped innerLets _ innerReady
                    | false => exact codeReady_of_resetHeldReady (innerBlock.2 rfl).2 innerReady
                  exact (codeReady_of_resetHeldReady stepsReady
                    blockReady.joinPoint_body).joinPoint_body
                obtain ⟨typed, declarationType, checkType, releasedFresh, checkReleased, checkOk,
                  tokenOk, flagOk, distinct, -⟩ := chainBlockChecked_sound outerChecked
                obtain ⟨innerTyped, innerDeclarationType, innerCheckType, innerReleasedFresh,
                  innerCheckReleased, innerCheckOk, innerTokenOk, innerFlagOk, innerDistinct,
                  outerFresh⟩ := chainBlockChecked_sound innerChecked
                have innerReuseFresh :
                    ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
                      other.name ≠ innerRsw.alloc.fvarId.name ∧
                        other.name ≠ innerZ.fvarId.name := by
                  intro other member
                  have test := List.all_eq_true.mp innerReuseOk other member
                  simp only [Bool.and_eq_true] at test
                  exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2⟩
                have member : (inner.origin, layouts) ∈ shapes := by
                  have same := List.find?_some foundShape
                  simp only [beq_iff_eq] at same
                  have found := List.mem_of_find?_eq_some foundShape
                  rw [same] at found
                  exact found
                have sized :
                    ∀ layout ∈ layouts,
                      layout.objectFields = (holderObjectReads reads).length +
                        inner.released.length :=
                  fun layout layoutMember => by
                    simpa using List.all_eq_true.mp sizedOk layout layoutMember
                have objectReads : scalar = false → holderObjectReads reads = reads := by
                  intro same
                  subst same
                  simp only [Bool.cond_false] at readsChecked
                  exact holderObjectReads_of_holderReadsChecked readsChecked
                have holderReads : scalar = false →
                    HolderReads inner.origin reads
                      ((holderObjectReads reads).map (fun declaration => (declaration.fvarId,
                        holderReadIndex declaration)) ++ inner.released) [] [] inner.released
                      inner.masked ((holderObjectReads reads).map holderReadIndex).reverse := by
                  intro same
                  have objects := objectReads same
                  subst same
                  simp only [Bool.cond_false] at readsChecked
                  have walked := holderReadsChecked_sound (released := inner.released)
                    (masked := []) (indices := []) readsChecked
                  simp only [List.append_nil] at walked
                  rw [innerMaskedEq, objects]
                  exact walked
                have scalarReads :
                    HolderScalarReads inner.origin reads
                      ((holderObjectReads reads).map (fun declaration => (declaration.fvarId,
                        holderReadIndex declaration)) ++ inner.released) [] [] inner.released
                      inner.masked ((holderObjectReads reads).map holderReadIndex).reverse := by
                  cases scalar with
                  | false => exact HolderScalarReads.ofReads (holderReads rfl)
                  | true =>
                      simp only [Bool.cond_true] at readsChecked
                      have walked := holderScalarReadsChecked_sound (released := inner.released)
                        (masked := []) (indices := []) readsChecked
                      simp only [List.append_nil] at walked
                      rw [innerMaskedEq]
                      exact walked
                have positions :
                    (((holderObjectReads reads).map (fun declaration => (declaration.fvarId,
                        holderReadIndex declaration)) ++ inner.released).map Prod.snd).Perm
                      (List.range ((holderObjectReads reads).length + inner.released.length)) := by
                  simp only [List.map_append, List.map_map, Function.comp_def]
                  exact List.isPerm_iff.mp positionsOk
                have readsNonempty : reads ≠ [] := fun same => by
                  simp [same] at nonemptyOk
                have innerRestKept :
                    ∀ id ∈ innerConsumed.foldl List.erase innerHeld,
                      id ∈ (sw.masked ++ owned).erase inner.origin :=
                  fun id restMember => by simpa using List.all_eq_true.mp innerRestOk id restMember
                have innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1 :=
                  fun y member => scalarSlotFits_sound (List.all_eq_true.mp innerScalars y member)
                have fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1 :=
                  fun y member => scalarSlotFits_sound (List.all_eq_true.mp scalars y member)
                have reordered := List.isPerm_iff.mp maskedPerm
                have swLengths :
                    sw.masked.length = (reorderedIndices masked indices sw.masked).length :=
                  (length_reorderedIndices ..).symm
                have maskedReorder : sw.masked.Perm masked := by
                  have firsts := reordered.map Prod.fst
                  rwa [List.map_fst_zip (Nat.le_of_eq swLengths),
                    List.map_fst_zip (Nat.le_of_eq maskedLengths)] at firsts
                have entry :
                    ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
                      ResetPositions sw.origin sw.released sw.masked
                        (reorderedIndices masked indices sw.masked) state ∧
                      ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
                      HolderFields inner.origin ((holderObjectReads reads).length +
                        inner.released.length) state := by
                  intro state held
                  obtain ⟨covered, positions, boxed, shaped⟩ := implies state held
                  rw [origin]
                  exact ⟨⟨covered, (positions.of_perm maskedLengths swLengths reordered).of_released
                      (by rw [names, releasedEq]),
                    boxed.subset fun id kept => by
                      rcases List.mem_append.mp kept with readMember | ownedMember
                      · exact List.mem_append_left _ (maskedReorder.mem_iff.mp readMember)
                      · exact List.mem_append_right _ ownedMember⟩,
                    HolderFields.of_shaped shaped member sized⟩
                have stripReady :
                    ReturnTypeReadiness.CodeReady directContext returnType
                      (bif scalar then ScalarSetChain.strip z.fvarId reuseJoin.value
                        else reuseJoin.value) := by
                  cases scalar with
                  | false => exact valueReady
                  | true =>
                      exact (ScalarSetChain.strip_chain z.fvarId reuseJoin.value).codeReady_tail
                        valueReady
                have stripJoins :
                    Direct.emitJoinPoints directContext
                        (bif scalar then ScalarSetChain.strip z.fvarId reuseJoin.value
                          else reuseJoin.value) = .ok [] := by
                  cases scalar with
                  | false => exact emitsNoJoins_sound joins
                  | true =>
                      exact (ScalarSetChain.emitJoinPoints_eq
                        (ScalarSetChain.strip_chain z.fvarId reuseJoin.value)).symm.trans
                          (emitsNoJoins_sound joins)
                have bodyReady :
                    CoveredJoinsReadyWith certified program runtime projectionIds primitives
                      directContext returnType caller signatures frame finalHeadroom true
                      (finalHeadroom +
                        (budget - sw.masked.length - inner.masked.length - cost - innerCost))
                      (CoveredFact frame (z.fvarId :: consumed.foldl List.erase live))
                      (bif scalar then ScalarSetChain.strip z.fvarId reuseJoin.value
                        else reuseJoin.value) :=
                  .cases (extra := fun _ => True)
                    (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
                        decrementHeader lets literals constructors calls finalHeadroom stripReady
                          body))
                    stripJoins fun _ held => ⟨held, trivial⟩
                refine ⟨fun same => ?_, fun same => ?_⟩
                · rw [same] at bodyReady
                  obtain ⟨rfl, innerPre⟩ := innerBlock.2 same
                  have spent : finalHeadroom + budget =
                      finalHeadroom +
                        (budget - sw.masked.length - inner.masked.length - cost - innerCost) +
                        cost + innerCost + inner.masked.length + sw.masked.length := by
                    have := of_decide_eq_true within
                    omega
                  rw [spent]
                  exact .resetReuseNestedHeld rfl (owned := owned)
                    (indices := (reorderedIndices masked indices sw.masked))
                    (count := (holderObjectReads reads).length + inner.released.length)
                    (innerOwned := (sw.masked ++ owned).erase inner.origin)
                    (innerIndices := ((holderObjectReads reads).map holderReadIndex).reverse)
                    (innerPairs :=
                      (inner.masked.zip ((holderObjectReads reads).map
                        holderReadIndex).reverse).filter
                      fun pair => !(innerRsw.stores.map Prod.fst).contains pair.2)
                    (pairs := (sw.masked.zip (reorderedIndices masked indices sw.masked)).filter
                      fun pair => !(rsw.stores.map Prod.fst).contains pair.2)
                    switch params typed declarationType checkType
                    releasedFresh checkReleased checkOk tokenOk
                    flagOk distinct reuseSwitch target
                      reuseParams
                    (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
                    (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
                    (fun _ kept => (List.mem_filter.mp kept).1) (List.isPerm_iff.mp stored)
                    (List.isPerm_iff.mp fast) (names_ne_of_all zOk) value (holderReads same)
                    readsNonempty positions
                    (fun declaration member =>
                      names_ne_of_all (List.all_eq_true.mp readsOk declaration member))
                    (List.isPerm_iff.mp reorderOk) innerSwitch innerParams innerTyped
                    innerDeclarationType innerCheckType
                    innerReleasedFresh innerCheckReleased innerCheckOk
                    innerTokenOk innerFlagOk
                    innerDistinct outerFresh innerPre innerReuseSwitch
                      innerTarget
                    innerReuseParams (CasesLineReady.eq_of_isUInt8 innerFlagType) innerNonzero
                    innerFits innerConsumedArgs innerConsumedTypes (List.isPerm_iff.mp innerSlow)
                    (names_ne_of_all innerAllocOk) (fun _ kept => (List.mem_filter.mp kept).1)
                    (List.isPerm_iff.mp innerStored) (List.isPerm_iff.mp innerFast)
                    (names_ne_of_all innerZOk) innerReuseFresh (names_ne_of_all innerOwnedAllocOk)
                    innerRestKept (by rw [same] at stepsReady; exact stepsReady)
                    (fun _ => literals.2.1) entry bodyReady
                · obtain ⟨innerValue, rfl, rfl⟩ := innerBlock.1 same
                  have spent : finalHeadroom + budget =
                      finalHeadroom + (budget - sw.masked.length - inner.masked.length - cost - 0) +
                        cost + inner.masked.length + sw.masked.length := by
                    have := of_decide_eq_true within
                    omega
                  rw [spent]
                  exact .resetHolderLiterals rfl (owned := owned)
                    (indices := (reorderedIndices masked indices sw.masked))
                    (count := (holderObjectReads reads).length + inner.released.length)
                    (innerOwned := (sw.masked ++ owned).erase inner.origin)
                    (innerIndices := ((holderObjectReads reads).map holderReadIndex).reverse)
                    (innerPairs :=
                      (inner.masked.zip ((holderObjectReads reads).map
                        holderReadIndex).reverse).filter
                      fun pair => !(innerRsw.stores.map Prod.fst).contains pair.2)
                    (pairs := (sw.masked.zip (reorderedIndices masked indices sw.masked)).filter
                      fun pair => !(rsw.stores.map Prod.fst).contains pair.2)
                    switch params typed declarationType checkType
                    releasedFresh checkReleased checkOk tokenOk
                    flagOk distinct reuseSwitch target
                      reuseParams
                    (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
                    (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
                    (fun _ kept => (List.mem_filter.mp kept).1) (List.isPerm_iff.mp stored)
                    (List.isPerm_iff.mp fast) (names_ne_of_all zOk) value scalarReads
                    readsNonempty positions
                    (fun declaration member =>
                      names_ne_of_all (List.all_eq_true.mp readsOk declaration member))
                    (List.isPerm_iff.mp reorderOk) innerSwitch innerParams innerTyped
                    innerDeclarationType innerCheckType
                    innerReleasedFresh innerCheckReleased innerCheckOk
                    innerTokenOk innerFlagOk
                    innerDistinct outerFresh innerValue
                    (fun declaration member => by
                      have checks := List.all_eq_true.mp innerLiteralsOk declaration member
                      simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc] at checks
                      obtain ⟨literal, tokensOk, innerTokenFresh, innerFlagFresh, ownedFresh⟩ :=
                        checks
                      refine ⟨?_, names_ne_of_all tokensOk, name_ne_of_bne innerTokenFresh,
                        name_ne_of_bne innerFlagFresh, names_ne_of_all ownedFresh⟩
                      rcases literal with literal | boxed | allocating
                      · exact Or.inl (JoinBodyReady.scalarLiteralValue_sound literal)
                      · obtain ⟨⟨index, valueShape, fit⟩, objectType⟩ := boxedScalarLet_sound boxed
                        exact Or.inr (Or.inl ⟨index, valueShape, fit, objectType⟩)
                      · exact Or.inr (Or.inr (allocatingCtorLet_sound allocating)))
                    innerReadyOk innerReuseSwitch innerTarget
                    innerReuseParams (CasesLineReady.eq_of_isUInt8 innerFlagType) innerNonzero
                    innerFits innerConsumedArgs innerConsumedTypes (List.isPerm_iff.mp innerSlow)
                    (names_ne_of_all innerAllocOk) (fun _ kept => (List.mem_filter.mp kept).1)
                    (List.isPerm_iff.mp innerStored) (List.isPerm_iff.mp innerFast)
                    (names_ne_of_all innerZOk) innerReuseFresh (names_ne_of_all innerOwnedAllocOk)
                    innerRestKept (by rw [same] at stepsReady; exact stepsReady) literals.2.1 entry
                    (ScalarSetChain.strip_chain z.fvarId reuseJoin.value)
                    (.inr (emitsNoJoins_sound joins)) (by rw [same] at bodyReady; exact bodyReady)
              · cases checked
            · cases checked
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- A reset block that passes `checkResetHolder`, at the premises of `checkCoveredBody_sound`, is
`CoveredJoinsReadyWith` from `finalHeadroom + budget` to `finalHeadroom` at every fact that gives
the covered fact of `x :: owned`, the positions `ResetPositions x released masked indices` with the
positions `pending` of `released`, no unboxed scalar in an object local of `masked ++ owned`, and
the layouts of the field locals `ResetFieldsShaped shapes`: `checkResetHolderWith_sound` at
`scalar = false`, for every final headroom, frame and fact. -/
theorem checkResetHolder_sound
    {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId} {indices pending : List Nat}
    {shapes : List (FVarId × List ConstructorLayout)}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state ∧ ResetFieldsShaped shapes state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetHolder directContext call budget fuel x owned masked indices pending shapes decl
        next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom true (finalHeadroom + budget) fact
      (.jp decl next) :=
  (checkResetHolderWith_sound includes decrementRefinement incrementHeader decrementHeader lets
    literals constructors calls finalHeadroom names implies ready checked).1 rfl

/-- A reset block that passes `checkResetChainWith … scalar …`, at the premises of
`checkCoveredBody_sound`, is, from `finalHeadroom + budget` to `finalHeadroom` at every fact that
gives the covered fact of `x :: owned`, the positions `ResetPositions x released masked indices`
with the positions `pending` of `released`, no unboxed scalar in an object local of
`masked ++ owned`, and the layouts of the field locals `ResetFieldsShaped shapes`: at
`scalar = false`, `CoveredJoinsReadyWith` by the constructor `resetReuseNestedChain`, whose holder
reads are a `HolderReads` (`holderReadsChecked_sound`); at `scalar = true`,
`CoveredScalarJoinsReadyWith` by the constructor `resetNestedChain`, whose holder reads are a
`HolderScalarReads` (`holderReadsCheckedWith_sound`). In both the chain is that of
`resetChainWith?_sound` (whose fact `HolderFields.of_shaped` and the layouts give), the reuse switch
that of `chainReuse?_some` and the body that of `checkCoveredBody_sound`, whose code is ready by
`NestedResetReadyWith.codeReady`, for every final headroom, frame and fact. -/
theorem checkResetChainWith_sound {scalar : Bool} {budget fuel : Nat} {x : FVarId}
    {owned masked : List FVarId} {indices pending : List Nat}
    {shapes : List (FVarId × List ConstructorLayout)} {decl : FunDecl .impure}
    {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state ∧ ResetFieldsShaped shapes state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetChainWith directContext call scalar budget fuel x owned masked indices pending
        shapes decl next = true) :
    (scalar = false →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom true (finalHeadroom + budget) fact
        (.jp decl next)) ∧
    (scalar = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom true (finalHeadroom + budget)
        fact (.jp decl next)) := by
  unfold checkResetChainWith at checked
  split at checked
  rotate_left
  · cases checked
  rename_i sw token flag reads innerDecl innerNext switch params found
  split at checked
  rotate_left
  · cases checked
  rename_i peek peekSwitch
  dsimp only at checked
  split at checked
  rotate_left
  · cases checked
  rename_i inner innerTotal innerHeld innerBody holders innerFound
  split at checked
  rotate_left
  · cases checked
  rename_i holder layouts bodyHeld body foundShape reuseFound
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
  obtain ⟨origin, maskedLengths, maskedPerm, releasedEq, blockChecked, readsChecked, nonemptyOk,
    innerMaskedEq, positionsOk, readsOk, holdersOk, reorderOk, sizedOk, within, joins,
    bodyOk⟩ := checked
  obtain ⟨typed, declarationType, discriminantType, releasedFresh, checkReleased, checkFresh,
    tokenFresh, flagFresh, distinct, -⟩ := chainBlockChecked_sound blockChecked
  obtain ⟨innerPre, innerShaped, innerWrite, innerErasure, innerBodyJoins, innerReady⟩ :=
    resetChainWith?_sound (certified := certified) (program := program) (runtime := runtime)
      (primitives := primitives) (caller := caller) (Classical.choice literals.2.2) innerFound
  obtain ⟨reuseJoin, typeName, resultType, alternatives, rsw, z, consumed, restOwned, pairs,
    rfl, rfl, rfl, reuseSwitch, target, reuseParams, flagType, nonzero, fits, consumedArgs,
    consumedTypes, slow, allocOk, kept, stored, fast, zOk, -, -, -⟩ := chainReuse?_some reuseFound
  have value := holderBlock?_some found
  have stripped : ∀ (lets : List (LetDecl .impure)) (code : Code .impure),
      ReturnTypeReadiness.CodeReady directContext returnType
          (lets.foldr (fun declaration code => .let declaration code) code) →
        ReturnTypeReadiness.CodeReady directContext returnType code := by
    intro lets code
    induction lets with
    | nil => exact id
    | cons declaration lets tail => exact fun held => tail held.letDecl_next
  have innerCode :
      ReturnTypeReadiness.CodeReady directContext returnType (.jp innerDecl innerNext) := by
    have outer := ready.joinPoint_body
    rw [value] at outer
    exact stripped _ _ outer
  have valueReady : ReturnTypeReadiness.CodeReady directContext returnType reuseJoin.value :=
    ((innerReady 0).codeReady innerCode).joinPoint_body
  have member : (inner.origin, layouts) ∈ shapes := by
    have same := List.find?_some foundShape
    simp only [beq_iff_eq] at same
    have found := List.mem_of_find?_eq_some foundShape
    rw [same] at found
    exact found
  have sized : ∀ layout ∈ layouts,
      layout.objectFields =
        (cond scalar (holderObjectReads reads) reads).length + inner.released.length :=
    fun layout layoutMember => by simpa using List.all_eq_true.mp sizedOk layout layoutMember
  have positions :
      (((cond scalar (holderObjectReads reads) reads).map
          (fun declaration => (declaration.fvarId, holderReadIndex declaration)) ++
        inner.released).map Prod.snd).Perm
        (List.range
          ((cond scalar (holderObjectReads reads) reads).length + inner.released.length)) := by
    simp only [List.map_append, List.map_map, Function.comp_def]
    exact List.isPerm_iff.mp positionsOk
  have reordered := List.isPerm_iff.mp maskedPerm
  have swLengths : sw.masked.length = (reorderedIndices masked indices sw.masked).length :=
    (length_reorderedIndices ..).symm
  have maskedReorder : sw.masked.Perm masked := by
    have firsts := reordered.map Prod.fst
    rwa [List.map_fst_zip (Nat.le_of_eq swLengths),
      List.map_fst_zip (Nat.le_of_eq maskedLengths)] at firsts
  have entry :
      ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
        ResetPositions sw.origin sw.released sw.masked
          (reorderedIndices masked indices sw.masked) state ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
        HolderFields inner.origin
          ((cond scalar (holderObjectReads reads) reads).length + inner.released.length) state ∧
          innerPre state := by
    intro state held
    obtain ⟨covered, positions, boxed, shaped⟩ := implies state held
    rw [origin]
    exact ⟨⟨covered, (positions.of_perm maskedLengths swLengths reordered).of_released
        (by rw [names, releasedEq]),
      boxed.subset fun id kept => by
        rcases List.mem_append.mp kept with readMember | ownedMember
        · exact List.mem_append_left _ (maskedReorder.mem_iff.mp readMember)
        · exact List.mem_append_right _ ownedMember⟩,
      HolderFields.of_shaped shaped member sized, innerShaped state shaped⟩
  have bodyReady :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom true
        (finalHeadroom + (budget - sw.masked.length - innerTotal))
        (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value :=
    .cases (extra := fun _ => True)
      (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
        decrementHeader lets literals constructors calls finalHeadroom valueReady bodyOk))
      (emitsNoJoins_sound joins) fun _ held => ⟨held, trivial⟩
  have spent : finalHeadroom + budget =
      finalHeadroom + (budget - sw.masked.length - innerTotal) + innerTotal +
        sw.masked.length := by
    have := of_decide_eq_true within
    omega
  rw [spent]
  have readsFresh := fun declaration inside =>
    names_ne_of_all (List.all_eq_true.mp readsOk declaration inside)
  have holderWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
      {value : CertiLean.Runtime.Value}, innerPre state →
      (∀ other ∈ sw.masked ++ owned, other.name ≠ localId.name) →
        innerPre (state.write localId value) :=
    fun holds fresh => innerWrite holds fun other inside =>
      fresh other (by simpa using List.all_eq_true.mp holdersOk other inside)
  refine ⟨fun same => ?_, fun same => ?_⟩
  · subst same
    simp only [Bool.cond_false] at innerMaskedEq
    have readsHeld := holderReadsChecked_sound (released := inner.released) (masked := [])
      (indices := []) readsChecked
    simp only [List.append_nil] at readsHeld
    rw [← innerMaskedEq] at readsHeld
    exact .resetReuseNestedChain rfl (owned := owned)
      (indices := reorderedIndices masked indices sw.masked)
      (count := reads.length + inner.released.length) switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value
      readsHeld (fun empty => by simp [empty] at nonemptyOk) positions readsFresh holderWrite
      innerErasure (List.isPerm_iff.mp reorderOk) (innerReady _) literals.2.1 reuseSwitch target
      reuseParams flagType nonzero fits consumedArgs consumedTypes slow allocOk kept stored fast
      zOk entry bodyReady
  · subst same
    simp only [Bool.cond_true] at innerMaskedEq
    obtain ⟨readsHeld, -⟩ :=
      holderReadsCheckedWith_sound (released := inner.released) readsChecked
    rw [← innerMaskedEq] at readsHeld
    exact .resetNestedChain rfl (owned := owned)
      (indices := reorderedIndices masked indices sw.masked)
      (count := (holderObjectReads reads).length + inner.released.length) switch params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh
      distinct value readsHeld (fun empty => by simp [empty] at nonemptyOk) positions readsFresh
      holderWrite innerErasure (List.isPerm_iff.mp reorderOk) (innerReady _) literals.2.1
      reuseSwitch target reuseParams flagType nonzero fits consumedArgs consumedTypes slow allocOk
      kept stored fast zOk entry bodyReady

/-- Field reads and a reset block that pass `checkResetPrefixWithDelete deletion boxes`, at the premises of
`checkCoveredBody_sound` and the facts that a tagged box needs (`TaggedBoxFacts`) when
`boxes = true`, are `CoveredJoinsReadyWith` from `finalHeadroom + budget` to
`finalHeadroom` at every fact that gives the covered fact of `x :: owned`, the positions
`ResetPositions x released masked indices` with the positions `pending` of `released`, no
unboxed scalar in an object local of `masked ++ owned`, the layouts `ResetFieldsShaped shapes` of
the locals read, and the shape `fields positions` of the value of `x` for the field layouts
`positions` that `fields` gives: each read is the constructor `projection`, whose premise
`factWrite` is `ResetPositions.write_entry` and `ResetFieldsShaped.write_read`, and the block is
`checkResetBlockAt_sound` or, when `resetCalls = true`, `checkResetNested_sound`,
`checkResetHolder_sound` or `checkResetChainWith_sound` at `scalar = false`, and, when
`deletion = true` too, `checkResetDecisionBlockAt_sound`, for every final headroom, frame and
fact. -/
theorem checkResetPrefixWithDelete_sound
    {deletion boxes resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned : List FVarId}
    {fields : Option (List (Nat × List ConstructorLayout))}
    (deleteHeader : deletion = true → Nonempty
      (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives) :
    ∀ {shapes : List (FVarId × List ConstructorLayout)} {masked : List FVarId}
      {indices pending : List Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)},
      released.map Prod.snd = pending →
      (∀ state, fact state → CoveredFact frame (x :: owned) state ∧
        ResetPositions x released masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state ∧
        ResetFieldsShaped shapes state ∧
        ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
          state.read x = some value → ObjectShape.Holds state.heap (.fields positions) value) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkResetPrefixWithDelete deletion boxes directContext call resetCalls budget fuel x owned fields shapes
          masked indices pending code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | shapes, masked, indices, pending, .let declaration next, fact, released, names, implies,
      ready, checked => by
      cases pending with
      | nil => simp [checkResetPrefixWithDelete] at checked
      | cons index pending =>
        simp only [checkResetPrefixWithDelete, Bool.and_eq_true] at checked
        obtain ⟨⟨⟨⟨valueChecked, objectType⟩, freshChecked⟩, shapesFresh⟩, nextChecked⟩ := checked
        cases released with
        | nil => cases names
        | cons pair released =>
          obtain ⟨pendingName, pairIndex⟩ := pair
          simp only [List.map_cons, List.cons.injEq] at names
          obtain ⟨same, names⟩ := names
          rw [same] at implies
          split at valueChecked
          · rename_i read objectId valueShape
            simp only [Bool.and_eq_true, beq_iff_eq] at valueChecked
            rw [valueChecked.1, valueChecked.2] at valueShape
            refine .projection valueShape objectType ?_
              (checkResetPrefixWithDelete_sound deleteHeader boxFacts
                (fact := fun state => CoveredFact frame (x :: owned) state ∧
                  ResetPositions x released (declaration.fvarId :: masked) (index :: indices)
                    state ∧
                  ObjectLocalsBoxed directContext ((declaration.fvarId :: masked) ++ owned) state ∧
                  ResetFieldsShaped (readShapes fields index declaration.fvarId shapes) state ∧
                  ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
                    state.read x = some value → ObjectShape.Holds state.heap (.fields positions)
                      value)
                names (fun _ held => held) ready.letDecl_next nextChecked)
            intro source object result held read projection
            obtain ⟨covered, positions, boxed, shaped, fieldsHeld⟩ := implies source held
            have entry := ResetPositions.write_entry ⟨covered, positions, boxed⟩
              (names_ne_of_all freshChecked) read projection
            have xName : x.name ≠ declaration.fvarId.name :=
              names_ne_of_all freshChecked x (by simp)
            exact ⟨entry.1, entry.2.1, entry.2.2,
              shaped.write_read (names_ne_of_all shapesFresh)
                (fun positions same => fieldsHeld positions same read) projection,
              fun positions same _ xRead => fieldsHeld positions same (by
                rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ xName] at xRead)⟩
          · cases valueChecked
  | _, _, _, _, .jp decl next, _, _, names, implies, ready, checked => by
      simp only [checkResetPrefixWithDelete, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with (((blockChecked | ⟨allowed, nestedChecked⟩) | ⟨allowed, holderChecked⟩) |
        ⟨allowed, chainChecked⟩) | ⟨⟨enabled, allowed⟩, decision⟩
      · exact checkResetBlockAt_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom boxFacts names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1⟩) ready blockChecked
      · subst allowed
        exact checkResetNested_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1, (implies state held).2.2.2.1⟩) ready nestedChecked
      · subst allowed
        exact checkResetHolder_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1, (implies state held).2.2.2.1⟩) ready holderChecked
      · subst allowed
        exact (checkResetChainWith_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1, (implies state held).2.2.2.1⟩) ready chainChecked).1 rfl
      · subst allowed
        exact checkResetDecisionBlockAt_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom (deleteHeader enabled)
          boxFacts names (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1⟩) ready decision
  | _, _, _, _, .jmp _ _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .cases _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .return _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .unreach _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .oset _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .uset _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .sset _ _ _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .setTag _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .inc _ _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .dec _ _ _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked
  | _, _, _, _, .del _ _, _, _, _, _, _, checked => by simp [checkResetPrefixWithDelete] at checked

/-- Without deletion the traversal needs no delete-header certificate. -/
theorem checkResetPrefixAt_sound
    {boxes resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned : List FVarId}
    {fields : Option (List (Nat × List ConstructorLayout))}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives) :
    ∀ {shapes : List (FVarId × List ConstructorLayout)} {masked : List FVarId}
      {indices pending : List Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)},
      released.map Prod.snd = pending →
      (∀ state, fact state → CoveredFact frame (x :: owned) state ∧
        ResetPositions x released masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state ∧
        ResetFieldsShaped shapes state ∧
        ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
          state.read x = some value → ObjectShape.Holds state.heap (.fields positions) value) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkResetPrefixAt boxes directContext call resetCalls budget fuel x owned fields shapes
          masked indices pending code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  checkResetPrefixWithDelete_sound (deletion := false) includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom nofun boxFacts

/-- `checkResetPrefixAt_sound` at `boxes = false`: field reads and a reset block that pass
`checkResetPrefix`, at the premises of `checkCoveredBody_sound`, are `CoveredJoinsReadyWith` from
`finalHeadroom + budget` to `finalHeadroom` at the same facts, for every final headroom, frame and
fact. -/
theorem checkResetPrefix_sound
    {resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned : List FVarId}
    {fields : Option (List (Nat × List ConstructorLayout))} :
    ∀ {shapes : List (FVarId × List ConstructorLayout)} {masked : List FVarId}
      {indices pending : List Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)},
      released.map Prod.snd = pending →
      (∀ state, fact state → CoveredFact frame (x :: owned) state ∧
        ResetPositions x released masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state ∧
        ResetFieldsShaped shapes state ∧
        ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
          state.read x = some value → ObjectShape.Holds state.heap (.fields positions) value) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkResetPrefix directContext call resetCalls budget fuel x owned fields shapes masked
          indices pending code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  checkResetPrefixAt_sound (boxes := false) includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom nofun

/-- **Soundness of `checkCoveredJoinsWithDelete`, for all programs.** At the premises of
`checkCoveredBody_sound` and the facts that a tagged box needs (`TaggedBoxFacts`) when
`boxes = true`, a body that passes `checkCoveredJoinsWithDelete deletion boxes … resetCalls whole` is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected` and `FieldShapes fieldLayoutsOf`
when `whole = true`, and `OwnedJoinsFact` when `whole = false`: with `whole = true`, each body that
emits no join point is `CoveredCasesReady.of_check` at the fact `ObjectsTagged`, which an object
field read keeps (`ObjectsTagged.write_projection`); with `whole = false`, it is
`checkCoveredBody_sound`. Each `cases` is the constructor `objectCases` (its discriminant has object
type, so it holds a constructor value by `ObjectsTagged`, or, with `whole = false`, as a local of
`owned`; each arm at `ScalarJoinsFact.select` or `OwnedJoinsFact.select`; a `switch` only when
`resetCalls = true`), or, when `resetCalls = true`, on a local of type `UInt8` emitted as an `if`,
the constructor `scalarCases` (each arm at the same fact), and the first field read of a reset
local is the constructor `projection`, whose premise `factWrite` is `ResetPositions.write_first`
(its field count by `fieldsSized_sound`, no unboxed scalar in an object local by
`OwnedJoinsFact.objectLocalsBoxed`), before
`checkResetPrefixAt_sound`; another field read (with `resetCalls = true` and `whole = true`) is the
constructor `projection` too, whose `factWrite` is `ScalarJoinsFact.write_field` and
`FieldShapes.write`. When `resetCalls = true`, a nonpersistent `inc` (with `whole = true`) is the
constructor `increment`, whose `transport` is `ScalarJoinsFact.increment` and
`FieldShapes.shapeStep`, and a nonpersistent single `dec x` with no known object count is the
constructor `decrement`, whose `live` is `DecrementReady.of_cascadeHeap`, and one with a known count
below `2 ^ 32` the constructor `decrementKnown`, whose `live` is `ReleaseReady.of_cascadeHeap`; the
`transport` of both is `OwnedJoinsFact.decrement`, before a body checked with `whole = false`; for
every final headroom, frame and fact. -/
theorem CoveredJoinsReady.of_checkWithDelete
    {deletion boxes resetCalls whole : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId}
    (deleteHeader : deletion = true → Nonempty
      (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives) :
    ∀ {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state → bif whole then
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state
        else OwnedJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJoinsWithDelete deletion boxes directContext call resetCalls whole budget shaped layoutsOf
          fieldLayoutsOf owned selected fuel code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | _, 0, _, _, _, _, checked => by simp [checkCoveredJoinsWithDelete] at checked
  | selected, fuel + 1, code, fact, implies, ready, checked => by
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
      simp only [checkCoveredJoinsWithDelete, Bool.or_eq_true] at checked
      rcases checked with joinsChecked | leafChecked
      · split at joinsChecked
        · rename_i typeName resultType discriminant alternatives
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at joinsChecked
          rcases joinsChecked with joinsChecked | scalarChecked
          rotate_left
          · obtain ⟨⟨⟨allowed, typeChecked⟩, route⟩, armsChecked⟩ := scalarChecked
            have discriminantType :
                directContext.localType discriminant = some ImpureType.uint8 := by
              split at typeChecked
              · rename_i type lookup
                rw [lookup, eq_of_isConstType typeChecked]
                rfl
              · cases typeChecked
            refine .scalarCases allowed discriminantType (by simpa using route)
              fun alternative member => ?_
            have codeReady :
                ReturnTypeReadiness.CodeReady directContext returnType alternative.getCode := by
              cases ready with
              | cases alternativesReady =>
                cases alternativesReady alternative member with
                | constructor hcode => exact hcode
                | default hcode => exact hcode
            exact CoveredJoinsReady.of_checkWithDelete deleteHeader boxFacts implies codeReady
              (armsChecked alternative member)
          obtain ⟨⟨⟨ownsDiscriminant, route⟩, objectChecked⟩, armsChecked⟩ := joinsChecked
          obtain ⟨type, lookup, objectType⟩ := objectTyped_sound objectChecked
          refine .objectCases lookup objectType (fun state _ held read => ?_)
            (fun isSwitch => by simpa [isSwitch] using route) fun alternative member => ?_
          · cases whole
            · exact (owns state held).tagged (by simpa using ownsDiscriminant) read lookup
                objectType
            · exact ObjectsTagged.locals (scalars rfl state held).1.tagged read lookup objectType
          · have codeReady :
                ReturnTypeReadiness.CodeReady directContext returnType alternative.getCode := by
              cases ready with
              | cases alternativesReady =>
                cases alternativesReady alternative member with
                | constructor hcode => exact hcode
                | default hcode => exact hcode
            cases whole
            · exact CoveredJoinsReady.of_checkWithDelete deleteHeader boxFacts (whole := false)
                (fun state held => OwnedJoinsFact.select (implies state held.1) held.2) codeReady
                (armsChecked alternative member)
            · exact CoveredJoinsReady.of_checkWithDelete deleteHeader boxFacts (whole := true)
                (fun state held => ⟨(scalars rfl state held.1).1.select held.2,
                  (scalars rfl state held.1).2⟩)
                codeReady (armsChecked alternative member)
        · rename_i declaration next
          split at joinsChecked
          · rename_i index x valueShape
            simp only [Bool.or_eq_true] at joinsChecked
            rcases joinsChecked with joinsChecked | readChecked
            rotate_left
            · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at readChecked
              obtain ⟨⟨⟨⟨⟨⟨-, entire⟩, objectType⟩, fresh⟩, unselected⟩, unclaimed⟩, nextChecked⟩ :=
                readChecked
              subst entire
              exact .projection valueShape objectType
                (fun held read projection =>
                  ⟨(scalars rfl _ held).1.write_field (scalars rfl _ held).2
                    (names_ne_of_all fresh)
                    (fun pair member => name_ne_of_bne (List.all_eq_true.mp unselected pair member))
                    read projection, (scalars rfl _ held).2.write unclaimed⟩)
                (CoveredJoinsReady.of_checkWithDelete deleteHeader boxFacts (whole := true)
                  (layoutsOf := layoutsAtField layoutsOf fieldLayoutsOf declaration.fvarId x index)
                  (fun _ held => held) ready.letDecl_next nextChecked)
            split at joinsChecked
            · rename_i layouts layoutsEq
              simp only [Bool.and_eq_true, and_assoc] at joinsChecked
              obtain ⟨ownedX, objectType, freshChecked, sizedChecked, positionsChecked,
                prefixChecked⟩ := joinsChecked
              have member : x ∈ owned := by simpa using ownedX
              have names :
                  ((resetPending fuel x next).map fun index => (x, index)).map Prod.snd =
                    resetPending fuel x next := by
                simp [List.map_map, Function.comp_def]
              refine .projection valueShape objectType ?_
                (checkResetPrefixWithDelete_sound includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors calls finalHeadroom deleteHeader boxFacts
                  (fact := fun state => CoveredFact frame (x :: owned.erase x) state ∧
                    ResetPositions x ((resetPending fuel x next).map fun index => (x, index))
                      [declaration.fvarId] [index] state ∧
                    ObjectLocalsBoxed directContext ([declaration.fvarId] ++ owned.erase x)
                      state ∧
                    ResetFieldsShaped
                      (readShapes (bif whole then fieldLayoutsOf x else none) index
                        declaration.fvarId []) state ∧
                    ∀ positions, (bif whole then fieldLayoutsOf x else none) = some positions →
                      ∀ ⦃value : CertiLean.Runtime.Value⦄, state.read x = some value →
                        ObjectShape.Holds state.heap (.fields positions) value)
                  names (fun _ held => held) ready.letDecl_next prefixChecked)
              intro source object result held read projection
              have joins := owns source held
              have fieldsHeld : ∀ positions,
                  (bif whole then fieldLayoutsOf x else none) = some positions →
                    ∀ ⦃value : CertiLean.Runtime.Value⦄, source.read x = some value →
                      ObjectShape.Holds source.heap (.fields positions) value := by
                intro positions claimed
                cases whole
                · cases claimed
                · exact (scalars rfl source held).2 claimed
              have xName : x.name ≠ declaration.fvarId.name :=
                name_ne_of_bne (List.all_eq_true.mp freshChecked x member)
              have first := ResetPositions.write_first (pending := x)
                (pairs := (resetPending fuel x next).map fun index => (x, index))
                ⟨joins.covered.1.perm (List.perm_cons_erase member), joins.covered.2.1,
                  joins.covered.2.2⟩
                (joins.objectLocalsBoxed.subset fun _ kept => List.mem_of_mem_erase kept)
                (fun _ xRead => joins.shapes member layoutsEq xRead)
                (fieldsSized_sound sizedChecked joins.chosen)
                (by simpa [List.map_map, Function.comp_def] using
                  List.isPerm_iff.mp positionsChecked)
                (fun other inList => names_ne_of_all freshChecked other (by
                  rcases List.mem_cons.mp inList with same | inErased
                  · rw [same]
                    exact member
                  · exact List.mem_of_mem_erase inErased))
                read projection
              exact ⟨first.1, first.2.1, first.2.2, ResetFieldsShaped.write_read (shapes := [])
                (fun _ member => nomatch member) (by simp)
                (fun positions same => fieldsHeld positions same read) projection,
                fun positions same _ xRead => fieldsHeld positions same (by
                  rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ xName] at xRead)⟩
            · cases joinsChecked
          · cases joinsChecked
        · rename_i x count check persistent next
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at joinsChecked
          obtain ⟨⟨⟨⟨⟨allowed, entire⟩, notPersistent⟩, small⟩, room⟩, nextChecked⟩ :=
            joinsChecked
          subst entire
          subst notPersistent
          have headroom : finalHeadroom + budget = finalHeadroom + (budget - count) + count := by
            omega
          rw [headroom]
          exact .increment allowed small
            (fun held read step fits => ⟨(scalars rfl _ held).1.increment read step fits,
              (scalars rfl _ held).2.shapeStep (ShapeStep.increment step)⟩)
            (CoveredJoinsReady.of_checkWithDelete deleteHeader boxFacts (whole := true) (budget := budget - count)
              (owned := List.replicate count x ++ owned) (fun _ held => held)
              (by cases ready; assumption) nextChecked)
        · rename_i x count check persistent knownObjects next
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at joinsChecked
          obtain ⟨⟨⟨⟨⟨allowed, single⟩, notPersistent⟩, fits⟩, ownedX⟩, nextChecked⟩ :=
            joinsChecked
          subst single
          subst notPersistent
          have member : x ∈ owned := by simpa using ownedX
          cases knownObjects with
          | none =>
              exact .decrement allowed
                (fun held => DecrementReady.of_cascadeHeap (owns _ held).covered.1 member
                  (owns _ held).covered.2.1 (owns _ held).covered.2.2)
                (fun held read step => OwnedJoinsFact.decrement (owns _ held) member read step)
                (CoveredJoinsReady.of_checkWithDelete deleteHeader boxFacts (whole := false) (owned := owned.erase x)
                  (fun _ held => held) (by cases ready; assumption) nextChecked)
          | some objects =>
              exact .decrementKnown allowed (by simpa using fits)
                (fun held read =>
                  CertiLean.Runtime.ReleaseReady.of_cascadeHeap (owns _ held).covered.1 member
                    read (owns _ held).covered.2.1 (owns _ held).covered.2.2)
                (fun held read step => OwnedJoinsFact.decrement (owns _ held) member read step)
                (CoveredJoinsReady.of_checkWithDelete deleteHeader boxFacts (whole := false) (owned := owned.erase x)
                  (fun _ held => held) (by cases ready; assumption) nextChecked)
        · rename_i decl next
          simp only [Bool.and_eq_true] at joinsChecked
          obtain ⟨⟨entire, allowed⟩, blockChecked⟩ := joinsChecked
          subst entire
          subst allowed
          split at blockChecked
          · rename_i sw _
            split at blockChecked
            · rename_i layouts layoutsEq
              simp only [Bool.and_eq_true, and_assoc] at blockChecked
              obtain ⟨ownedX, sizedChecked, positionsChecked, blockChecked⟩ := blockChecked
              have member : sw.origin ∈ owned := by simpa using ownedX
              exact checkResetBlockAt_ready includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors calls finalHeadroom boxFacts
                (released := sw.released) rfl
                (fun state held =>
                  ⟨⟨(owns state held).covered.1.perm (List.perm_cons_erase member),
                      (owns state held).covered.2.1, (owns state held).covered.2.2⟩,
                    fun heap => (heap rfl).elim
                      (ResetPositions.of_sized (scalars rfl state held).1 layoutsEq sizedChecked
                        (by simpa using List.isPerm_iff.mp positionsChecked)),
                    (owns state held).objectLocalsBoxed.subset
                      fun _ kept => List.mem_of_mem_erase kept⟩)
                ready.joinPoint_body blockChecked rfl rfl (.inl rfl)
            · cases blockChecked
          · cases blockChecked
        · cases joinsChecked
      · simp only [Bool.and_eq_true] at leafChecked
        obtain ⟨joins, leaf⟩ := leafChecked
        cases whole
        · have leaf : checkCoveredBody directContext call (fuel + 1) budget owned code = true :=
            leaf
          exact .cases (extra := fun _ => True)
            (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
              decrementHeader lets literals constructors calls finalHeadroom ready leaf))
            (emitsNoJoins_sound joins) fun state held => ⟨(owns state held).covered, trivial⟩
        · have leaf : checkCoveredCases directContext call budget owned shaped (fuel + 1) code =
              true := leaf
          exact .cases (extra := ObjectsTagged directContext)
            (CoveredCasesReady.of_check
              (fun _ _ _ _ held read lookup objectType => held.locals read lookup objectType)
              (fun _ _ _ _ _ held projection => held.write_projection projection) includes
              decrementRefinement incrementHeader decrementHeader lets literals constructors calls
              finalHeadroom ready leaf)
            (emitsNoJoins_sound joins) fun state held =>
              ⟨(owns state held).covered, (scalars rfl state held).1.tagged⟩

/-- Without deletion the traversal needs no delete-header certificate. -/
theorem CoveredJoinsReady.of_checkOnAt
    {boxes resetCalls whole : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId}
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives) :
    ∀ {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state → bif whole then
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state
        else OwnedJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJoinsOnAt boxes directContext call resetCalls whole budget shaped layoutsOf
          fieldLayoutsOf owned selected fuel code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  CoveredJoinsReady.of_checkWithDelete (deletion := false) includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom nofun boxFacts

/-- `CoveredJoinsReady.of_checkOnAt` at `boxes = false`: at the premises of
`checkCoveredBody_sound`, a body that passes `checkCoveredJoinsOn … resetCalls whole` is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at the same
facts, for every final headroom, frame and fact. -/
theorem CoveredJoinsReady.of_checkOn
    {resetCalls whole : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId} :
    ∀ {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state → bif whole then
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state
        else OwnedJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJoinsOn directContext call resetCalls whole budget shaped layoutsOf
          fieldLayoutsOf owned selected fuel code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  CoveredJoinsReady.of_checkOnAt (boxes := false) includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom nofun

/-- **Soundness of `checkCoveredJoins`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkCoveredJoinsWith … resetCalls` is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected`: `CoveredJoinsReady.of_checkOn`
at `whole = true` and no field layouts, whose `FieldShapes` holds at every state; for every final
headroom, frame and fact. -/
theorem CoveredJoinsReady.of_check
    {resetCalls : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} :
    ∀ {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJoinsWith directContext call resetCalls budget shaped layoutsOf owned selected
          fuel code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  fun implies => CoveredJoinsReady.of_checkOn includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom (whole := true)
    fun state held => ⟨implies state held, fun _ _ absent => nomatch absent⟩

/-- **Soundness of `checkCoveredJoins` at `JoinsFact`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkCoveredJoinsWith … resetCalls` is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives `JoinsFact` of `owned`, `layoutsOf` and `selected`: `CoveredJoinsReady.of_check`, as
`JoinsFact` gives `ScalarJoinsFact` (`JoinsFact.scalarJoinsFact`); for every final headroom, frame
and fact. -/
theorem checkCoveredJoins_sound
    {resetCalls : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {owned : List FVarId} :
    ∀ {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        JoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJoinsWith directContext call resetCalls budget shaped layoutsOf owned selected
          fuel code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  fun implies => CoveredJoinsReady.of_check includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom
    fun state held => (implies state held).scalarJoinsFact

/-- A `return x` of a local `x` of `owned` passes `checkCoveredJoins` (through `checkCoveredCases`
and `checkCoveredBody`), for every context, call check, budget, layouts, selected arms and fuel:
an instance of the premise `checked` of `checkCoveredJoins_sound`. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {x : FVarId} :
    checkCoveredJoins context call budget shaped layoutsOf [x] selected (fuel + 1) (.return x) =
      true := by
  have joins : Direct.emitJoinPoints context (.return x) = .ok [] := by
    simp only [Direct.emitJoinPoints]; rfl
  simp [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn,
    checkCoveredJoinsOnAt, checkCoveredJoinsWithDelete, emitsNoJoins, joins,
    checkCoveredCases, checkCoveredBody]

/-- A nonpersistent `inc x` before a body `next` that passes `checkCoveredJoins` with one more copy
of `x` owned passes it within a budget of one more, for every context, call check, budget, layouts,
owned locals, selected arms, fuel and `next`, through the `inc` clause (its rest may emit join
points, which the other branch, `emitsNoJoins`, rejects): an instance of the premise `checked` of
`CoveredJoinsReady.of_check` at an `inc`. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {owned : List FVarId}
    {selected : List (FVarId × CtorInfo)} {x : FVarId} {next : Code .impure}
    (checked : checkCoveredJoins context call budget shaped layoutsOf (x :: owned) selected fuel
      next = true) :
    checkCoveredJoins context call (budget + 1) shaped layoutsOf owned selected (fuel + 1)
      (.inc x 1 true false next) = true := by
  have rest : checkCoveredJoinsOn context call true true budget shaped layoutsOf (fun _ => none)
      (x :: owned) selected fuel next = true := checked
  simp only [checkCoveredJoinsOn, checkCoveredJoinsOnAt] at rest
  simp only [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn,
    checkCoveredJoinsOnAt, checkCoveredJoinsWithDelete]
  simp [rest]

/-- A nonpersistent single `dec x` with no known object count of a local `x` of `owned` before a
body `next` that passes `checkCoveredJoinsOn` with `whole = false` on the other owned locals and the
pairs of `selected` on them passes `checkCoveredJoins`, for every context, call check, budget,
layouts, owned locals, selected arms, fuel and `next`, through the `dec` clause: an instance of the
premise `checked` of `CoveredJoinsReady.of_checkOn` at a `dec`. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {owned : List FVarId}
    {selected : List (FVarId × CtorInfo)} {x : FVarId} {next : Code .impure}
    (checked : checkCoveredJoinsOn context call true false budget shaped layoutsOf (fun _ => none)
      owned (selected.filter fun pair => owned.elem pair.1) fuel next = true) :
    checkCoveredJoins context call budget shaped layoutsOf (x :: owned) selected (fuel + 1)
      (.dec x 1 true false none next) = true := by
  simp only [checkCoveredJoinsOn, checkCoveredJoinsOnAt] at checked
  simp only [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn,
    checkCoveredJoinsOnAt, checkCoveredJoinsWithDelete, List.erase_cons_head, checked]
  simp

/-- A nonpersistent `dec x` of the first of two owned locals before `return y` of the other passes
`checkCoveredJoins`, for every context, call check, budget, layouts, selected arms and fuel: the
`dec` clause, then `checkCoveredBody` at `whole = false` on `[y]`. An instance of the premise
`checked` of `CoveredJoinsReady.of_checkOn` at a `dec` with no premise left. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {x y : FVarId} :
    checkCoveredJoins context call budget shaped layoutsOf [x, y] selected (fuel + 2)
      (.dec x 1 true false none (.return y)) = true := by
  have joins : Direct.emitJoinPoints context (.return y) = .ok [] := by
    simp only [Direct.emitJoinPoints]; rfl
  simp [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn,
    checkCoveredJoinsOnAt, checkCoveredJoinsWithDelete, List.erase_cons_head,
    emitsNoJoins, joins, checkCoveredBody]

/-- A field read `let y := x.0` of object type, into a local `y` with no field layouts, of the
owned local `x` before `return x` passes `checkCoveredJoinsOn` with `resetCalls = true` and
`whole = true`, for every context, call check, budget, layouts, field layouts and fuel, through the
field read clause (the layouts of `x` may be unknown, so the reset branch need not hold): an
instance of the premise `checked` of `CoveredJoinsReady.of_checkOn` at a field read. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {x y : FVarId} {type : Expr} (objectType : Direct.isObjectType type = true)
    (distinct : (x != y) = true) (unclaimed : fieldLayoutsOf y = none) :
    checkCoveredJoinsOn context call true true budget shaped layoutsOf fieldLayoutsOf [x] []
      (fuel + 2) (.let ⟨y, `y, type, .oproj 0 x⟩ (.return x)) = true := by
  have joins : Direct.emitJoinPoints context (.return x) = .ok [] := by
    simp only [Direct.emitJoinPoints]; rfl
  simp [checkCoveredJoinsOn, checkCoveredJoinsOnAt, checkCoveredJoinsWithDelete, objectType, distinct, unclaimed, emitsNoJoins,
    joins,
    checkCoveredCases, checkCoveredBody]

/-- A nonpersistent single `dec x` with the known object count `2` of the first of two owned
locals before `return y` of the other passes `checkCoveredJoins`, for every context, call check,
budget, layouts, selected arms and fuel: the `dec` clause at a known count below `2 ^ 32`, then
`checkCoveredBody` at `whole = false` on `[y]`. An instance of the premise `checked` of
`CoveredJoinsReady.of_checkOn` at a `dec` with a known count. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {x y : FVarId} :
    checkCoveredJoins context call budget shaped layoutsOf [x, y] selected (fuel + 2)
      (.dec x 1 true false (some 2) (.return y)) = true := by
  have joins : Direct.emitJoinPoints context (.return y) = .ok [] := by
    simp only [Direct.emitJoinPoints]; rfl
  simp [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn,
    checkCoveredJoinsOnAt, checkCoveredJoinsWithDelete, List.erase_cons_head,
    emitsNoJoins, joins, checkCoveredBody]

end Sound

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
