/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedValidate
public import CertiLean.Simulation.Concrete.Closure.OwnedSteps
public import CertiLean.Simulation.Concrete.Heap.Covered.Jumps
public import CertiLean.Simulation.Concrete.Jump.Check

import all Lean.Compiler.LCNF.Basic

/-!
# The check of covered bodies with jumps to enclosing join points

`checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel headroom owned code`
is a Boolean check of `CoveredJumpsReadyAt … scalarReads ownedAt roomAt` at the covered fact of the
owned locals `owned`, under the join declarations `joins` (innermost first, `JoinEnv.ofList`), from
the headroom `headroom` to the final headroom `final`, which the kernel evaluates in one pass over
the code with at most `fuel` nested nodes. It accepts a jump to a join point of `joins` that hands
it its owned locals (`jumpLeaf`), a join declaration whose body is checked at the owned locals and
the room of the join point, a field read of object type, a nonpersistent `inc`, a nonpersistent
single `dec` of an owned local, a `cases` on a byte emitted as an `if`, a `let` of an unboxed scalar
literal, a constructor before its chain of stores and, when `scalarReads = true`, a scalar field
read, each before checked code, and a body that emits no join point and passes `checkCoveredBody`.
The locals are compared by the UTF-8 bytes of their names (`OwnedLocals`, `Utf8.FVarId.bytesBEq`,
`Utf8.Name.bytesDecEq`).

* `CoveredJumpsReadyAt.of_jumpLeaf`: a jump that `jumpLeaf` accepts is the constructor `jump`.
* `CoveredJumpsReadyAt.of_checkOnAt`: at the premises of `checkCoveredBody_sound`, a code that the
  check accepts is `CoveredJumpsReadyAt … final … (JoinEnv.ofList joins) headroom
  (CoveredFact frame owned) code`, for every program, frame, map of owned locals, map of rooms,
  final headroom, headroom, owned locals and code.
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
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq

/-- `jumpLeaf ownedAt roomAt joins headroom owned code`: `code` is `jmp j args` to a join point `j`
of `joins` whose arguments are locals `ids`, where `ownedAt j` starts with the owned parameters of
`j`, followed by `outer`, `owned` holds the owned arguments and `outer` (the rest dropped), the
parameter names of `j` are distinct and differ from those of `outer`, and `roomAt j ≤ headroom`. -/
def jumpLeaf (ownedAt : FVarId → List FVarId) (roomAt : FVarId → Nat)
    (joins : List (FunDecl .impure)) (headroom : Nat) (owned : List FVarId) :
    Code .impure → Bool
  | .jmp fvarId arguments =>
      match JoinEnv.ofList joins fvarId, OwnedLocals.ofArguments arguments.toList with
      | some declaration, some ids =>
          let flags := declaration.params.toList.map (·.borrow)
          let parameters := CertiLean.Runtime.ownedArguments flags
            (declaration.params.toList.map (·.fvarId))
          let outer := (ownedAt declaration.fvarId).drop parameters.length
          ((ownedAt declaration.fvarId).take parameters.length == parameters) &&
            (OwnedLocals.takeAll (CertiLean.Runtime.ownedArguments flags ids ++ outer)
              owned).isSome &&
            decide (declaration.params.toList.map (·.fvarId.name)).Nodup &&
            declaration.params.toList.all (fun param => OwnedLocals.fresh param.fvarId outer) &&
            decide (roomAt declaration.fvarId ≤ headroom)
      | _, _ => false
  | _ => false

/-- `checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel headroom owned
code`,
with at most `fuel` nested nodes: a `jumpLeaf`; a `jp j := body; next` with `j` not bound by
`joins`, `1 + roomAt j < 2 ^ 31`, `body` checked at `roomAt j` and `ownedAt j`, and `next`, which
emits a join point, checked with `j :: joins`; a `let` to a local not in `owned` of a field read
`x.i` of object type, an unboxed scalar literal or, when `scalarReads = true`, a scalar field read
`sproj[n, k] x` at a scalar field type with `k` a multiple of the field's width and
`8 * n + k < 2 ^ 32`, before checked code; a `let` to a local not in `owned` of a constructor with a
field whose arguments are locals of object type (`objectArguments`, their copies consumed from
`owned` by `consumeOwned`), with no `size_t` field and fewer than eight scalar bytes when
`scalarReads = true`, before code that emits no join point and whose part after the front chain of
stores into the new local (`ScalarSetChain.strip`) is checked with the new local owned; a
nonpersistent `inc x n` with `n ≤ LEAN_RC_INC_MAX` and `n ≤ headroom` before code checked from
`headroom - n` with `n` more copies of `x` owned; a nonpersistent `dec x 1` with no known object
count of a local `x` of `owned` before code checked with `x` taken from `owned`; a `cases` on a
`UInt8` local emitted as an `if` whose arms are checked; or a body that emits no join point, with
`final ≤ headroom`, that passes `checkCoveredBody` within `headroom - final`. -/
def checkCoveredJumpsOnAt (scalarReads : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (ownedAt : FVarId → List FVarId) (roomAt : FVarId → Nat) (final : Nat) :
    List (FunDecl .impure) → Nat → Nat → List FVarId → Code .impure → Bool
  | _, 0, _, _, _ => false
  | joins, fuel + 1, headroom, owned, code =>
      jumpLeaf ownedAt roomAt joins headroom owned code ||
        (match code with
          | .jp declaration next =>
              (JoinEnv.ofList joins declaration.fvarId).isNone &&
                decide (1 + roomAt declaration.fvarId < 2 ^ 31) &&
                checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel
                  (roomAt declaration.fvarId) (ownedAt declaration.fvarId) declaration.value &&
                !JoinBodyReady.joinFreeArm context next &&
                checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final
                  (declaration :: joins) fuel headroom owned next
          | .let declaration next =>
              OwnedLocals.fresh declaration.fvarId owned &&
                ((match declaration.value with
                  | .oproj _ _ => Direct.isObjectType declaration.type
                  | .lit literal => isScalarLiteral literal
                  | .sproj wordIndex offset _ =>
                      scalarReads &&
                        match scalarFieldTypeOf? declaration.type with
                        | some fieldType =>
                            decide (offset % Memory.chunkSize
                                (ScalarSetRuntimeLayer.valueChunk fieldType) = 0) &&
                              decide (8 * wordIndex + offset < UInt32.size)
                        | none => false
                  | _ => false) &&
                checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel
                  headroom owned next ||
                match declaration.value with
                | .ctor info arguments =>
                    !(info.size == 0 && info.usize == 0 && info.ssize == 0) &&
                      (!scalarReads || (info.usize == 0 && decide (info.ssize < 8))) &&
                      JoinBodyReady.joinFreeArm context next &&
                      match objectArguments context arguments.toList with
                      | some ids =>
                          match CertiLean.Runtime.consumeOwned ids owned with
                          | some kept =>
                              checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final
                                joins fuel headroom (declaration.fvarId :: kept)
                                (ScalarSetChain.strip declaration.fvarId next)
                          | none => false
                      | none => false
                | _ => false)
          | .inc x count _ persistent next =>
              !persistent && decide (count ≤ 0x10000) && decide (count ≤ headroom) &&
                checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel
                  (headroom - count) (List.replicate count x ++ owned) next
          | .dec x count _ persistent knownObjects next =>
              count == 1 && !persistent && knownObjects.isNone &&
                match OwnedLocals.take x owned with
                | some kept =>
                    checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel
                      headroom kept next
                | none => false
          | .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
              JoinBodyReady.byteCheck context discriminant &&
                !caseAlternativesUseSwitch alternatives &&
                alternatives.all fun alternative =>
                  checkCoveredJumpsOnAt scalarReads context call ownedAt roomAt final joins fuel
                    headroom owned alternative.getCode
          | _ => false) ||
        (JoinBodyReady.joinFreeArm context code && decide (final ≤ headroom) &&
          checkCoveredBody context call (fuel + 1) (headroom - final) owned code)

/-- A jump that passes `jumpLeaf ownedAt roomAt joins headroom owned` is the constructor `jump` of
`CoveredJumpsReadyAt … ownedAt roomAt (JoinEnv.ofList joins) headroom (CoveredFact frame owned)`
(`OwnedLocals.perm_of_takeAll`), for every program, frame, final headroom and flags. -/
theorem CoveredJumpsReadyAt.of_jumpLeaf {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom : Nat} {resetCalls scalarReads : Bool}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat} {joins : List (FunDecl .impure)}
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (checked : jumpLeaf ownedAt roomAt joins headroom owned code = true) :
    CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
      (JoinEnv.ofList joins) headroom (CoveredFact frame owned) code := by
  unfold jumpLeaf at checked
  split at checked
  · rename_i fvarId arguments
    split at checked
    · rename_i declaration ids declared found
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
        Option.isSome_iff_exists] at checked
      obtain ⟨⟨⟨⟨joinOwned, dropped, reorder⟩, distinct⟩, fresh⟩, roomFits⟩ := checked
      exact .jump arguments declared (OwnedLocals.eq_of_ofArguments found)
        ((List.take_append_drop _ _).symm.trans (congrArg (· ++ _) joinOwned))
        (OwnedLocals.perm_of_takeAll reorder) distinct
        (fun other member param paramMember =>
          (OwnedLocals.ne_of_fresh (fresh param paramMember) other member).symm)
        roomFits
    · cases checked
  · cases checked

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

/-- **Soundness of `checkCoveredJumpsOnAt`, for all programs.** At the premises of
`checkCoveredBody_sound`, a code whose returns have the result representation and that passes
`checkCoveredJumpsOnAt scalarReads … finalHeadroom joins fuel headroom owned` is
`CoveredJumpsReadyAt … finalHeadroom resetCalls scalarReads ownedAt roomAt (JoinEnv.ofList joins)
headroom (CoveredFact frame owned)`, for every `resetCalls`: a jump is the constructor `jump`
(`OwnedLocals.perm_of_takeAll`), a join declaration `joinPoint`, a field read `projection`, a scalar
literal `scalarLiteral` (the literal keeps the state, `scalarLiteralLet_unnamed`) and a scalar field
read `scalarProjection`, each with the write of a fresh local (`OwnedLocalsCovered.write`), a
constructor `constructor` (`CoveredFact.constructorLet` at the boxed object locals of a typed state,
its stores `CoveredFact.scalarSet` and `CoveredFact.usizeSet`), an
`inc` the constructor `increment` (`OwnedLocalsCovered.increment`, its room from `CountsFit`), a
`dec` the constructor `decrement` (`DecrementReady.of_cascadeHeap`, `CoveredFact.decrement`), a
`cases` on a byte `scalarCases`, and a body that emits no join point the constructor `covered` of
`checkCoveredBody_sound`. -/
theorem CoveredJumpsReadyAt.of_checkOnAt {scalarReads resetCalls : Bool}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat} :
    ∀ {joins : List (FunDecl .impure)} {fuel headroom : Nat} {owned : List FVarId}
      {code : Code .impure},
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJumpsOnAt scalarReads directContext call ownedAt roomAt finalHeadroom joins fuel
          headroom owned code = true →
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
        (JoinEnv.ofList joins) headroom (CoveredFact frame owned) code
  | _, 0, _, _, _, _, checked => by simp [checkCoveredJumpsOnAt] at checked
  | joins, fuel + 1, headroom, owned, code, ready, checked => by
      simp only [checkCoveredJumpsOnAt, Bool.or_eq_true] at checked
      rcases checked with (jumped | stepped) | leaf
      · exact CoveredJumpsReadyAt.of_jumpLeaf jumped
      · split at stepped
        · rename_i declaration next
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at stepped
          obtain ⟨⟨⟨⟨fresh, bounded⟩, body⟩, joinsEmitted⟩, rest⟩ := stepped
          exact .joinPoint (Option.isNone_iff_eq_none.mp fresh) bounded
            (CoveredJumpsReadyAt.of_checkOnAt ready.joinPoint_body body)
            (fun none => by simp [JoinBodyReady.joinFreeArm, none] at joinsEmitted)
            (CoveredJumpsReadyAt.of_checkOnAt ready.joinPoint_next rest)
        · rename_i declaration next
          simp only [Bool.and_eq_true, Bool.or_eq_true] at stepped
          obtain ⟨fresh, ⟨value, rest⟩ | built⟩ := stepped
          rotate_left
          · have names := OwnedLocals.ne_of_fresh fresh
            split at built
            · rename_i info arguments valueShape
              simp only [Bool.and_eq_true] at built
              obtain ⟨⟨⟨reference, small⟩, noJoins⟩, built⟩ := built
              split at built
              · rename_i ids found
                split at built
                · rename_i kept consumed
                  obtain ⟨arguments_eq, objectTypes⟩ := objectArguments_sound found
                  have reorder := CertiLean.Runtime.consumeOwned_perm consumed
                  have reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) := by
                    simp at reference ⊢
                    omega
                  exact .constructor valueShape reference
                    (fun scalar => by simpa [scalar] using small)
                    (fun held typed evaluation =>
                      CoveredFact.constructorLet valueShape arguments_eq reference objectTypes
                        reorder
                        (fun other member =>
                          names other (reorder.symm.subset (List.mem_append_right _ member)))
                        held typed.objectLocalsBoxed evaluation)
                    (fun held step => held.scalarSet step) (fun held step => held.usizeSet step)
                    (JoinBodyReady.joinFreeArm_sound noJoins)
                    (CoveredJumpsReadyAt.of_checkOnAt
                      ((ScalarSetChain.strip_chain declaration.fvarId next).codeReady_tail
                        ready.letDecl_next) built)
                · cases built
              · cases built
            · cases built
          have nextReady :=
            CoveredJumpsReadyAt.of_checkOnAt (resetCalls := resetCalls) ready.letDecl_next rest
          have names := OwnedLocals.ne_of_fresh fresh
          split at value
          · rename_i index objectId valueShape
            exact .projection valueShape value
              (fun holds _ _ => ⟨holds.1.write names, holds.2.1.write _ _, holds.2.2.write _ _⟩)
              nextReady
          · rename_i literal valueShape
            have scalar := isScalarLiteral_sound value
            refine .scalarLiteral literals.2.1 valueShape scalar
              (fun holds evaluation => ?_) nextReady
            rw [valueShape] at evaluation
            obtain ⟨rfl, _⟩ :=
              CertiLean.Runtime.scalarLiteralLet_unnamed literals.2.1 scalar evaluation
            exact ⟨holds.1.write names, holds.2.1.write _ _, holds.2.2.write _ _⟩
          · rename_i wordIndex offset objectId valueShape
            simp only [Bool.and_eq_true] at value
            obtain ⟨reads, typed⟩ := value
            split at typed
            · rename_i fieldType found
              simp only [Bool.and_eq_true, decide_eq_true_eq] at typed
              exact .scalarProjection reads valueShape (scalarFieldTypeOf?_sound found) typed.1
                typed.2
                (fun holds _ => ⟨holds.1.write names, holds.2.1.write _ _, holds.2.2.write _ _⟩)
                nextReady
            · cases typed
          · cases value
        · rename_i objectId count check persistent next
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at stepped
          obtain ⟨⟨⟨rfl, small⟩, within⟩, rest⟩ := stepped
          have nextReady : ReturnTypeReadiness.CodeReady directContext returnType next := by
            cases ready
            assumption
          rw [show headroom = headroom - count + count from (Nat.sub_add_cancel within).symm]
          exact .increment small
            (fun holds read step fits =>
              ⟨holds.1.increment read step, holds.2.1.increment step,
                holds.2.2.increment step fun address object references _ lookup single => by
                  have room := fits address object lookup
                  rw [single] at room
                  exact room⟩)
            (CoveredJumpsReadyAt.of_checkOnAt nextReady rest)
        · rename_i objectId count check persistent knownObjects next
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            Option.isNone_iff_eq_none] at stepped
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rest⟩ := stepped
          have nextReady : ReturnTypeReadiness.CodeReady directContext returnType next := by
            cases ready
            assumption
          split at rest
          · rename_i kept taken
            have reorder := OwnedLocals.perm_of_take taken
            exact .decrement
              (fun holds => DecrementReady.of_cascadeHeap holds.1 (reorder.mem_iff.mpr (by simp))
                holds.2.1 holds.2.2)
              (fun holds read step => CoveredFact.decrement holds reorder read step)
              (CoveredJumpsReadyAt.of_checkOnAt nextReady rest)
          · cases rest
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
          exact CoveredJumpsReadyAt.of_checkOnAt codeReady (arms alternative member)
        · cases stepped
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at leaf
        obtain ⟨⟨noJoins, below⟩, body⟩ := leaf
        have run := checkCoveredBody_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors (frame := frame) calls finalHeadroom ready
          body
        rw [Nat.add_sub_of_le below] at run
        exact .covered (.cases (extra := fun _ => True) (.covered run)
          (JoinBodyReady.joinFreeArm_sound noJoins) fun _ held => ⟨held, trivial⟩)

end Sound

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
