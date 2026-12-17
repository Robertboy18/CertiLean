/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredJoinsFacts
import CertiLean.Simulation.Concrete.Body.HolderReadsCheck
import CertiLean.Simulation.Concrete.Body.HolderScalarReadsCheck
import CertiLean.Simulation.Concrete.Body.ResetCallsCheck
import CertiLean.Simulation.Concrete.Body.ResetHeldCheck
import CertiLean.Simulation.Concrete.Cases.Check
import CertiLean.Simulation.Concrete.Heap.CoveredScalarJoins

/-!
# The check of a chain of reset blocks nested at every depth

* `scalarSlotFits`, `scalarSlotFits_sound`: the check of the slot of a scalar store of the slow arm
  of a reuse switch.
* `chainBlockChecked`: the checks of the `isShared` switch of one reset block of a chain.
* `chainReuse?`: the reuse switch `jp reusejp z := body; cases f ...` of the token of a block of a
  chain, from the owned locals that reach it, with the owned locals and the code of its reuse body.
* `holderReadsCheckedWith_sound`: the field reads of a holder that pass `holderScalarReadsChecked`
  (when `scalar = true`) or `holderReadsChecked` are `HolderScalarReads` of their object reads, and
  read a scalar field only when `scalar = true`.
* `resetChainWith? … scalar …`: a chain of nested reset blocks, at most `depth` deep: the innermost
  block runs the steps of `resetHeldStepsWith` before its reuse switch; each enclosing block reads
  fields of a holder, object fields and, when `scalar = true`, scalar fields, and runs the chain of
  that holder at the positions of its object fields, whose reuse body is the reuse switch of the
  enclosing block. `resetChain?` is the case `scalar = false`.
* `resetChainWith?_sound`: a chain that passes `resetChainWith? … scalar …` is
  `NestedResetReadyWith … scalar …` from every headroom of its reuse body, at a fact that the
  layouts `ResetFieldsShaped shapes` of the holders give and that each write of a local named by no
  holder and each count erasure keep, for every program; `resetChain?_sound` is its case
  `scalar = false`.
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
    {directContext : Direct.Context}

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `scalarSlotFits slot`: the check of `ScalarSlotFits slot`, the slot of a scalar store of the
slow arm of a reuse switch: a `usize` slot within `UInt32.size`, and a scalar slot within
`UInt32.size` whose address is aligned for its type. -/
def scalarSlotFits : Option Source.Ownership.Slot → Bool
  | some (.usize index) => decide (index < UInt32.size)
  | some (.scalar wordIndex offset typeName) =>
      decide (8 * wordIndex + offset < UInt32.size) &&
        decide (Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment (.const typeName []) = 0)
  | none => false

/-- A slot that passes `scalarSlotFits` fits (`ScalarSlotFits`). -/
theorem scalarSlotFits_sound : ∀ {slot : Option Source.Ownership.Slot},
    scalarSlotFits slot = true → ScalarSlotFits slot
  | some (.usize _), checked => by
      simpa only [scalarSlotFits, ScalarSlotFits, decide_eq_true_eq] using checked
  | some (.scalar _ _ _), checked => by
      simpa only [scalarSlotFits, ScalarSlotFits, Bool.and_eq_true, decide_eq_true_eq] using
        checked
  | none, checked => by cases checked

/-- `chainBlockChecked context sw token flag others owned next`: the `isShared` switch `sw` of a
reset block with the token `token` and the flag `flag`, before the code `next`, on the owned locals
`owned` besides its origin, inside blocks whose locals are `others`: its arms are typed, a `let`
that `next` starts with and the result of `isShared` have type `UInt8`, the released locals are
none of the origin, the masked, owned and check locals, the check local is none of the masked and
owned locals, the token and the flag differ and are none of the origin, masked and owned locals,
and no local of `others` is the check local, the token, the flag or a released local. The locals
are compared by the UTF-8 bytes of their names. -/
def chainBlockChecked (context : Direct.Context) (sw : Source.Ownership.ResetSwitch)
    (token flag : FVarId) (others owned : List FVarId) (next : Code .impure) : Bool :=
  Source.Ownership.resetArmsTyped next &&
    (match next with
      | .let declaration _ => CasesLineReady.isUInt8 (some declaration.type)
      | _ => true) &&
    CasesLineReady.isUInt8 (context.localType sw.check) &&
    sw.released.all (fun pair => sw.origin != pair.1 &&
      (sw.masked ++ sw.origin :: owned).all (· != pair.1) && pair.1 != sw.check) &&
    (sw.masked ++ owned).all (· != sw.check) &&
    (sw.masked ++ sw.origin :: owned).all (· != token) &&
    (sw.masked ++ sw.origin :: owned).all (· != flag) &&
    token != flag &&
    others.all (fun other => other != sw.check && other != token && other != flag &&
      sw.released.all fun pair => other != pair.1)

/-- `chainBlockChecked` is sound: it gives the premises of the `isShared` switch of the two
constructors of `NestedResetReady`, with the locals of `others` fresh, for every context, switch,
token, flag, lists of locals and code. -/
theorem chainBlockChecked_sound {context : Direct.Context} {sw : Source.Ownership.ResetSwitch}
    {token flag : FVarId} {others owned : List FVarId} {next : Code .impure}
    (checked : chainBlockChecked context sw token flag others owned next = true) :
    Source.Ownership.resetArmsTyped next = true ∧
      (∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8) ∧
      context.localType sw.check = some ImpureType.uint8 ∧
      (∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
        ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name) ∧
      (∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name) ∧
      (∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name) ∧
      (∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.name) ∧
      (∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.name) ∧
      token.name ≠ flag.name ∧
      (∀ other ∈ others, other.name ≠ sw.check.name ∧ other.name ≠ token.name ∧
        other.name ≠ flag.name ∧ ∀ pair ∈ sw.released, other.name ≠ pair.1.name) := by
  simp only [chainBlockChecked, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨typed, nextType, checkType, releasedOk, checkOk, tokenOk, flagOk, distinct, othersOk⟩ :=
    checked
  refine ⟨typed, fun same => ?_, CasesLineReady.eq_of_isUInt8 checkType, fun pair member => ?_,
    fun pair member => ?_, names_ne_of_all checkOk, names_ne_of_all tokenOk,
    names_ne_of_all flagOk, name_ne_of_bne distinct, fun other member => ?_⟩
  · rw [same] at nextType
    exact Option.some.inj (CasesLineReady.eq_of_isUInt8 nextType)
  · have test := List.all_eq_true.mp releasedOk pair member
    simp only [Bool.and_eq_true] at test
    exact ⟨name_ne_of_bne test.1.1, names_ne_of_all test.1.2⟩
  · have test := List.all_eq_true.mp releasedOk pair member
    simp only [Bool.and_eq_true] at test
    exact name_ne_of_bne test.2
  · have test := List.all_eq_true.mp othersOk other member
    simp only [Bool.and_eq_true, and_assoc] at test
    exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2.1, name_ne_of_bne test.2.2.1,
      fun pair pairMember => name_ne_of_bne (List.all_eq_true.mp test.2.2.2 pair pairMember)⟩

/-- `chainReuse? context fuel sw token flag others owned indices held code`: when `code` is the
reuse switch `jp reusejp z := body; cases flag ...` of the token `token` of a reset block of the
switch `sw` whose field locals sit at `indices`, reached at the owned locals `held`: the owned
locals `z :: restOwned` and the code `body` of its reuse body, where `restOwned` is `held` without
the object arguments `consumed` of the reuse constructor. It checks that the reuse switch targets
`reusejp`, `flag` has type `UInt8`, the constructor has a runtime field and scalar slots that fit,
`held` is a reordering of `consumed ++ restOwned`, the stored positions with the kept field locals
are the fields of the switch, the stored locals with the kept field locals and `restOwned` are a
reordering of `held`, the allocation and `z` are fresh for `restOwned` and `others`, the allocation
is none of `owned`, and every local of `restOwned` is one of `owned`. -/
def chainReuse? (context : Direct.Context) (fuel : Nat) (sw : Source.Ownership.ResetSwitch)
    (token flag : FVarId) (others owned : List FVarId) (indices : List Nat)
    (held : List FVarId) : Code .impure → Option (List FVarId × Code .impure)
  | .jp reuseJoin (.cases (.mk _ _ discriminant ⟨alternatives⟩)) =>
    match Source.Ownership.reuseSwitchOf? fuel token alternatives, reuseJoin.params.toList with
    | some rsw, [z] =>
      match objectArguments context rsw.args with
      | some consumed =>
        let restOwned := consumed.foldl List.erase held
        let pairs := (sw.masked.zip indices).filter fun pair =>
          !(rsw.stores.map Prod.fst).contains pair.2
        if discriminant == flag && rsw.target == reuseJoin.fvarId &&
            CasesLineReady.isUInt8 (context.localType flag) &&
            decide (¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0)) &&
            rsw.scalars.all (fun y => scalarSlotFits y.1) &&
            held.isPerm (consumed ++ restOwned) &&
            restOwned.all (· != rsw.alloc.fvarId) &&
            (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).isPerm (List.range sw.size) &&
            (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).isPerm held &&
            restOwned.all (· != z.fvarId) &&
            others.all (fun other => other != rsw.alloc.fvarId && other != z.fvarId) &&
            owned.all (· != rsw.alloc.fvarId) &&
            restOwned.all (fun id => owned.elem id) then
          some (z.fvarId :: restOwned, reuseJoin.value)
        else none
      | none => none
    | _, _ => none
  | _ => none

/-- `chainReuse?` is sound: the code is the reuse switch of the token with the premises of the
reuse switch of the two constructors of `NestedResetReady`, for every context, fuel, switch,
token, flag, lists of locals and code. -/
theorem chainReuse?_some {context : Direct.Context} {fuel : Nat}
    {sw : Source.Ownership.ResetSwitch} {token flag : FVarId} {others owned : List FVarId}
    {indices : List Nat} {held : List FVarId} {code : Code .impure} {bodyHeld : List FVarId}
    {body : Code .impure}
    (found : chainReuse? context fuel sw token flag others owned indices held code =
      some (bodyHeld, body)) :
    ∃ (reuseJoin : FunDecl .impure) (typeName : Name) (resultType : Expr)
      (alternatives : List (Alt .impure)) (rsw : Source.Ownership.ReuseSwitch) (z : Param .impure)
      (consumed restOwned : List FVarId) (pairs : List (FVarId × Nat)),
      code = .jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩)) ∧
      bodyHeld = z.fvarId :: restOwned ∧ body = reuseJoin.value ∧
      Source.Ownership.reuseSwitchOf? fuel token alternatives = some rsw ∧
      rsw.target = reuseJoin.fvarId ∧ reuseJoin.params.toList = [z] ∧
      context.localType flag = some ImpureType.uint8 ∧
      ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0) ∧
      (∀ y ∈ rsw.scalars, ScalarSlotFits y.1) ∧
      rsw.args = consumed.map (fun id => (.fvar id : Arg .impure)) ∧
      (∀ id ∈ consumed, ∃ type, context.localType id = some type ∧
        Direct.isObjectType type = true) ∧
      held.Perm (consumed ++ restOwned) ∧
      (∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name) ∧
      (∀ pair ∈ pairs, pair ∈ sw.masked.zip indices) ∧
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size) ∧
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held ∧
      (∀ other ∈ restOwned, other.name ≠ z.fvarId.name) ∧
      (∀ other ∈ others, other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name) ∧
      (∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name) ∧
      (∀ id ∈ restOwned, id ∈ owned) := by
  unfold chainReuse? at found
  split at found
  · rename_i reuseJoin typeName resultType discriminant alternatives
    split at found
    · rename_i rsw z reuseSwitch reuseParams
      split at found
      rotate_left
      · cases found
      rename_i consumed arguments
      dsimp only at found
      split at found
      · rename_i checked
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
        obtain ⟨rfl, target, flagType, reference, scalars, slow, allocOk, stored, fast, zOk,
          othersOk, ownedOk, restOk⟩ := checked
        obtain ⟨consumedArgs, consumedTypes⟩ := objectArguments_sound arguments
        refine ⟨reuseJoin, typeName, resultType, alternatives, rsw, z, consumed, _, _, rfl, rfl,
          rfl, reuseSwitch, target, reuseParams, CasesLineReady.eq_of_isUInt8 flagType,
          by simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference,
          fun y member => scalarSlotFits_sound (List.all_eq_true.mp scalars y member),
          consumedArgs, consumedTypes, List.isPerm_iff.mp slow, names_ne_of_all allocOk,
          fun _ kept => (List.mem_filter.mp kept).1, List.isPerm_iff.mp stored,
          List.isPerm_iff.mp fast, names_ne_of_all zOk, fun other member => ?_,
          names_ne_of_all ownedOk, fun id member => by
            simpa using List.all_eq_true.mp restOk id member⟩
        have test := List.all_eq_true.mp othersOk other member
        simp only [Bool.and_eq_true] at test
        exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2⟩
      · cases found
    · cases found
  · cases found

/-- The field reads `lets` of a holder `x` that pass `holderScalarReadsChecked x []` when
`scalar = true` and `holderReadsChecked x []` when `scalar = false` are a `HolderScalarReads` of
`x` from the pairs of the locals and positions of their object reads (`holderObjectReads`)
followed by `released`, to `released`, the locals of their object reads in reverse order and their
positions in reverse order, and read a scalar field of `x` only when `scalar = true`
(`HolderReads.not_sproj`), for every holder, flag, pairs and list of `let`s. -/
theorem holderReadsCheckedWith_sound {x : FVarId} {released : List (FVarId × Nat)} {scalar : Bool}
    {lets : List (LetDecl .impure)}
    (checked :
      cond scalar (holderScalarReadsChecked x [] lets) (holderReadsChecked x [] lets) = true) :
    HolderScalarReads x lets
        ((holderObjectReads lets).map (fun declaration =>
          (declaration.fvarId, holderReadIndex declaration)) ++ released)
        [] [] released ((holderObjectReads lets).map (·.fvarId)).reverse
        ((holderObjectReads lets).map holderReadIndex).reverse ∧
      ((∃ declaration ∈ lets, ∃ wordIndex offset,
        declaration.value = .sproj wordIndex offset x) → scalar = true) := by
  cases scalar with
  | true =>
      have reads := holderScalarReadsChecked_sound (released := released) (masked := [])
        (indices := []) checked
      simp only [List.append_nil] at reads
      exact ⟨reads, fun _ => rfl⟩
  | false =>
      have reads := holderReadsChecked_sound (released := released) (masked := [])
        (indices := []) checked
      simp only [List.append_nil] at reads
      rw [holderObjectReads_of_holderReadsChecked checked]
      exact ⟨.ofReads reads, fun read => absurd read reads.not_sproj⟩

/-- `resetChainWith? context fuel scalar depth outerToken outerFlag outerMasked guarded indices
owned shapes code`: when `code` is a chain of nested reset blocks at most `depth` deep, whose field
locals sit at `indices`, on the owned locals `owned` besides the origin, inside a block with the
token `outerToken`, the flag `outerFlag` and the field locals `outerMasked` and inside blocks with
the locals `guarded`: its `isShared` switch, the headroom that the chain spends, the owned locals
and the code of its reuse body, and its holders. The block `jp resetjp t f := value; next` passes
`chainBlockChecked` (with the locals `outerToken :: outerFlag :: outerMasked ++ guarded`) and either
`value` is the steps of `resetHeldStepsWith` (with natural literals and no call) on the masked
locals of the block, the guarded and enclosing locals and the owned locals, before the reuse switch
of `t` (`chainReuse?`), at the cost of the steps and the masked locals, with no holder; or `value`
is the field reads `lets` of a holder `h` (`holderScalarReadsChecked` when `scalar = true`, else
`holderReadsChecked` with object reads only; at least one, none binding `t`, `f` or a guarded,
enclosing, masked or owned local) before a chain of `h` at the positions of the object reads
(`holderObjectReads`) in reverse order, at the token, flag and masked locals of this block and the
guarded locals with the enclosing and owned ones added, on the owned locals of this block without
`h`, whose field locals are the object reads in reverse order, whose holders are masked or owned
locals of this block, whose released positions with those of the object reads are the fields of the
layouts of `h` in `shapes`, and whose reuse body is the reuse switch of `t` (`chainReuse?`), at the
headroom of that chain and the masked locals, with `h` added to its holders. -/
def resetChainWith? (context : Direct.Context) (fuel : Nat) (scalar : Bool) :
    Nat → FVarId → FVarId → List FVarId → List FVarId → List Nat → List FVarId →
      List (FVarId × List ConstructorLayout) → Code .impure →
        Option (Source.Ownership.ResetSwitch × Nat × List FVarId × Code .impure × List FVarId)
  | 0, _, _, _, _, _, _, _, _ => none
  | depth + 1, outerToken, outerFlag, outerMasked, guarded, indices, owned, shapes, .jp decl next =>
    match Source.Ownership.resetSwitchOf? fuel decl next, decl.params.toList with
    | some sw, [token, flag] =>
      let others := outerToken :: outerFlag :: outerMasked ++ guarded
      let enclosing := (guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned
      if chainBlockChecked context sw token.fvarId flag.fvarId others owned next then
        match resetHeldStepsWith true context (fun _ _ => none) token.fvarId flag.fvarId
            (sw.masked ++ enclosing) [] (sw.masked ++ owned) decl.value with
        | (held, cost, rest) =>
          match chainReuse? context fuel sw token.fvarId flag.fvarId others owned indices held
              rest with
          | some (bodyHeld, body) => some (sw, cost + sw.masked.length, bodyHeld, body, [])
          | none =>
            match holderBlock? decl.value with
            | some (lets, innerDecl, innerNext) =>
              match Source.Ownership.resetSwitchOf? fuel innerDecl innerNext with
              | some peek =>
                let innerOwned := (sw.masked ++ owned).erase peek.origin
                match resetChainWith? context fuel scalar depth token.fvarId flag.fvarId
                    sw.masked enclosing ((holderObjectReads lets).map holderReadIndex).reverse
                    innerOwned shapes (.jp innerDecl innerNext) with
                | some (inner, innerTotal, innerHeld, innerBody, innerHolders) =>
                  match shapes.find? (·.1 == inner.origin),
                      chainReuse? context fuel sw token.fvarId flag.fvarId others owned indices
                        innerHeld innerBody with
                  | some (_, layouts), some (bodyHeld, body) =>
                    let objects := holderObjectReads lets
                    let count := objects.length + inner.released.length
                    if cond scalar (holderScalarReadsChecked inner.origin [] lets)
                          (holderReadsChecked inner.origin [] lets) && !lets.isEmpty &&
                        inner.masked == (objects.map (·.fvarId)).reverse &&
                        (objects.map holderReadIndex ++ inner.released.map Prod.snd).isPerm
                          (List.range count) &&
                        lets.all (fun declaration =>
                          (token.fvarId :: flag.fvarId :: (sw.masked ++ enclosing)).all
                            (· != declaration.fvarId)) &&
                        innerHolders.all (fun holder => (sw.masked ++ owned).elem holder) &&
                        (sw.masked ++ owned).isPerm (inner.origin :: innerOwned) &&
                        layouts.all (·.objectFields == count) then
                      some (sw, innerTotal + sw.masked.length, bodyHeld, body,
                        inner.origin :: innerHolders)
                    else none
                  | _, _ => none
                | none => none
              | none => none
            | none => none
      else none
    | _, _ => none
  | _ + 1, _, _, _, _, _, _, _, _ => none

/-- `resetChain? context fuel`: `resetChainWith? context fuel false`, a chain whose holders read
object fields only (`holderReadsChecked`). -/
def resetChain? (context : Direct.Context) (fuel : Nat) :
    Nat → FVarId → FVarId → List FVarId → List FVarId → List Nat → List FVarId →
      List (FVarId × List ConstructorLayout) → Code .impure →
        Option (Source.Ownership.ResetSwitch × Nat × List FVarId × Code .impure × List FVarId) :=
  resetChainWith? context fuel false

open CertiLean.CompCert.V318.Concrete.Laws in
/-- `resetChainWith? … scalar …` is sound, under the literal runtime header: a chain that passes it
is `NestedResetReadyWith … scalar …` at its switch, from every headroom `bodyHeadroom` of its reuse
body plus the headroom it spends, at a fact `pre` that `ResetFieldsShaped shapes` gives and that
each write of a local named by no holder of the chain and each count erasure keep, for every
program, runtime, primitives, context, generated function, depth, lists of locals and code: the
innermost block by `NestedResetReadyWith.held` (`resetHeldStepsWith_sound` at no call,
`chainReuse?_some`) at the fact `True`, each enclosing block by `NestedResetReadyWith.holder`
(`holderBlock?_some`, `holderReadsCheckedWith_sound`) at the fact `HolderFields h count` of its
holder (`HolderFields.of_shaped`, `HolderFields.write`, `HolderFields.of_countErasure`) and the fact
of the chain below it. -/
theorem resetChainWith?_sound {caller : Clight.Function}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    {fuel : Nat} {scalar : Bool} :
    ∀ {depth : Nat} {outerToken outerFlag : FVarId} {outerMasked guarded : List FVarId}
      {indices : List Nat} {owned : List FVarId} {shapes : List (FVarId × List ConstructorLayout)}
      {code : Code .impure} {sw : Source.Ownership.ResetSwitch} {total : Nat}
      {bodyHeld : List FVarId} {body : Code .impure} {holders : List FVarId},
      resetChainWith? directContext fuel scalar depth outerToken outerFlag outerMasked guarded
          indices owned shapes code = some (sw, total, bodyHeld, body, holders) →
        ∃ pre : CertiLean.Runtime.State → Prop,
          (∀ state, ResetFieldsShaped shapes state → pre state) ∧
          (∀ {state : CertiLean.Runtime.State} {localId : FVarId}
              {value : CertiLean.Runtime.Value}, pre state →
            (∀ other ∈ holders, other.name ≠ localId.name) → pre (state.write localId value)) ∧
          (∀ {state later : CertiLean.Runtime.State}, pre state → later.CountErasure state →
            pre later) ∧
          ∃ bodyJoins : JoinEnv → JoinEnv, ∀ bodyHeadroom,
            NestedResetReadyWith certified program runtime primitives directContext caller
              scalar (bodyHeadroom + total) outerToken outerFlag outerMasked guarded sw.origin
              sw.released sw.masked indices owned pre code bodyJoins bodyHeadroom bodyHeld body
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, found => by simp [resetChainWith?] at found
  | depth + 1, outerToken, outerFlag, outerMasked, guarded, indices, owned, shapes, code, sw,
      total, bodyHeld, body, holders, found => by
      cases code
      case jp decl next =>
        unfold resetChainWith? at found
        split at found
        rotate_left
        · cases found
        rename_i blockSw token flag switch params
        dsimp only at found
        split at found
        rotate_left
        · cases found
        rename_i blockChecked
        obtain ⟨typed, declarationType, discriminantType, releasedFresh, checkReleased, checkFresh,
          tokenFresh, flagFresh, distinct, othersFresh⟩ := chainBlockChecked_sound blockChecked
        have outerFresh := fun other member =>
          othersFresh other (List.mem_append_left guarded member)
        have guardedFresh := fun other member =>
          othersFresh other (List.mem_append_right (outerToken :: outerFlag :: outerMasked) member)
        generalize stepsEq : resetHeldStepsWith true directContext (fun _ _ => none) token.fvarId
          flag.fvarId
          (blockSw.masked ++ (guarded ++ outerToken :: outerFlag :: outerMasked ++ owned))
          [] (blockSw.masked ++ owned) decl.value = steps at found
        obtain ⟨held, cost, rest⟩ := steps
        dsimp only at found
        split at found
        · rename_i bodyHeld' body' reuseFound
          simp only [Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
          obtain ⟨reuseJoin, typeName, resultType, alternatives, rsw, z, consumed, restOwned, pairs,
            rfl, rfl, rfl, reuseSwitch, target, reuseParams, flagType, nonzero, fits, consumedArgs,
            consumedTypes, slow, allocOk, kept, stored, fast, zOk, reuseOthers, ownedAlloc,
            restKept⟩ := chainReuse?_some reuseFound
          have steps := resetHeldStepsWith_sound (certified := certified) (program := program)
            (runtime := runtime) (primitives := primitives) (caller := caller)
            (signatures := fun _ => none) (fun _ => header)
            CoveredCallsChecked.none stepsEq
          refine ⟨fun _ => True, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
            fun joins => (joins.insert decl).insert reuseJoin, fun bodyHeadroom => ?_⟩
          rw [← Nat.add_assoc]
          exact .held (headroom := bodyHeadroom) switch params typed declarationType
            discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
            outerFresh guardedFresh steps reuseSwitch target reuseParams flagType nonzero fits
            consumedArgs consumedTypes slow allocOk kept stored fast zOk
            (fun other member => reuseOthers other (List.mem_append_left guarded member))
            (fun other member => reuseOthers other
              (List.mem_append_right (outerToken :: outerFlag :: outerMasked) member))
            ownedAlloc restKept
        · split at found
          rotate_left
          · cases found
          rename_i lets innerDecl innerNext blockFound
          split at found
          rotate_left
          · cases found
          rename_i peek peekSwitch
          split at found
          rotate_left
          · cases found
          rename_i inner innerTotal innerHeld innerBody innerHolders innerFound
          split at found
          rotate_left
          · cases found
          rename_i holder layouts bodyHeld' body' foundShape reuseFound
          split at found
          rotate_left
          · cases found
          rename_i checked
          simp only [Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
          simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
          obtain ⟨readsChecked, nonemptyOk, innerMaskedEq, positionsOk, readsOk, holdersOk,
            reorderOk, sizedOk⟩ := checked
          obtain ⟨innerPre, innerShaped, innerWrite, innerErasure, innerBodyJoins, innerReady⟩ :=
            resetChainWith?_sound header innerFound
          obtain ⟨reuseJoin, typeName, resultType, alternatives, rsw, z, consumed, restOwned, pairs,
            rfl, rfl, rfl, reuseSwitch, target, reuseParams, flagType, nonzero, fits, consumedArgs,
            consumedTypes, slow, allocOk, kept, stored, fast, zOk, reuseOthers, ownedAlloc,
            restKept⟩ := chainReuse?_some reuseFound
          obtain ⟨reads, scalarAllowed⟩ :=
            holderReadsCheckedWith_sound (released := inner.released) readsChecked
          rw [← innerMaskedEq] at reads
          have member : (inner.origin, layouts) ∈ shapes := by
            have same := List.find?_some foundShape
            simp only [beq_iff_eq] at same
            have found := List.mem_of_find?_eq_some foundShape
            rw [same] at found
            exact found
          have sized : ∀ layout ∈ layouts,
              layout.objectFields = (holderObjectReads lets).length + inner.released.length :=
            fun layout layoutMember => by
              simpa using List.all_eq_true.mp sizedOk layout layoutMember
          have positions :
              (((holderObjectReads lets).map
                  (fun declaration => (declaration.fvarId, holderReadIndex declaration)) ++
                inner.released).map Prod.snd).Perm
                (List.range ((holderObjectReads lets).length + inner.released.length)) := by
            simp only [List.map_append, List.map_map, Function.comp_def]
            exact List.isPerm_iff.mp positionsOk
          refine ⟨fun state =>
              HolderFields inner.origin ((holderObjectReads lets).length + inner.released.length)
                state ∧
              innerPre state,
            fun state shaped =>
              ⟨HolderFields.of_shaped shaped member sized, innerShaped state shaped⟩,
            fun holds fresh => ⟨holds.1.write (fresh _ List.mem_cons_self),
              innerWrite holds.2 fun other inside => fresh other (List.mem_cons_of_mem _ inside)⟩,
            fun holds erasure => ⟨holds.1.of_countErasure erasure, innerErasure holds.2 erasure⟩,
            fun joins => (innerBodyJoins (joins.insert decl)).insert reuseJoin,
            fun bodyHeadroom => ?_⟩
          rw [← Nat.add_assoc]
          exact .holder (headroom := bodyHeadroom + innerTotal) switch params typed
            declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
            flagFresh distinct outerFresh guardedFresh (holderBlock?_some blockFound) reads
            scalarAllowed (fun empty => by simp [empty] at nonemptyOk) positions
            (fun declaration inside =>
              names_ne_of_all (List.all_eq_true.mp readsOk declaration inside))
            (fun holds fresh => innerWrite holds fun other inside =>
              fresh other (by simpa using List.all_eq_true.mp holdersOk other inside))
            innerErasure (List.isPerm_iff.mp reorderOk) reuseSwitch target reuseParams flagType
            nonzero fits consumedArgs consumedTypes slow allocOk kept stored fast zOk
            (fun other member => reuseOthers other (List.mem_append_left guarded member))
            (fun other member => reuseOthers other
              (List.mem_append_right (outerToken :: outerFlag :: outerMasked) member))
            ownedAlloc restKept (innerReady bodyHeadroom)
      all_goals simp [resetChainWith?] at found

open CertiLean.CompCert.V318.Concrete.Laws in
/-- `resetChain?` is sound, under the literal runtime header: a chain that passes it is
`NestedResetReady` at its switch, from every headroom `bodyHeadroom` of its reuse body plus the
headroom it spends, at a fact `pre` that `ResetFieldsShaped shapes` gives and that each write of a
local named by no holder of the chain and each count erasure keep, for every program, runtime,
primitives, context, generated function, depth, lists of locals and code:
`resetChainWith?_sound` at `scalar = false`. -/
theorem resetChain?_sound {caller : Clight.Function}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    {fuel : Nat} :
    ∀ {depth : Nat} {outerToken outerFlag : FVarId} {outerMasked guarded : List FVarId}
      {indices : List Nat} {owned : List FVarId} {shapes : List (FVarId × List ConstructorLayout)}
      {code : Code .impure} {sw : Source.Ownership.ResetSwitch} {total : Nat}
      {bodyHeld : List FVarId} {body : Code .impure} {holders : List FVarId},
      resetChain? directContext fuel depth outerToken outerFlag outerMasked guarded indices owned
          shapes code = some (sw, total, bodyHeld, body, holders) →
        ∃ pre : CertiLean.Runtime.State → Prop,
          (∀ state, ResetFieldsShaped shapes state → pre state) ∧
          (∀ {state : CertiLean.Runtime.State} {localId : FVarId}
              {value : CertiLean.Runtime.Value}, pre state →
            (∀ other ∈ holders, other.name ≠ localId.name) → pre (state.write localId value)) ∧
          (∀ {state later : CertiLean.Runtime.State}, pre state → later.CountErasure state →
            pre later) ∧
          ∃ bodyJoins : JoinEnv → JoinEnv, ∀ bodyHeadroom,
            NestedResetReady certified program runtime primitives directContext caller
              (bodyHeadroom + total) outerToken outerFlag outerMasked guarded sw.origin
              sw.released sw.masked indices owned pre code bodyJoins bodyHeadroom bodyHeld body :=
  fun found => resetChainWith?_sound (scalar := false) header found

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
