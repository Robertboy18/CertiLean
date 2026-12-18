/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredJoinsFacts
import CertiLean.Simulation.Concrete.Body.HolderReadsCheck
import CertiLean.Simulation.Concrete.Body.HolderScalarReadsCheck
import CertiLean.Simulation.Concrete.Body.ResetChainCheck
import CertiLean.Simulation.Concrete.Body.ResetCallsCheck
import CertiLean.Simulation.Concrete.Body.ResetHeldCheck
import CertiLean.Simulation.Concrete.Cases.Check
import CertiLean.Simulation.Concrete.Heap.CoveredScalarJoins

/-!
# The functions of the check of a covered body whose object `cases` arms declare reset blocks

`checkCoveredJoinsOn` (with `checkCoveredJoinsWith` and `checkCoveredJoins`) and the checks of the
reset blocks it accepts (`checkResetPrefix`, `checkResetBlock`, `checkResetArmsBlock`,
`checkResetNested`, `checkResetHolderWith`, `checkResetHolder`, `checkResetChainWith`), with
`resetPending`, `resetLets`, `allocatingCtorLet` and `holderInnerBlock?` (`scalarSlotFits` and the
chain checks `resetChainWith?`, `chainReuse?` are in `Body.ResetChainCheck`), and the lemmas on them
that the soundness proofs use (`resetLets_sound`, `allocatingCtorLet_sound`,
`codeReady_of_resetHeldReady`, `holderInnerBlock?_some`, `NestedResetReadyWith.codeReady`).
`Body.CoveredJoinsCheck` describes the shape the check accepts and proves it sound for every
program.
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

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `resetPending fuel x code`: the field positions of `x` that the prefix of `code` reads with
`let y := x.i`, then the positions that the `isShared` switch after the join declaration that ends
the prefix releases (`Source.Ownership.resetSwitchOf?` at `fuel`). An oracle for
`checkCoveredJoins`, whose result is checked. -/
def resetPending (fuel : Nat) (x : FVarId) : Code .impure → List Nat
  | .let declaration next =>
      match declaration.value with
      | .oproj index objectId => if objectId == x then index :: resetPending fuel x next else []
      | _ => []
  | .jp decl next =>
      match Source.Ownership.resetSwitchOf? fuel decl next with
      | some sw => sw.released.map Prod.snd
      | none => []
  | _ => []

/-- `resetLets context token flag masked indices owned code`: the constructor and literal `let`s at
the head of `code`, the body of a `resetjp` join point with the parameters `token` and `flag`, with
the masked locals, their field indices and the owned locals after them, and the rest of `code`. A
`let y := ctor info xs` is taken when the constructor has a runtime field, the arguments `xs` are
locals of object type (`objectArguments`), `masked ++ owned` is a reordering of `xs` and the locals
that remain (`List.isPerm`), and `y` is none of the locals that remain, `token` or `flag`; the
locals that `xs` names are consumed, the masked locals it does not name keep their indices, and
`y` is owned after the owned locals that remain. A `let y := n` of a `Nat` literal below
`UInt32.size` at an object type, or of an unboxed scalar literal (`uint8` to `usize`) at no object
type, is taken when `y` is none of `masked ++ owned`, `token` or `flag`; `y` is owned in front of
the owned locals. A `let y := v` that passes `boxedScalarLet` (`◾` or a constructor without
runtime fields, of an index below `2 ^ 31`, at an object type) is taken first, on the same
condition and with the same lists. The first other code ends the list. The locals are
compared by the UTF-8 bytes of their names. -/
def resetLets (context : Direct.Context) (token flag : FVarId) :
    List FVarId → List Nat → List FVarId → Code .impure →
      List (LetDecl .impure) × List FVarId × List Nat × List FVarId × Code .impure
  | masked, indices, owned, .let declaration next =>
      if boxedScalarLet declaration && (masked ++ owned).all (· != declaration.fvarId) &&
          token != declaration.fvarId && flag != declaration.fvarId then
        let tail := resetLets context token flag masked indices (declaration.fvarId :: owned) next
        (declaration :: tail.1, tail.2)
      else
        match declaration.value with
        | .ctor info arguments =>
            match objectArguments context arguments.toList with
            | some consumed =>
                let kept := ((masked.zip indices).filter fun pair => !consumed.elem pair.1).unzip
                let owned₁ := owned.filter fun id => !consumed.elem id
                if decide (¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) &&
                    (masked ++ owned).isPerm (consumed ++ (kept.1 ++ owned₁)) &&
                    (kept.1 ++ owned₁).all (· != declaration.fvarId) &&
                    token != declaration.fvarId && flag != declaration.fvarId then
                  let tail := resetLets context token flag kept.1 kept.2
                    (declaration.fvarId :: owned₁) next
                  (declaration :: tail.1, tail.2)
                else ([], masked, indices, owned, .let declaration next)
            | none => ([], masked, indices, owned, .let declaration next)
        | .lit (.nat literal) =>
            if decide (literal < UInt32.size) && Direct.isObjectType declaration.type &&
                (masked ++ owned).all (· != declaration.fvarId) &&
                token != declaration.fvarId && flag != declaration.fvarId then
              let tail := resetLets context token flag masked indices (declaration.fvarId :: owned)
                next
              (declaration :: tail.1, tail.2)
            else ([], masked, indices, owned, .let declaration next)
        | .lit literal =>
            if isScalarLiteral literal && scalarLocal context declaration.fvarId &&
                (masked ++ owned).all (· != declaration.fvarId) &&
                token != declaration.fvarId && flag != declaration.fvarId then
              let tail := resetLets context token flag masked indices (declaration.fvarId :: owned)
                next
              (declaration :: tail.1, tail.2)
            else ([], masked, indices, owned, .let declaration next)
        | _ => ([], masked, indices, owned, .let declaration next)
  | masked, indices, owned, code => ([], masked, indices, owned, code)

/-- `resetLets` is sound: the `let`s it returns meet `ResetLets` from the lists it starts from to
the lists it returns, and `code` is those `let`s followed by the rest it returns, for every
context, pair of parameters, lists of locals and indices and code. -/
theorem resetLets_sound {context : Direct.Context} {token flag : FVarId} :
    ∀ {masked : List FVarId} {indices : List Nat} {owned : List FVarId} {code : Code .impure}
      {lets : List (LetDecl .impure)} {masked' : List FVarId} {indices' : List Nat}
      {owned' : List FVarId} {rest : Code .impure},
      resetLets context token flag masked indices owned code =
          (lets, masked', indices', owned', rest) →
        ResetLets context token flag lets masked indices owned masked' indices' owned' ∧
          code = lets.foldr (fun declaration code => .let declaration code) rest
  | masked, indices, owned, .let declaration next, lets, masked', indices', owned', rest,
      found => by
      unfold resetLets at found
      split at found
      · rename_i checks
        simp only [Bool.and_eq_true] at checks
        obtain ⟨⟨⟨boxed, fresh⟩, tokenFresh⟩, flagFresh⟩ := checks
        obtain ⟨⟨index, valueShape, fit⟩, objectType⟩ := boxedScalarLet_sound boxed
        simp only [Prod.mk.injEq] at found
        obtain ⟨lets_eq, second⟩ := found
        subst lets_eq
        obtain ⟨chain, code_eq⟩ := resetLets_sound (masked' := masked') (indices' := indices')
          (owned' := owned') (rest := rest) (Prod.ext rfl second)
        refine ⟨.boxed valueShape fit objectType (names_ne_of_all fresh)
          (name_ne_of_bne tokenFresh) (name_ne_of_bne flagFresh) chain, ?_⟩
        rw [List.foldr_cons, ← code_eq]
      split at found
      · rename_i info arguments valueShape
        split at found
        · rename_i consumed objects
          dsimp only at found
          split at found
          · rename_i checks
            simp only [Bool.and_eq_true] at checks
            obtain ⟨⟨⟨⟨reference, reorder⟩, fresh⟩, tokenFresh⟩, flagFresh⟩ := checks
            simp only [Prod.mk.injEq] at found
            obtain ⟨lets_eq, second⟩ := found
            subst lets_eq
            obtain ⟨chain, code_eq⟩ := resetLets_sound (masked' := masked') (indices' := indices')
              (owned' := owned') (rest := rest) (Prod.ext rfl second)
            obtain ⟨arguments_eq, objectTypes⟩ := objectArguments_sound objects
            have nonzero : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) := by
              simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
            refine ⟨.cons valueShape arguments_eq nonzero objectTypes
              (List.isPerm_iff.mp reorder) ?_ ?_ (names_ne_of_all fresh)
              (name_ne_of_bne tokenFresh) (name_ne_of_bne flagFresh) chain, ?_⟩
            · rw [List.zip_unzip]
              exact fun pair member => (List.mem_filter.mp member).1
            · simp
            · rw [List.foldr_cons, ← code_eq]
          · simp only [Prod.mk.injEq] at found
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
            exact ⟨.nil, rfl⟩
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
          exact ⟨.nil, rfl⟩
      · rename_i literal valueShape
        split at found
        · rename_i checks
          simp only [Bool.and_eq_true] at checks
          obtain ⟨⟨⟨⟨range, objectType⟩, fresh⟩, tokenFresh⟩, flagFresh⟩ := checks
          simp only [Prod.mk.injEq] at found
          obtain ⟨lets_eq, second⟩ := found
          subst lets_eq
          obtain ⟨chain, code_eq⟩ := resetLets_sound (masked' := masked') (indices' := indices')
            (owned' := owned') (rest := rest) (Prod.ext rfl second)
          refine ⟨.natural valueShape (of_decide_eq_true range) objectType (names_ne_of_all fresh)
            (name_ne_of_bne tokenFresh) (name_ne_of_bne flagFresh) chain, ?_⟩
          rw [List.foldr_cons, ← code_eq]
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
          exact ⟨.nil, rfl⟩
      · rename_i literal _ valueShape
        split at found
        · rename_i checks
          simp only [Bool.and_eq_true] at checks
          obtain ⟨⟨⟨⟨scalarLiteral, localScalar⟩, fresh⟩, tokenFresh⟩, flagFresh⟩ := checks
          simp only [Prod.mk.injEq] at found
          obtain ⟨lets_eq, second⟩ := found
          subst lets_eq
          obtain ⟨chain, code_eq⟩ := resetLets_sound (masked' := masked') (indices' := indices')
            (owned' := owned') (rest := rest) (Prod.ext rfl second)
          refine ⟨.scalar valueShape (isScalarLiteral_sound scalarLiteral)
            (scalarLocal_sound localScalar) (names_ne_of_all fresh) (name_ne_of_bne tokenFresh)
            (name_ne_of_bne flagFresh) chain, ?_⟩
          rw [List.foldr_cons, ← code_eq]
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
          exact ⟨.nil, rfl⟩
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
        exact ⟨.nil, rfl⟩
  | _, _, _, .fun .., _, _, _, _, _, found
  | _, _, _, .jp .., _, _, _, _, _, found
  | _, _, _, .jmp .., _, _, _, _, _, found
  | _, _, _, .cases .., _, _, _, _, _, found
  | _, _, _, .return .., _, _, _, _, _, found
  | _, _, _, .unreach .., _, _, _, _, _, found
  | _, _, _, .oset .., _, _, _, _, _, found
  | _, _, _, .uset .., _, _, _, _, _, found
  | _, _, _, .sset .., _, _, _, _, _, found
  | _, _, _, .setTag .., _, _, _, _, _, found
  | _, _, _, .inc .., _, _, _, _, _, found
  | _, _, _, .dec .., _, _, _, _, _, found
  | _, _, _, .del .., _, _, _, _, _, found => by
      simp only [resetLets, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
      exact ⟨.nil, rfl⟩

/-- The check of a reset block
`jp resetjp t f := (lets; steps; jp reusejp z := body; cases f ...); next`
of the reset local `x`, after the field reads of the masked locals `masked` at the positions
`indices`, with the positions `pending` not read, on the owned locals `owned` besides `x`: the
`isShared` switch `sw` of `Source.Ownership.resetSwitchOf?` at `fuel` tests `x`, its slow arm
increments `masked` and its fast arm releases `pending`; the constructor and literal `let`s `lets`
are those of `resetLets` from `masked`, `indices` and `owned` to `masked'`, `indices'` and `owned'`;
when `resetCalls = true`, the call `let`s, boxed scalar `let`s and releases `steps` are those of
`resetHeldStepsAt false boxes` from `masked' ++ owned'`, with the locals of `lets` counted, to the
owned locals `live` at the summed callee cost
`cost` (otherwise there is none, `live` is `masked' ++ owned'` and `cost` is 0); the flag `f` is
the discriminant of the reuse switch `rsw` of `Source.Ownership.reuseSwitchOf?`, whose allocation
takes object locals (`objectArguments`) and whose scalar stores fit their slots (`scalarSlotFits`);
the names are fresh; the owned locals of both arms are reorderings of `live` (`List.isPerm`); and
`body` emits no join point and passes `checkCoveredBody` on `z` and the owned locals left by the
allocation within `budget` less the number of increments and less `cost`, after the front chain
of stores into `z` (`ScalarSetChain.strip`) when `resetCalls = true`. When `boxes = true` the
steps may also box a scalar into a tagged box; `checkResetBlock` is the case `boxes = false`. -/
def checkResetBlockAt (boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId)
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
                emitsNoJoins context reuseJoin.value &&
                checkCoveredBody context call fuel (budget - sw.masked.length - cost)
                  (z.fvarId :: restOwned)
                  (bif resetCalls then ScalarSetChain.strip z.fvarId reuseJoin.value
                    else reuseJoin.value)
          | _, _ => false
      | none => false
    | _ => false
  | _, _ => false

/-- `checkResetBlock`: `checkResetBlockAt` with no tagged box step (`boxes = false`), whose steps
are those of `resetHeldSteps`. -/
def checkResetBlock (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId)
    (indices pending : List Nat)
    (decl : FunDecl .impure) (next : Code .impure) : Bool :=
  checkResetBlockAt false context call resetCalls budget fuel x owned masked indices pending decl
    next

/-- Check a reuse leaf with the existing field-position and ownership checker. There is no
enclosing reset, so its other protected locals are empty. -/
def checkHeldReuseLeaf (context : Direct.Context) (fuel : Nat) (sw : Source.Ownership.ResetSwitch)
    (token flag : FVarId) (indices : List Nat)
    (body : FVarId → List FVarId → Code .impure → Bool) (held : List FVarId)
    (code : Code .impure) : Bool :=
  match chainReuse? context fuel sw token flag [] held indices held code with
  | some (param :: rest, tail) => body param rest tail
  | some ([], _) | none => false

/-- Check a reset whose body branches directly to reuse or deletion. Each arm inherits the
remaining budget at the split and must return without emitting further join points. -/
def checkResetDecisionBlockAt (boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId) (indices pending : List Nat)
    (decl : FunDecl .impure) (next : Code .impure) : Bool :=
  match Source.Ownership.resetSwitchOf? fuel decl next, decl.params.toList with
  | some sw, [token, flag] =>
      sw.origin == x && sw.masked == masked && sw.released.map Prod.snd == pending &&
        decide (sw.masked.length ≤ budget) &&
        chainBlockChecked context sw token.fvarId flag.fvarId [] owned next &&
        checkResetDecision boxes context call token.fvarId flag.fvarId sw.masked
          (fun live room => checkHeldReuseLeaf context fuel sw token.fvarId flag.fvarId indices
            (fun param rest tail => emitsNoJoins context tail && checkCoveredBody context call fuel
              room (param :: rest) (ScalarSetChain.strip param tail)) live)
          (fun live room body => emitsNoJoins context body &&
            checkCoveredBody context call fuel room live body)
          fuel [] (sw.masked ++ owned) (budget - sw.masked.length) decl.value
  | _, _ => false

/-- The check of a reset block `jp resetjp t f := (jp keepjp := value; jp deletejp := arms); next`
of the reset local `x` as in `checkResetBlock` at `resetCalls = true`, whose join points take no
parameter and differ, whose `arms` pass `checkResetArms` on `t`, `keepjp` and `deletejp`, whose
`value` passes `checkResetBlock` in place of the body of `resetjp`, and whose `deletejp` body
emits no join point and passes `checkCoveredBody` on `masked ++ owned` within `budget` less the
number of masked locals, at the tagged box flag `boxes` of `checkResetBlockAt`
(`checkResetArmsBlock` is the case `boxes = false`). -/
def checkResetArmsBlockAt (boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId) (indices pending : List Nat)
    (decl : FunDecl .impure) (next : Code .impure) : Bool :=
  match decl.value, decl.params.toList with
  | .jp keepJoin (.jp deleteJoin arms), [token, _] =>
      keepJoin.params.toList.isEmpty && deleteJoin.params.toList.isEmpty &&
        keepJoin.fvarId != deleteJoin.fvarId &&
        checkResetArms context token.fvarId keepJoin.fvarId deleteJoin.fvarId fuel arms &&
        emitsNoJoins context deleteJoin.value &&
        checkCoveredBody context call fuel (budget - masked.length) (masked ++ owned)
          deleteJoin.value &&
        checkResetBlockAt boxes context call true budget fuel x owned masked indices pending
          (.mk decl.fvarId decl.binderName decl.params decl.type keepJoin.value) next
  | _, _ => false

/-- `checkResetArmsBlock`: `checkResetArmsBlockAt` with no tagged box step (`boxes = false`). -/
def checkResetArmsBlock (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId) (indices pending : List Nat)
    (decl : FunDecl .impure) (next : Code .impure) : Bool :=
  checkResetArmsBlockAt false context call budget fuel x owned masked indices pending decl next

/-- The check of a reset block whose body resets a field local, the block
`jp resetjp t f := (let y := x'.i; jp resetjp' t' f' := (jp reusejp' z' := (jp reusejp z := body;
cases f ...); cases f' ...); next'); next` of the reset local `x`, after the field reads of the
masked locals `masked` at the positions `indices`, with the positions `pending` not read, on the
owned locals `owned` besides `x`, where the pairs `shapes` give layouts of field locals: the
`isShared` switch `sw` of `Source.Ownership.resetSwitchOf?` at `fuel` tests `x`, its slow arm
increments `masked` and its fast arm releases `pending`; the read `let y := x'.i` of object type
reads a local `x'` of `shapes` whose layouts all have the object fields of `i` and of the positions
that the inner `isShared` switch `inner` (on the join point `resetjp'` with the parameters `t'` and
`f'`) releases, and that reorders with the other locals of `masked ++ owned` (`List.isPerm`); the
inner switch tests `x'` and increments `y` only; the flag `f'` is the discriminant of the inner
reuse switch of `Source.Ownership.reuseSwitchOf?` on `t'`, whose target `reusejp'` takes one
parameter `z'` and holds the enclosing reuse switch on `f` and `t`, whose target is `reusejp`; both
allocations take object locals (`objectArguments`) and their scalar stores fit their slots
(`scalarSlotFits`); the names are fresh, the locals of `masked ++ owned` and of `shapes` among
them; the owned locals of the arms of both reuse switches are reorderings (`List.isPerm`) of those
before them; and `body` emits no join point and passes `checkCoveredBody` on `z` and the owned
locals left by the enclosing allocation within `budget` less one and less the number of masked
locals. -/
def checkResetNested (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId) (indices pending : List Nat)
    (shapes : List (FVarId × List ConstructorLayout)) (decl : FunDecl .impure)
    (next : Code .impure) : Bool :=
  match Source.Ownership.resetSwitchOf? fuel decl next, decl.params.toList, decl.value with
  | some sw, [token, flag], .let read (.jp innerDecl innerNext) =>
    match read.value, Source.Ownership.resetSwitchOf? fuel innerDecl innerNext,
        innerDecl.params.toList, innerDecl.value with
    | .oproj index object, some inner, [innerToken, innerFlag],
        .jp innerReuse (.cases (.mk _ _ innerDiscriminant ⟨innerAlternatives⟩)) =>
      match shapes.find? (·.1 == inner.origin),
          Source.Ownership.reuseSwitchOf? fuel innerToken.fvarId innerAlternatives,
          innerReuse.params.toList, innerReuse.value with
      | some (_, layouts), some innerRsw, [innerZ],
          .jp reuseJoin (.cases (.mk _ _ discriminant ⟨alternatives⟩)) =>
        match objectArguments context innerRsw.args,
            Source.Ownership.reuseSwitchOf? fuel token.fvarId alternatives with
        | some innerConsumed, some rsw =>
          match reuseJoin.params.toList, objectArguments context rsw.args with
          | [z], some consumed =>
            let innerOwned := (sw.masked ++ owned).erase inner.origin
            let innerRest := innerConsumed.foldl List.erase (inner.masked ++ innerOwned)
            let innerPairs := (inner.masked.zip [index]).filter fun pair =>
              !(innerRsw.stores.map Prod.fst).contains pair.2
            let restOwned := consumed.foldl List.erase (innerZ.fvarId :: innerRest)
            let pairs := (sw.masked.zip indices).filter fun pair =>
              !(rsw.stores.map Prod.fst).contains pair.2
            sw.origin == x && sw.masked == masked && sw.released.map Prod.snd == pending &&
              Source.Ownership.resetArmsTyped next &&
              (match next with
                | .let declaration _ => CasesLineReady.isUInt8 (some declaration.type)
                | _ => true) &&
              CasesLineReady.isUInt8 (context.localType sw.check) &&
              sw.released.all (fun pair => sw.origin != pair.1 &&
                (sw.masked ++ sw.origin :: owned).all (· != pair.1) && pair.1 != sw.check) &&
              (sw.masked ++ owned).all (· != sw.check) &&
              (sw.masked ++ sw.origin :: owned).all (· != token.fvarId) &&
              (sw.masked ++ sw.origin :: owned).all (· != flag.fvarId) &&
              token.fvarId != flag.fvarId &&
              (shapes.map Prod.fst ++ (sw.masked ++ owned)).all (fun other =>
                other != sw.check && other != token.fvarId && other != flag.fvarId &&
                  sw.released.all fun pair => other != pair.1) &&
              object == inner.origin && Direct.isObjectType read.type &&
              layouts.all (·.objectFields == inner.released.length + 1) &&
              (index :: inner.released.map Prod.snd).isPerm
                (List.range (inner.released.length + 1)) &&
              (sw.masked ++ owned).isPerm (inner.origin :: innerOwned) &&
              (sw.masked ++ owned).all (· != read.fvarId) &&
              token.fvarId != read.fvarId && flag.fvarId != read.fvarId &&
              inner.masked == [read.fvarId] &&
              Source.Ownership.resetArmsTyped innerNext &&
              (match innerNext with
                | .let declaration _ => CasesLineReady.isUInt8 (some declaration.type)
                | _ => true) &&
              CasesLineReady.isUInt8 (context.localType inner.check) &&
              inner.released.all (fun pair => inner.origin != pair.1 &&
                (inner.masked ++ inner.origin :: innerOwned).all (· != pair.1) &&
                pair.1 != inner.check) &&
              (inner.masked ++ innerOwned).all (· != inner.check) &&
              (inner.masked ++ inner.origin :: innerOwned).all (· != innerToken.fvarId) &&
              (inner.masked ++ inner.origin :: innerOwned).all (· != innerFlag.fvarId) &&
              innerToken.fvarId != innerFlag.fvarId &&
              (token.fvarId :: flag.fvarId :: sw.masked).all (fun other =>
                other != inner.check && other != innerToken.fvarId &&
                  other != innerFlag.fvarId && inner.released.all fun pair => other != pair.1) &&
              innerDiscriminant == innerFlag.fvarId && innerRsw.target == innerReuse.fvarId &&
              CasesLineReady.isUInt8 (context.localType innerFlag.fvarId) &&
              decide (¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 &&
                innerRsw.info.ssize = 0)) &&
              innerRsw.scalars.all (fun y => scalarSlotFits y.1) &&
              (inner.masked ++ innerOwned).isPerm (innerConsumed ++ innerRest) &&
              innerRest.all (· != innerRsw.alloc.fvarId) &&
              (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).isPerm
                (List.range inner.size) &&
              (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRest)).isPerm
                (inner.masked ++ innerOwned) &&
              innerRest.all (· != innerZ.fvarId) &&
              (token.fvarId :: flag.fvarId :: sw.masked).all (fun other =>
                other != innerRsw.alloc.fvarId && other != innerZ.fvarId) &&
              innerOwned.all (· != innerRsw.alloc.fvarId) &&
              innerRest.all (fun id => innerOwned.elem id) &&
              discriminant == flag.fvarId && rsw.target == reuseJoin.fvarId &&
              CasesLineReady.isUInt8 (context.localType flag.fvarId) &&
              decide (¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0)) &&
              rsw.scalars.all (fun y => scalarSlotFits y.1) &&
              (innerZ.fvarId :: innerRest).isPerm (consumed ++ restOwned) &&
              restOwned.all (· != rsw.alloc.fvarId) &&
              (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).isPerm (List.range sw.size) &&
              (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).isPerm
                (innerZ.fvarId :: innerRest) &&
              restOwned.all (· != z.fvarId) &&
              decide (sw.masked.length + 1 ≤ budget) &&
              emitsNoJoins context reuseJoin.value &&
              checkCoveredBody context call fuel (budget - sw.masked.length - 1)
                (z.fvarId :: restOwned) reuseJoin.value
          | _, _ => false
        | _, _ => false
      | _, _, _, _ => false
    | _, _, _, _ => false
  | _, _, _ => false

/-- A `let` of a constructor with a runtime field whose arguments are locals of object type in
`context`: a `let` that allocates a heap object and consumes its arguments. -/
def allocatingCtorLet (context : Direct.Context) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .ctor info arguments =>
      (objectArguments context arguments.toList).isSome &&
        decide (¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
  | _ => false

/-- A `let` that passes `allocatingCtorLet` binds a constructor with a runtime field whose
arguments are the locals `consumed`, each of object type in `context`. -/
theorem allocatingCtorLet_sound {context : Direct.Context} {declaration : LetDecl .impure}
    (checked : allocatingCtorLet context declaration = true) :
    ∃ info arguments, ∃ consumed : List FVarId, declaration.value = .ctor info arguments ∧
      arguments.toList = consumed.map (fun id => (.fvar id : Arg .impure)) ∧
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) ∧
      ∀ id ∈ consumed, ∃ type, context.localType id = some type ∧
        Direct.isObjectType type = true := by
  unfold allocatingCtorLet at checked
  split at checked
  · rename_i info arguments value
    simp only [Bool.and_eq_true] at checked
    obtain ⟨found, nonzero⟩ := checked
    obtain ⟨consumed, foundEq⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨arguments_eq, objectTypes⟩ := objectArguments_sound foundEq
    exact ⟨info, arguments, consumed, value, arguments_eq, of_decide_eq_true nonzero, objectTypes⟩
  · cases checked

/-- `holderInnerBlock? context scalar token flag masked held code`: the head of the body `code` of
the inner reset join point of a nested reset block, up to its reuse join point, as the `let`s that
the steps bind, the owned locals that they leave from the owned locals `held`, their cost, and the
join point declaration and the code after it. At `scalar = true` the steps are the `let`s of
`holderBlock?`, at no cost, which leave the owned locals `letsHeld` of `held`; at `scalar = false`
they are the steps of `resetHeldStepsWith true` in `context` with no call on the token `token`, the
flag `flag` and the masked locals `masked`, which bind no `let` that the result names. -/
def holderInnerBlock? (context : Direct.Context) (scalar : Bool) (token flag : FVarId)
    (masked held : List FVarId) (code : Code .impure) :
    Option (List (LetDecl .impure) × List FVarId × Nat × FunDecl .impure × Code .impure) :=
  if scalar then
    (holderBlock? code).map fun found => (found.1, letsHeld found.1 held, 0, found.2)
  else
    match resetHeldStepsWith true context (fun _ _ => none) token flag masked [] held code with
    | (live, cost, .jp decl next) => some ([], live, cost, decl, next)
    | _ => none

/-- The check of a reset block whose body reads several fields of a holder local and resets it, the
block `jp resetjp t f := (lets; jp resetjp' t' f' := (literals; jp reusejp' z' := (jp reusejp z :=
body; cases f ...); cases f' ...); next'); next` of the reset local `x`, after the field reads of
the masked locals `masked` at the positions `indices`, with the positions `pending` not read, on the
owned locals `owned` besides `x`, where the pairs `shapes` give layouts of field locals: the checks
of `checkResetNested`, with the masked locals of the `isShared` switch of `x` a reordering of
`masked` at `reorderedIndices`, and with the one read replaced by the `let`s `lets` of
`holderBlock?`, which pass `holderScalarReadsChecked` (when `scalar = true`) or `holderReadsChecked`
on the holder `x'` of the inner `isShared` switch `inner` and are none of `t`, `f` and the locals of
`masked ++ owned`, at least one, and whose object reads (`holderObjectReads`) are the masked locals
of `inner` in reverse order (at `scalar = false` every read is an object read); the layouts of `x'`
in `shapes` all have as many object fields as those reads and the positions that `inner` releases,
and those positions with the read ones are those of the fields; the body of `resetjp'` is split by
`holderInnerBlock?`: when `scalar = true`, the `let`s `literals` of unboxed scalar literals
(`JoinBodyReady.scalarLiteralValue`), boxed scalars (`boxedScalarLet`) and allocating constructors
on object locals (`allocatingCtorLet`) bind names none of `t`, `f`, the masked locals of `x`, `t'`,
`f'` and the masked and owned locals of the inner block, each fresh for the owned locals before it
and each allocation consuming owned locals other than the masked ones of the inner block (`letsReady
(reuseLetReady masked')`), and the inner reuse switch runs on the owned locals `letsHeld literals`
of the inner block; when `scalar = false`, the body of `resetjp'` may start with the steps of
`resetHeldStepsWith true` with no call on `t'`, `f'`, the masked locals `masked' ++ (t :: f ::
masked ++ owned')` and the owned locals `masked' ++ owned'` of the inner block, and the inner reuse
switch runs on the owned locals that they leave, at their cost; and the body of `reusejp'` may start
with the steps of `resetHeldStepsWith true` (with natural literals) on the token and flag of the
outer block, its masked locals and the owned locals `z'` and those left by the inner allocation,
with `z'` counted when `scalar = true`, which the reuse join point `reusejp` then follows, at the
owned locals and the cost the steps return; and `body` emits no join point and passes
`checkCoveredBody` on `z` and the owned locals left by the enclosing allocation within `budget` less
the numbers of masked locals of both blocks and the costs of the steps of both blocks, after the
front chain of stores into `z` (`ScalarSetChain.strip`) when `scalar = true`.
-/
def checkResetHolderWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (scalar : Bool) (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId)
    (indices pending : List Nat) (shapes : List (FVarId × List ConstructorLayout))
    (decl : FunDecl .impure) (next : Code .impure) : Bool :=
  match Source.Ownership.resetSwitchOf? fuel decl next, decl.params.toList,
      holderBlock? decl.value with
  | some sw, [token, flag], some (reads, innerDecl, innerNext) =>
    match Source.Ownership.resetSwitchOf? fuel innerDecl innerNext, innerDecl.params.toList with
    | some inner, [innerToken, innerFlag] =>
    (match holderInnerBlock? context scalar innerToken.fvarId innerFlag.fvarId
        (inner.masked ++ ((token.fvarId :: flag.fvarId :: sw.masked) ++
          (sw.masked ++ owned).erase inner.origin))
        (inner.masked ++ (sw.masked ++ owned).erase inner.origin) innerDecl.value with
    | some (innerLets, innerHeld, innerCost, innerReuse,
        .cases (.mk _ _ innerDiscriminant ⟨innerAlternatives⟩)) =>
      match shapes.find? (·.1 == inner.origin),
          Source.Ownership.reuseSwitchOf? fuel innerToken.fvarId innerAlternatives,
          innerReuse.params.toList with
      | some (_, layouts), some innerRsw, [innerZ] =>
        match objectArguments context innerRsw.args with
        | some innerConsumed =>
          match resetHeldStepsWith true context call token.fvarId flag.fvarId sw.masked
              (bif scalar then [innerZ.fvarId] else [])
              (innerZ.fvarId :: innerConsumed.foldl List.erase innerHeld) innerReuse.value with
          | (live, cost, .jp reuseJoin (.cases (.mk _ _ discriminant ⟨alternatives⟩))) =>
            match Source.Ownership.reuseSwitchOf? fuel token.fvarId alternatives with
            | some rsw =>
              match reuseJoin.params.toList, objectArguments context rsw.args with
              | [z], some consumed =>
                let objects := holderObjectReads reads
                let innerOwned := (sw.masked ++ owned).erase inner.origin
                let innerRest := innerConsumed.foldl List.erase innerHeld
                let innerPairs := (inner.masked.zip (objects.map holderReadIndex).reverse).filter
                  fun pair => !(innerRsw.stores.map Prod.fst).contains pair.2
                let restOwned := consumed.foldl List.erase live
                let swIndices := reorderedIndices masked indices sw.masked
                let pairs := (sw.masked.zip swIndices).filter fun pair =>
                  !(rsw.stores.map Prod.fst).contains pair.2
                sw.origin == x && masked.length == indices.length &&
                  (sw.masked.zip swIndices).isPerm (masked.zip indices) &&
                  sw.released.map Prod.snd == pending &&
                  chainBlockChecked context sw token.fvarId flag.fvarId [] owned next &&
                  reads.all (fun declaration =>
                    (token.fvarId :: flag.fvarId :: (sw.masked ++ owned)).all
                      (· != declaration.fvarId)) &&
                  cond scalar (holderScalarReadsChecked inner.origin [] reads)
                    (holderReadsChecked inner.origin [] reads) && !reads.isEmpty &&
                  layouts.all (·.objectFields == objects.length + inner.released.length) &&
                  (objects.map holderReadIndex ++ inner.released.map Prod.snd).isPerm
                    (List.range (objects.length + inner.released.length)) &&
                  (sw.masked ++ owned).isPerm (inner.origin :: innerOwned) &&
                  inner.masked == (objects.map (·.fvarId)).reverse &&
                  chainBlockChecked context inner innerToken.fvarId innerFlag.fvarId
                    (token.fvarId :: flag.fvarId :: sw.masked) innerOwned innerNext &&
                  innerLets.all (fun declaration =>
                    (JoinBodyReady.scalarLiteralValue declaration.value ||
                        (boxedScalarLet declaration || allocatingCtorLet context declaration)) &&
                      (token.fvarId :: flag.fvarId :: sw.masked).all (· != declaration.fvarId) &&
                      innerToken.fvarId != declaration.fvarId &&
                      innerFlag.fvarId != declaration.fvarId &&
                      (inner.masked ++ innerOwned).all (· != declaration.fvarId)) &&
                  letsReady (reuseLetReady inner.masked) innerLets (inner.masked ++ innerOwned) &&
                  innerDiscriminant == innerFlag.fvarId && innerRsw.target == innerReuse.fvarId &&
                  CasesLineReady.isUInt8 (context.localType innerFlag.fvarId) &&
                  decide (¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 &&
                    innerRsw.info.ssize = 0)) &&
                  innerRsw.scalars.all (fun y => scalarSlotFits y.1) &&
                  innerHeld.isPerm (innerConsumed ++ innerRest) &&
                  innerRest.all (· != innerRsw.alloc.fvarId) &&
                  (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).isPerm
                    (List.range inner.size) &&
                  (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++
                    innerRest)).isPerm innerHeld &&
                  innerRest.all (· != innerZ.fvarId) &&
                  (token.fvarId :: flag.fvarId :: sw.masked).all (fun other =>
                    other != innerRsw.alloc.fvarId && other != innerZ.fvarId) &&
                  innerOwned.all (· != innerRsw.alloc.fvarId) &&
                  innerRest.all (fun id => innerOwned.elem id) &&
                  discriminant == flag.fvarId && rsw.target == reuseJoin.fvarId &&
                  CasesLineReady.isUInt8 (context.localType flag.fvarId) &&
                  decide (¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0)) &&
                  rsw.scalars.all (fun y => scalarSlotFits y.1) &&
                  live.isPerm (consumed ++ restOwned) &&
                  restOwned.all (· != rsw.alloc.fvarId) &&
                  (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).isPerm (List.range sw.size) &&
                  (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).isPerm live &&
                  restOwned.all (· != z.fvarId) &&
                  decide (sw.masked.length + inner.masked.length + cost + innerCost ≤ budget) &&
                  emitsNoJoins context reuseJoin.value &&
                  checkCoveredBody context call fuel
                    (budget - sw.masked.length - inner.masked.length - cost - innerCost)
                    (z.fvarId :: restOwned)
                    (bif scalar then ScalarSetChain.strip z.fvarId reuseJoin.value
                      else reuseJoin.value)
              | _, _ => false
            | none => false
          | _ => false
        | none => false
      | _, _, _ => false
    | _ => false)
    | _, _ => false
  | _, _, _ => false

/-- `checkResetHolderWith` at `scalar = false`: the holder reads object fields only
(`holderReadsChecked`). -/
def checkResetHolder (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId) (indices pending : List Nat)
    (shapes : List (FVarId × List ConstructorLayout)) (decl : FunDecl .impure)
    (next : Code .impure) : Bool :=
  checkResetHolderWith context call false budget fuel x owned masked indices pending shapes decl
    next

/-- `checkResetChainWith context call scalar budget fuel x owned masked indices pending shapes decl
next`: the reset block `jp resetjp t f := value; next` of `x`, whose `isShared` switch passes
`chainBlockChecked` (with no enclosing local), whose field locals read at `indices` are `masked`
and whose positions `pending` are released, on the owned locals `owned`, where `value` is the
field reads `reads` of a holder `h` (`holderScalarReadsChecked` when `scalar = true`, which may
also read scalar fields, else `holderReadsChecked`; at least one, none binding `t`, `f` or a masked
or owned local) before a chain of nested reset blocks of `h` (`resetChainWith? … scalar …` at
depth `fuel`, the token, flag and masked locals of this block and no guarded local), at the
positions of the object reads (`holderObjectReads`; at `scalar = false` the check of the reads
admits object reads only, so they are all the reads) in reverse order, on the owned locals of this
block without `h`, whose field locals are the object reads in reverse order, whose holders are
masked or owned locals of this block and whose released positions with those of the object reads
are the fields of the layouts of `h` in `shapes`; its reuse body is the reuse switch of `t`
(`chainReuse?`), whose body emits no join point and passes `checkCoveredBody` within `budget` less
the masked locals of this block and the headroom that the chain spends. -/
def checkResetChainWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (scalar : Bool) (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId)
    (indices pending : List Nat) (shapes : List (FVarId × List ConstructorLayout))
    (decl : FunDecl .impure) (next : Code .impure) : Bool :=
  match Source.Ownership.resetSwitchOf? fuel decl next, decl.params.toList,
      holderBlock? decl.value with
  | some sw, [token, flag], some (reads, innerDecl, innerNext) =>
    match Source.Ownership.resetSwitchOf? fuel innerDecl innerNext with
    | some peek =>
      let objects := cond scalar (holderObjectReads reads) reads
      match resetChainWith? context fuel scalar fuel token.fvarId flag.fvarId sw.masked []
          (objects.map holderReadIndex).reverse ((sw.masked ++ owned).erase peek.origin) shapes
          (.jp innerDecl innerNext) with
      | some (inner, innerTotal, innerHeld, innerBody, holders) =>
        match shapes.find? (·.1 == inner.origin),
            chainReuse? context fuel sw token.fvarId flag.fvarId [] owned
              (reorderedIndices masked indices sw.masked) innerHeld innerBody with
        | some (_, layouts), some (bodyHeld, body) =>
          let count := objects.length + inner.released.length
          sw.origin == x && masked.length == indices.length &&
            (sw.masked.zip (reorderedIndices masked indices sw.masked)).isPerm
              (masked.zip indices) &&
            sw.released.map Prod.snd == pending &&
            chainBlockChecked context sw token.fvarId flag.fvarId [] owned next &&
            cond scalar (holderScalarReadsChecked inner.origin [] reads)
              (holderReadsChecked inner.origin [] reads) && !reads.isEmpty &&
            inner.masked == (objects.map (·.fvarId)).reverse &&
            (objects.map holderReadIndex ++ inner.released.map Prod.snd).isPerm
              (List.range count) &&
            reads.all (fun declaration =>
              (token.fvarId :: flag.fvarId :: (sw.masked ++ owned)).all
                (· != declaration.fvarId)) &&
            holders.all (fun holder => (sw.masked ++ owned).elem holder) &&
            (sw.masked ++ owned).isPerm (inner.origin :: (sw.masked ++ owned).erase peek.origin) &&
            layouts.all (·.objectFields == count) &&
            decide (sw.masked.length + innerTotal ≤ budget) &&
            emitsNoJoins context body &&
            checkCoveredBody context call fuel (budget - sw.masked.length - innerTotal) bodyHeld
              body
        | _, _ => false
      | none => false
    | none => false
  | _, _, _ => false

/-- The check of the field reads of the reset local `x` before its reset block, after the reads of
`masked` at `indices`, with the positions `pending` not read and the layouts `shapes` of the
locals read: each `let y := x.i` of object type reads the head `i` of `pending` into a fresh local,
whose layouts are those of the position `i` of the field layouts `fields` of `x`
(`readShapes`), and the block passes `checkResetBlockAt boxes` or, when `resetCalls = true`,
`checkResetNested`, `checkResetHolder` or `checkResetChainWith … false …` at `shapes`. When deletion
is enabled, the reset body may instead branch to reuse or deletion. -/
def checkResetPrefixWithDelete (deletion boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget fuel : Nat) (x : FVarId) (owned : List FVarId)
    (fields : Option (List (Nat × List ConstructorLayout))) :
    List (FVarId × List ConstructorLayout) → List FVarId → List Nat → List Nat → Code .impure →
      Bool
  | shapes, masked, indices, pending, .let declaration next =>
      match pending with
      | index :: pending =>
          (match declaration.value with
            | .oproj read objectId => objectId == x && read == index
            | _ => false) &&
            Direct.isObjectType declaration.type &&
            (masked ++ x :: owned).all (· != declaration.fvarId) &&
            (shapes.map Prod.fst).all (· != declaration.fvarId) &&
            checkResetPrefixWithDelete deletion boxes context call resetCalls budget fuel x owned fields
              (readShapes fields index declaration.fvarId shapes) (declaration.fvarId :: masked)
              (index :: indices) pending next
      | [] => false
  | shapes, masked, indices, pending, .jp decl next =>
      checkResetBlockAt boxes context call resetCalls budget fuel x owned masked indices pending
          decl next ||
        (resetCalls &&
          checkResetNested context call budget fuel x owned masked indices pending shapes decl
            next) ||
        (resetCalls &&
          checkResetHolder context call budget fuel x owned masked indices pending shapes decl
            next) ||
        (resetCalls &&
          checkResetChainWith context call false budget fuel x owned masked indices pending shapes
            decl next) ||
        (deletion && resetCalls &&
          checkResetDecisionBlockAt boxes context call budget fuel x owned masked indices pending
            decl next)
  | _, _, _, _, _ => false

/-- The traversal without the delete-header rule. -/
abbrev checkResetPrefixAt := checkResetPrefixWithDelete false

/-- `checkResetPrefix`: `checkResetPrefixAt` with no tagged box step (`boxes = false`). -/
def checkResetPrefix (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget fuel : Nat) (x : FVarId) (owned : List FVarId)
    (fields : Option (List (Nat × List ConstructorLayout))) :
    List (FVarId × List ConstructorLayout) → List FVarId → List Nat → List Nat → Code .impure →
      Bool :=
  checkResetPrefixAt false context call resetCalls budget fuel x owned fields

/-- The check of a covered body whose object `cases` arms declare reset blocks, with at most `fuel`
nested nodes. With `whole = true`: a body that emits no join point and passes `checkCoveredCases`; a
`cases` emitted as an `if` (`caseAlternativesUseSwitch`), or as a `switch` when `resetCalls = true`,
on a local of object type whose arms pass the check with the pairs of their selected constructors
(`selectedBy`) added to `selected`; when `resetCalls = true`, a `cases` emitted as an `if` on a
local of type `UInt8` whose arms pass the check; or the first field read `let y := x.i` of object
type of an owned local `x` with layouts `layoutsOf x = some layouts` to a local not in `owned`,
whose layouts have the `count` fields of the positions `i :: resetPending fuel x next`
(`fieldsSized`), before field reads and a reset block that pass `checkResetPrefixWithDelete deletion boxes` (whose
body may have call `let`s and boxed scalar `let`s when `resetCalls = true`, and tagged boxes when
`boxes = true`); or, when `resetCalls = true`, a
field read `let y := x.i` of object type to a local not in `owned`, `selected` or the domain of
`fieldLayoutsOf`, before a body that passes the check at the layouts `layoutsAtField layoutsOf
fieldLayoutsOf y x i`; or, when `resetCalls = true`, a nonpersistent `inc x n` with `n ≤
LEAN_RC_INC_MAX` and `n ≤ budget` before a body that passes the check within `budget - n` with `n`
more copies of `x` owned; or, when `resetCalls = true`, a nonpersistent single `dec x` of a local
`x` of `owned`, with no known object count or a known one below `2 ^ 32`, before a body that passes
the check with `whole = false` on `owned.erase x` and the pairs of `selected` on those locals; or,
with `whole = true` and `resetCalls = true`, a reset join point (`resetSwitchOf?`) on an owned local `x` with layouts
`layoutsOf x = some layouts` that have the object fields of its released positions (`fieldsSized`),
which are a reordering of `List.range` of their number, that passes `checkResetBlockAt` on
`owned.erase x` with no field read before it. With
`whole = false`, after a `dec` that may free a cell that a local outside `owned` names, the same on
the locals of `owned` only: each `cases` is on a local of `owned`, there is no `inc`, and a body
that emits no join point passes `checkCoveredBody`. -/
def checkCoveredJoinsWithDelete (deletion boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls whole : Bool) (budget : Nat) (shaped : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) (owned : List FVarId) :
    List (FVarId × CtorInfo) → Nat → Code .impure → Bool
  | _, 0, _ => false
  | selected, fuel + 1, code =>
      (match code with
        | .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
            ((whole || owned.elem discriminant) &&
              (resetCalls || !caseAlternativesUseSwitch alternatives) &&
              objectTyped context discriminant &&
              alternatives.all fun alternative =>
                checkCoveredJoinsWithDelete deletion boxes context call resetCalls whole budget shaped layoutsOf
                  fieldLayoutsOf owned (selectedBy discriminant alternative ++ selected) fuel
                  alternative.getCode) ||
            (resetCalls &&
              (match context.localType discriminant with
                | some type => isConstType ``UInt8 type
                | none => false) &&
              !caseAlternativesUseSwitch alternatives &&
              alternatives.all fun alternative =>
                checkCoveredJoinsWithDelete deletion boxes context call resetCalls whole budget shaped layoutsOf
                  fieldLayoutsOf owned selected fuel alternative.getCode)
        | .let declaration next =>
            match declaration.value with
            | .oproj index x =>
                (match layoutsOf x with
                  | some layouts =>
                      let pending := resetPending fuel x next
                      owned.elem x && Direct.isObjectType declaration.type &&
                        owned.all (· != declaration.fvarId) &&
                        fieldsSized x layouts selected (pending.length + 1) &&
                        (index :: pending).isPerm (List.range (pending.length + 1)) &&
                        checkResetPrefixWithDelete deletion boxes context call resetCalls budget fuel x
                          (owned.erase x)
                          (bif whole then fieldLayoutsOf x else none)
                          (readShapes (bif whole then fieldLayoutsOf x else none) index
                            declaration.fvarId [])
                          [declaration.fvarId] [index] pending next
                  | none => false) ||
                  (resetCalls && whole && Direct.isObjectType declaration.type &&
                    owned.all (· != declaration.fvarId) &&
                    selected.all (fun pair => pair.1 != declaration.fvarId) &&
                    (fieldLayoutsOf declaration.fvarId).isNone &&
                    checkCoveredJoinsWithDelete deletion boxes context call resetCalls whole budget shaped
                      (layoutsAtField layoutsOf fieldLayoutsOf declaration.fvarId x index)
                      fieldLayoutsOf owned selected fuel next)
            | _ => false
        | .inc x count _ persistent next =>
            resetCalls && whole && !persistent && decide (count ≤ 0x10000) &&
              decide (count ≤ budget) &&
              checkCoveredJoinsWithDelete deletion boxes context call resetCalls whole (budget - count) shaped
                layoutsOf fieldLayoutsOf (List.replicate count x ++ owned) selected fuel next
        | .dec x count _ persistent knownObjects next =>
            resetCalls && count == 1 && !persistent &&
              knownObjects.all (fun objects => decide (objects < 2 ^ 32)) && owned.elem x &&
              checkCoveredJoinsWithDelete deletion boxes context call resetCalls false budget shaped layoutsOf
                fieldLayoutsOf (owned.erase x)
                (selected.filter fun pair => (owned.erase x).elem pair.1) fuel next
        | .jp decl next =>
            whole && resetCalls &&
              match Source.Ownership.resetSwitchOf? fuel decl next with
              | some sw =>
                  match layoutsOf sw.origin with
                  | some layouts =>
                      owned.elem sw.origin &&
                        fieldsSized sw.origin layouts selected sw.released.length &&
                        (sw.released.map Prod.snd).isPerm (List.range sw.released.length) &&
                        checkResetBlockAt boxes context call resetCalls budget fuel sw.origin
                          (owned.erase sw.origin) [] [] (sw.released.map Prod.snd) decl next
                  | none => false
              | none => false
        | _ => false) ||
        (emitsNoJoins context code &&
          bif whole then checkCoveredCases context call budget owned shaped (fuel + 1) code
          else checkCoveredBody context call (fuel + 1) budget owned code)

/-- The traversal without the delete-header rule. -/
abbrev checkCoveredJoinsOnAt := checkCoveredJoinsWithDelete false

/-- `checkCoveredJoinsOn`: `checkCoveredJoinsOnAt` with no tagged box step (`boxes = false`). -/
def checkCoveredJoinsOn (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls whole : Bool) (budget : Nat) (shaped : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) (owned : List FVarId) :
    List (FVarId × CtorInfo) → Nat → Code .impure → Bool :=
  checkCoveredJoinsOnAt false context call resetCalls whole budget shaped layoutsOf fieldLayoutsOf
    owned

/-- `checkCoveredJoinsWith context call resetCalls`: `checkCoveredJoinsOn` on all locals
(`whole = true`) with no field layouts. -/
abbrev checkCoveredJoinsWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget : Nat) (shaped : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout)) :
    List FVarId → List (FVarId × CtorInfo) → Nat → Code .impure → Bool :=
  checkCoveredJoinsOn context call resetCalls true budget shaped layoutsOf fun _ => none

/-- `checkCoveredJoins context call`: `checkCoveredJoinsWith` whose reset blocks may have call
`let`s and boxed scalar `let`s (`resetCalls = true`). -/
abbrev checkCoveredJoins (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) :
    Nat → List FVarId → (FVarId → Option (List ConstructorLayout)) → List FVarId →
      List (FVarId × CtorInfo) → Nat → Code .impure → Bool :=
  checkCoveredJoinsWith context call true

/-! The soundness theorems below take the premises of `checkCoveredBody_sound`. -/

/-- The code `rest` after the steps `ResetHeldReady` of a code `code` is ready at the return type
`returnType` when `code` is: each step is a `let` (a constructor `let` among them), an increment, a
decrement, a scalar set or a machine-word set before the next code, for every token, flag, list of
masked locals, list of owned locals and cost. -/
theorem codeReady_of_resetHeldReady {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked : List FVarId} {rest : Code .impure} {fresh held : List FVarId}
    {code : Code .impure} {held' : List FVarId} {cost : Nat}
    (steps :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked rest fresh held code held' cost)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType code) :
    ReturnTypeReadiness.CodeReady directContext returnType rest := by
  induction steps with
  | done => exact ready
  | call => rename_i ih; exact ih ready.letDecl_next
  | boxedScalar => rename_i ih; exact ih ready.letDecl_next
  | dec => rename_i ih; exact ih ready.decrement_next
  | inc => rename_i ih; exact ih ready.increment_next
  | projectionInc => rename_i ih; exact ih ready.letDecl_next.increment_next
  | scalarLiteral => rename_i ih; exact ih ready.letDecl_next
  | scalarSet => rename_i ih; exact ih ready.scalarSet_next
  | usizeSet => rename_i ih; exact ih ready.usizeSet_next
  | constructor => rename_i ih; exact ih ready.letDecl_next
  | natural => rename_i ih; exact ih ready.letDecl_next
  | taggedBox => rename_i ih; exact ih ready.letDecl_next

/-- Give each leaf of a checked decision the return typing of that exact continuation. -/
theorem ResetDecisionReady.ofCodeReady {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked known held : List FVarId} {room : Nat} {code : Code .impure}
    {reuse covered : List FVarId → Nat → Code .impure → Prop}
    (steps : ResetDecisionReady certified program runtime primitives directContext caller signatures
      token flag masked (fun live budget body => ReturnTypeReadiness.CodeReady directContext
        returnType body → reuse live budget body) (fun live budget body =>
        ReturnTypeReadiness.CodeReady directContext returnType body → covered live budget body)
      known held room code)
    (typed : ReturnTypeReadiness.CodeReady directContext returnType code) :
    ResetDecisionReady certified program runtime primitives directContext caller signatures token
      flag masked reuse covered known held room code := by
  induction steps with
  | reuseLeaf ready => exact .reuseLeaf (ready typed)
  | deleteLeaf ready => cases typed with | delete tail => exact .deleteLeaf (ready tail)
  | byteCases byte route _ ih =>
      refine .byteCases byte route fun alt member => ih alt member ?_
      cases typed with
      | cases alternatives => cases alternatives alt member <;> assumption
  | steps prefixSteps _ ih =>
      exact .steps prefixSteps (ih (codeReady_of_resetHeldReady prefixSteps typed))

/-- At a successful leaf the return type of the checked join body is the enclosing result type. -/
theorem checkHeldReuseLeaf_sound {context : Direct.Context} {fuel : Nat}
    {sw : Source.Ownership.ResetSwitch} {token flag : FVarId} {indices : List Nat}
    {check : FVarId → List FVarId → Code .impure → Bool}
    {body : FVarId → List FVarId → Code .impure → Prop} {held : List FVarId} {code : Code .impure}
    {returnType : Expr} (sound : ∀ {param rest tail}, check param rest tail = true →
      ReturnTypeReadiness.CodeReady context returnType tail → body param rest tail)
    (checked : checkHeldReuseLeaf context fuel sw token flag indices check held code = true)
    (typed : ReturnTypeReadiness.CodeReady context returnType code) :
    HeldReuseLeaf context token flag sw.masked indices sw.size body held code := by
  unfold checkHeldReuseLeaf at checked
  split at checked
  · rename_i param rest tail found
    obtain ⟨join, _, _, _, _, result, _, remaining, _, rfl, eq, rfl, switch, target, params,
      byte, reference, fits, args, types, slow, allocFresh, kept, positions, fast, fresh, _⟩ :=
      chainReuse?_some found
    cases eq
    exact .join switch target params byte reference fits args types slow allocFresh kept positions
      fast fresh (sound checked typed.joinPoint_body)
  · cases checked
  · cases checked

/-- `holderInnerBlock?` is sound, under the literal runtime header: at `scalar = true` the code is
the `let`s it returns before its join point, at the owned locals `letsHeld` and no cost
(`holderBlock?_some`); at `scalar = false` it returns no `let`, and the code meets `ResetHeldReady`
with no call (at no signature) before its join point (`resetHeldStepsWith_sound` at the call check
that accepts no call), for every direct context, generated function, token, flag, lists of masked
and owned locals and code. -/
theorem holderInnerBlock?_some {caller : Clight.Function} {scalar : Bool} {token flag : FVarId}
    {masked held : List FVarId} {code : Code .impure} {lets : List (LetDecl .impure)}
    {innerHeld : List FVarId} {cost : Nat} {decl : FunDecl .impure} {next : Code .impure}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (found :
      holderInnerBlock? directContext scalar token flag masked held code =
        some (lets, innerHeld, cost, decl, next)) :
    (scalar = true →
      code = lets.foldr (fun declaration code => .let declaration code) (.jp decl next) ∧
        innerHeld = letsHeld lets held ∧ cost = 0) ∧
    (scalar = false → lets = [] ∧
      ResetHeldReady certified program runtime primitives directContext caller (fun _ => none) token
        flag masked (.jp decl next) [] held code innerHeld cost) := by
  unfold holderInnerBlock? at found
  cases scalar with
  | true =>
      simp only [ite_true, Option.map_eq_some_iff] at found
      obtain ⟨⟨blockLets, blockDecl, blockNext⟩, split, same⟩ := found
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
      exact ⟨fun _ => ⟨holderBlock?_some split, rfl, rfl⟩, fun empty => by cases empty⟩
  | false =>
      refine ⟨fun empty => (nomatch empty), fun _ => ?_⟩
      simp only [Bool.false_eq_true, if_false] at found
      split at found
      · rename_i live stepsCost stepsDecl stepsNext stepsEq
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
        exact ⟨rfl, resetHeldStepsWith_sound (fun _ => header) CoveredCallsChecked.none stepsEq⟩
      · cases found

/-- The reuse body `body` of a chain of nested reset blocks `code` that is
`NestedResetReadyWith … scalar …` is ready at the return type `returnType` when `code` is: the body
of each block, after its held steps (`codeReady_of_resetHeldReady`) or its field reads and the chain
below it, is the reuse join point whose body is the reuse body, for every flag, headroom, lists of
locals, fact and code. -/
theorem NestedResetReadyWith.codeReady {returnType : Expr} {caller : Clight.Function}
    {scalar : Bool} {headroom : Nat} {outerToken outerFlag : FVarId}
    {outerMasked guarded : List FVarId}
    {origin : FVarId} {released : List (FVarId × Nat)} {masked : List FVarId}
    {indices : List Nat} {owned : List FVarId} {pre : CertiLean.Runtime.State → Prop}
    {code : Code .impure} {bodyJoins : JoinEnv → JoinEnv} {bodyHeadroom : Nat}
    {held : List FVarId} {body : Code .impure}
    (ready :
      NestedResetReadyWith certified program runtime primitives directContext caller scalar
        headroom outerToken outerFlag outerMasked guarded origin released masked indices owned pre
        code bodyJoins bodyHeadroom held body)
    (codeReady : ReturnTypeReadiness.CodeReady directContext returnType code) :
    ReturnTypeReadiness.CodeReady directContext returnType body := by
  induction ready with
  | held _ _ _ _ _ _ _ _ _ _ _ _ _ steps =>
    exact (codeReady_of_resetHeldReady steps codeReady.joinPoint_body).joinPoint_body
  | holder _ _ _ _ _ _ _ _ _ _ _ _ _ bodyValue =>
    rename_i ih
    have value := codeReady.joinPoint_body
    rw [bodyValue] at value
    have stripped : ∀ (lets : List (LetDecl .impure)) (code : Code .impure),
        ReturnTypeReadiness.CodeReady directContext returnType
            (lets.foldr (fun declaration code => .let declaration code) code) →
          ReturnTypeReadiness.CodeReady directContext returnType code := by
      intro lets code
      induction lets with
      | nil => exact id
      | cons declaration lets tail => exact fun held => tail held.letDecl_next
    exact (ih (stripped _ _ value)).joinPoint_body

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
