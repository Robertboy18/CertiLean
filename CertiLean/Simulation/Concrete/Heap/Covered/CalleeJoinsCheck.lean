/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Check
public import CertiLean.Simulation.Concrete.Heap.CalleeJoinsCheck
public import CertiLean.Simulation.Concrete.Heap.Covered.CalleeJoins

import all Lean.Compiler.LCNF.Basic

/-!
# The Boolean check of covered bodies with join points

`CoveredCalleeJoinsReady.checkAt directContext call contract ownedAt roomAt finalHeadroom free
joins room owned code` is the Boolean check of `CoveredCalleeJoinsReady` at `free` under the join
declarations `joins` (innermost first, `JoinEnv.ofList`), the room `room` and the owned locals
`owned`, which the kernel evaluates in one pass over the code. The room is a budget: an increment by
`n` and a call of cost `n` need `n ≤ room` and check the rest within `room - n`, and a join point
needs its room `roomAt j` to be at most `room`. The owned locals are compared by the UTF-8 bytes of
their names (`OwnedLocals`, `Utf8.FVarId.bytesBEq`, `Utf8.Name.bytesDecEq`). Calls of counted
declarations are the call `let`s that `call` accepts (`CoveredCallsChecked`), and contract calls the
`let`s that `contract` accepts (`ContractLet`). The index `free` of a join body is
`CalleeJoinsReady.spineFree` of the body.

* `CoveredCalleeJoinsReady.checkAt_sound`: a code that `checkAt` accepts is
  `CoveredCalleeJoinsReady` at `free` under the join environment of `joins` and the owned locals
  `owned`, with every room raised by every `offset` with `1 + (offset + room) < 2 ^ 31`: at the room
  `offset + room`, the rooms `offset + roomAt j` of the join points and the final headroom
  `offset + finalHeadroom`, when `call` is `CoveredCallsChecked`, every `let` that `contract`
  accepts is a `ContractLet` whose calls refine at every room and every owned locals (`calls`), and
  the ownership header certificate is given for the increments.
* `CoveredCalleeJoinsReady.of_check`: a code that `check` accepts is `CoveredCalleeJoinsReady` under
  the empty join environment at `free = spineFree code`, raised in the same way.

So one evaluation of the check at the rooms the code takes gives the code at every headroom above
them. They hold for every program, frame, map of owned locals, map of rooms, final headroom, offset,
call check, contract check and code.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}

namespace CoveredCalleeJoinsReady

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq

mutual

/-- `checkAt directContext call contract ownedAt roomAt finalHeadroom free joins room owned code`:
the Boolean check of `CoveredCalleeJoinsReady` at `free` under the join declarations `joins`, the
innermost first, the room `room` and the owned locals `owned`. It accepts a `return` at
`free = true` and `finalHeadroom ≤ room`, an `unreach` at `free = true`, a jump to a join of `joins`
on locals whose owned parameters, followed by the rest of the owned locals of the join point, start
`ownedAt` of it, whose owned arguments and that rest are owned, whose parameter names are distinct
and not among that rest, at `roomAt` of it at most `room`, at `free = false` a join declaration
whose variable no join of `joins` binds, at `roomAt` of it at most `room`, whose body is checked at
its `spineFree`, `roomAt` and `ownedAt` and whose continuation is checked at `free = false` under
the extended joins, a nonpersistent `dec x 1 c false none` of an owned local, a nonpersistent
increment by `n ≤ 0x10000` and `n ≤ room` before checked code within `room - n`, a `let` of a scalar
literal (`JoinBodyReady.scalarLiteralValue`) or one that `contract` accepts on a local not among the
owned locals, a call `let` that `call` accepts with the borrow flags `flags` on owned locals `ids`
at a cost `n ≤ room` (the owned positions of `ids` are consumed, the `let` local is not among the
rest, and the rest of the code is checked within `room - n`), and a `cases` on a `UInt8` local
(`JoinBodyReady.byteCheck`) that the emitter lowers to an `if` (`caseAlternativesUseSwitch`), whose
arms are checked at `free = true`. -/
def checkAt (directContext : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (contract : LetDecl .impure → Code .impure → Bool) (ownedAt : FVarId → List FVarId)
    (roomAt : FVarId → Nat) (finalHeadroom : Nat) (free : Bool) (joins : List (FunDecl .impure))
    (room : Nat) (owned : List FVarId) : Code .impure → Bool
  | .return _ => free && decide (finalHeadroom ≤ room)
  | .unreach _ => free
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
            decide (roomAt declaration.fvarId ≤ room)
      | _, _ => false
  | .jp ⟨fvarId, binderName, params, type, value⟩ next =>
      !free && (JoinEnv.ofList joins fvarId).isNone && decide (roomAt fvarId ≤ room) &&
        checkAt directContext call contract ownedAt roomAt finalHeadroom
          (CalleeJoinsReady.spineFree value) joins (roomAt fvarId) (ownedAt fvarId) value &&
        checkAt directContext call contract ownedAt roomAt finalHeadroom false
          (⟨fvarId, binderName, params, type, value⟩ :: joins) room owned next
  | .dec objectId count _ persistent objects next =>
      count == 1 && !persistent && objects.isNone &&
        match OwnedLocals.take objectId owned with
        | some kept =>
            checkAt directContext call contract ownedAt roomAt finalHeadroom free joins room kept
              next
        | none => false
  | .inc objectId count _ persistent next =>
      !persistent && decide (count ≤ 0x10000) && decide (count ≤ room) &&
        checkAt directContext call contract ownedAt roomAt finalHeadroom free joins (room - count)
          (List.replicate count objectId ++ owned) next
  | .let declaration next =>
      ((JoinBodyReady.scalarLiteralValue declaration.value || contract declaration next) &&
          OwnedLocals.fresh declaration.fvarId owned &&
          checkAt directContext call contract ownedAt roomAt finalHeadroom free joins room
            (declaration.fvarId :: owned) next) ||
        match call declaration next with
        | some (flags, ids, cost) =>
            decide (cost ≤ room) &&
              ids.all (fun id => OwnedLocals.has id owned) &&
              match OwnedLocals.takeAll (CertiLean.Runtime.ownedArguments flags ids) owned with
              | some kept =>
                  OwnedLocals.fresh declaration.fvarId kept &&
                    checkAt directContext call contract ownedAt roomAt finalHeadroom free joins
                      (room - cost) (declaration.fvarId :: kept) next
              | none => false
        | none => false
  | .cases ⟨_, _, discriminant, ⟨alternatives⟩⟩ =>
      JoinBodyReady.byteCheck directContext discriminant &&
        !caseAlternativesUseSwitch alternatives &&
        checkAltsAt directContext call contract ownedAt roomAt finalHeadroom joins room owned
          alternatives
  | _ => false

/-- `checkAltsAt directContext call contract ownedAt roomAt finalHeadroom joins room owned
alternatives`: every alternative is checked by `checkAt` at `free = true`. -/
def checkAltsAt (directContext : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (contract : LetDecl .impure → Code .impure → Bool) (ownedAt : FVarId → List FVarId)
    (roomAt : FVarId → Nat) (finalHeadroom : Nat) (joins : List (FunDecl .impure)) (room : Nat)
    (owned : List FVarId) : List (Alt .impure) → Bool
  | [] => true
  | .alt _ _ code _ :: alternatives =>
      checkAt directContext call contract ownedAt roomAt finalHeadroom true joins room owned code &&
        checkAltsAt directContext call contract ownedAt roomAt finalHeadroom joins room owned
          alternatives
  | .ctorAlt _ code _ :: alternatives =>
      checkAt directContext call contract ownedAt roomAt finalHeadroom true joins room owned code &&
        checkAltsAt directContext call contract ownedAt roomAt finalHeadroom joins room owned
          alternatives
  | .default code :: alternatives =>
      checkAt directContext call contract ownedAt roomAt finalHeadroom true joins room owned code &&
        checkAltsAt directContext call contract ownedAt roomAt finalHeadroom joins room owned
          alternatives

end

/-- `check directContext call contract ownedAt roomAt finalHeadroom room owned code`: `checkAt` at
`free = spineFree code` under no join declaration. -/
def check (directContext : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (contract : LetDecl .impure → Code .impure → Bool) (ownedAt : FVarId → List FVarId)
    (roomAt : FVarId → Nat) (finalHeadroom room : Nat) (owned : List FVarId)
    (code : Code .impure) : Bool :=
  checkAt directContext call contract ownedAt roomAt finalHeadroom
    (CalleeJoinsReady.spineFree code) [] room owned code

variable {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
  {P : List (Decl .impure)}
  {signatures : Name → Option (CountedSignature certified program runtime)}
  {directContext : Direct.Context} {function : Clight.Function}
  {frame : List CertiLean.Runtime.Value} {ownedAt : FVarId → List FVarId}
  {roomAt : FVarId → Nat} {finalHeadroom : Nat}
  {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
  {contract : LetDecl .impure → Code .impure → Bool} {functions : Name → Option Clight.Function}

mutual

/-- **Soundness of `checkAt`.** A code that `checkAt directContext call contract ownedAt roomAt
finalHeadroom free joins room owned` accepts is `CoveredCalleeJoinsReady` at `free` under the join
environment of `joins` and the owned locals `owned`, at every `offset` with
`1 + (offset + room) < 2 ^ 31` (`fits`): at the room `offset + room`, the room `offset + roomAt j`
of each join point `j` and the final headroom `offset + finalHeadroom`. It holds for the ownership
header certificate (`header`, for the increments), a call check `call` that is `CoveredCallsChecked`
at the Clight function `function` and the signatures `signatures` (`callsChecked`), typed calls that
refine at every room and the covered fact of every owned locals (`calls`) and a `contract` whose
`let`s are `ContractLet`s at the map of Clight functions of `calls` (`contractLet`). -/
theorem checkAt_sound (offset : Nat)
    (header :
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (callsChecked : CoveredCallsChecked directContext function signatures call)
    (calls : ∀ room owned,
      CallsRefineAt (WithCounts room fun _ state _ => CoveredFact frame owned state) program
        runtime projectionIds P functions primitives.call)
    (contractLet : ∀ declaration next, contract declaration next = true →
      Nonempty
        (ContractLet program directContext function functions P primitives declaration next)) :
    ∀ (free : Bool) (joins : List (FunDecl .impure)) (room : Nat) (owned : List FVarId)
      (code : Code .impure),
      checkAt directContext call contract ownedAt roomAt finalHeadroom free joins room owned code =
          true →
        1 + (offset + room) < 2 ^ 31 →
        CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
          directContext function frame ownedAt (fun j => offset + roomAt j)
          (offset + finalHeadroom) free (JoinEnv.ofList joins) (offset + room) owned code
  | _, _, _, _, .return fvarId, checked, _ => by
      simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨rfl, le⟩ := checked
      exact .return fvarId (Nat.add_le_add_left le offset)
  | _, _, _, _, .unreach type, checked, _ => by
      simp only [checkAt] at checked
      subst checked
      exact .unreachable type
  | _, joins, room, owned, .jmp fvarId arguments, checked, _ => by
      simp only [checkAt] at checked
      split at checked
      · rename_i declaration ids declared found
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
          Option.isSome_iff_exists] at checked
        obtain ⟨⟨⟨⟨joinOwned, dropped, reorder⟩, distinct⟩, fresh⟩, roomFits⟩ := checked
        exact .jmp arguments declared (OwnedLocals.eq_of_ofArguments found)
          ((List.take_append_drop _ _).symm.trans (congrArg (· ++ _) joinOwned))
          (OwnedLocals.perm_of_takeAll reorder) distinct
          (fun other member param paramMember =>
            (OwnedLocals.ne_of_fresh (fresh param paramMember) other member).symm)
          (Nat.add_le_add_left roomFits offset)
      · cases checked
  | _, joins, room, owned, .jp ⟨fvarId, binderName, params, type, value⟩ next, checked, fits => by
      simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
      obtain ⟨⟨⟨⟨notFree, fresh⟩, below⟩, body⟩, rest⟩ := checked
      subst notFree
      exact .jp (Option.isNone_iff_eq_none.mp fresh)
        (checkAt_sound offset header callsChecked calls contractLet _ joins _ _ value body
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left below offset) 1) fits))
        (checkAt_sound offset header callsChecked calls contractLet false
          (⟨fvarId, binderName, params, type, value⟩ :: joins) room owned next rest fits)
  | free, joins, room, owned, .dec objectId count check persistent objects next _, checked,
      fits => by
      simp only [checkAt, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        Option.isNone_iff_eq_none] at checked
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rest⟩ := checked
      split at rest
      · rename_i kept taken
        exact .dec (OwnedLocals.perm_of_take taken)
          (checkAt_sound offset header callsChecked calls contractLet free joins room kept next rest
            fits)
      · cases rest
  | free, joins, room, owned, .inc objectId count check persistent next _, checked, fits => by
      simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
      obtain ⟨⟨⟨rfl, small⟩, within⟩, rest⟩ := checked
      obtain ⟨headerCertificate⟩ := header
      have ready := CoveredCalleeJoinsReady.inc (check := check) headerCertificate small
        (checkAt_sound offset ⟨headerCertificate⟩ callsChecked calls contractLet free joins
          (room - count) _ next rest
          (Nat.lt_of_le_of_lt
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.sub_le room count) offset) 1) fits))
      rwa [Nat.add_assoc, Nat.sub_add_cancel within] at ready
  | free, joins, room, owned, .let declaration next, checked, fits => by
      simp only [checkAt, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with ⟨⟨literal | accepted, fresh⟩, rest⟩ | called
      · obtain ⟨_, valueShape, scalarLiteral⟩ := JoinBodyReady.scalarLiteralValue_sound literal
        exact .scalarLiteral valueShape scalarLiteral (OwnedLocals.ne_of_fresh fresh)
          (checkAt_sound offset header callsChecked calls contractLet free joins room _ next rest
            fits)
      · obtain ⟨contractCall⟩ := contractLet declaration next accepted
        exact .contractLet (calls (offset + room) owned) contractCall
          (OwnedLocals.ne_of_fresh fresh)
          (checkAt_sound offset header callsChecked calls contractLet free joins room _ next rest
            fits)
      · split at called
        · rename_i flags ids cost found
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at called
          obtain ⟨⟨within, ownedIds⟩, rest⟩ := called
          split at rest
          · rename_i kept taken
            simp only [Bool.and_eq_true] at rest
            obtain ⟨fresh, rest⟩ := rest
            obtain ⟨callLet, signature, notTail, signature_eq, arguments_eq, parameterTypes,
              resultTyped, flags_eq, cost_eq, _⟩ := callsChecked found
            have total : offset + (room - cost) + cost = offset + room := by
              rw [Nat.add_assoc, Nat.sub_add_cancel within]
            have ready := CoveredCalleeJoinsReady.call callLet notTail signature_eq arguments_eq
              parameterTypes resultTyped (by rw [flags_eq])
              (fun id member => OwnedLocals.mem_of_has (ownedIds id member))
              (OwnedLocals.perm_of_takeAll taken) (OwnedLocals.ne_of_fresh fresh)
              (by rw [cost_eq, total]; exact fits)
              (checkAt_sound offset header callsChecked calls contractLet free joins (room - cost)
                _ next rest
                (Nat.lt_of_le_of_lt
                  (Nat.add_le_add_left (Nat.add_le_add_left (Nat.sub_le room cost) offset) 1)
                  fits))
            rwa [cost_eq, total] at ready
          · cases rest
        · cases called
  | _, joins, room, owned, .cases ⟨_, _, _, ⟨alternatives⟩⟩, checked, fits => by
      simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true'] at checked
      obtain ⟨⟨byte, route⟩, arms⟩ := checked
      exact .scalarIf (JoinBodyReady.byteCheck_sound byte) route
        (checkAltsAt_sound offset header callsChecked calls contractLet joins room owned
          alternatives arms fits)
  | _, _, _, _, .fun _ _ _, checked, _ => by simp [checkAt] at checked
  | _, _, _, _, .oset _ _ _ _ _, checked, _ => by simp [checkAt] at checked
  | _, _, _, _, .uset _ _ _ _ _, checked, _ => by simp [checkAt] at checked
  | _, _, _, _, .sset _ _ _ _ _ _ _, checked, _ => by simp [checkAt] at checked
  | _, _, _, _, .setTag _ _ _ _, checked, _ => by simp [checkAt] at checked
  | _, _, _, _, .del _ _ _, checked, _ => by simp [checkAt] at checked

/-- Soundness of `checkAltsAt`: every alternative is `CoveredCalleeJoinsReady` at `free = true`,
raised by `offset` as in `checkAt_sound`. -/
theorem checkAltsAt_sound (offset : Nat)
    (header :
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (callsChecked : CoveredCallsChecked directContext function signatures call)
    (calls : ∀ room owned,
      CallsRefineAt (WithCounts room fun _ state _ => CoveredFact frame owned state) program
        runtime projectionIds P functions primitives.call)
    (contractLet : ∀ declaration next, contract declaration next = true →
      Nonempty
        (ContractLet program directContext function functions P primitives declaration next)) :
    ∀ (joins : List (FunDecl .impure)) (room : Nat) (owned : List FVarId)
      (alternatives : List (Alt .impure)),
      checkAltsAt directContext call contract ownedAt roomAt finalHeadroom joins room owned
          alternatives = true →
        1 + (offset + room) < 2 ^ 31 →
        ∀ alt ∈ alternatives,
          CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
            directContext function frame ownedAt (fun j => offset + roomAt j)
            (offset + finalHeadroom) true (JoinEnv.ofList joins) (offset + room) owned alt.getCode
  | _, _, _, [], _, _, _, member => nomatch member
  | joins, room, owned, .alt _ _ code _ :: alternatives, checked, fits, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_sound offset header callsChecked calls contractLet true joins room owned code
          checked.1 fits
      · exact checkAltsAt_sound offset header callsChecked calls contractLet joins room owned
          alternatives checked.2 fits selected member
  | joins, room, owned, .ctorAlt _ code _ :: alternatives, checked, fits, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_sound offset header callsChecked calls contractLet true joins room owned code
          checked.1 fits
      · exact checkAltsAt_sound offset header callsChecked calls contractLet joins room owned
          alternatives checked.2 fits selected member
  | joins, room, owned, .default code :: alternatives, checked, fits, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_sound offset header callsChecked calls contractLet true joins room owned code
          checked.1 fits
      · exact checkAltsAt_sound offset header callsChecked calls contractLet joins room owned
          alternatives checked.2 fits selected member

end

/-- **Soundness of `check`.** A code that `check directContext call contract ownedAt roomAt
finalHeadroom room owned` accepts is `CoveredCalleeJoinsReady` under the empty join environment at
`free = spineFree code` and the owned locals `owned`, at every `offset` with
`1 + (offset + room) < 2 ^ 31`: at the room `offset + room`, the room `offset + roomAt j` of each
join point `j` and the final headroom `offset + finalHeadroom`, under the premises of
`checkAt_sound`. -/
theorem of_check (offset : Nat)
    (header :
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (callsChecked : CoveredCallsChecked directContext function signatures call)
    (calls : ∀ room owned,
      CallsRefineAt (WithCounts room fun _ state _ => CoveredFact frame owned state) program
        runtime projectionIds P functions primitives.call)
    (contractLet : ∀ declaration next, contract declaration next = true →
      Nonempty
        (ContractLet program directContext function functions P primitives declaration next))
    {room : Nat} {owned : List FVarId} {code : Code .impure}
    (checked :
      check directContext call contract ownedAt roomAt finalHeadroom room owned code = true)
    (fits : 1 + (offset + room) < 2 ^ 31) :
    CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
      function frame ownedAt (fun j => offset + roomAt j) (offset + finalHeadroom)
      (CalleeJoinsReady.spineFree code) JoinEnv.empty (offset + room) owned code :=
  checkAt_sound offset header callsChecked calls contractLet _ [] room owned code checked fits

end ByteComparisons

end CoveredCalleeJoinsReady

end CertiLean.CompCert.V318.Concrete.Runtime
