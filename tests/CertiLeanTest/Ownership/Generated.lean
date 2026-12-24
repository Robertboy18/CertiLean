/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.FieldOf.Source
import CertiLean.Simulation.Ownership.Covered
import CertiLean.Source.Ownership.Tree
import CertiLean.Source.Ownership.Typed
import CertiLeanTest.Heap.OwnedCall.Source
import CertiLeanTest.Ownership.Check
import CertiLeanTest.Ownership.Closure
import CertiLeanTest.Ownership.Invariant

/-!
# The ownership check on the generated bodies of the covered call modules

`Source.Ownership.check` is the rule that every owned variable of a body of the final impure LCNF
is consumed exactly once on every path (by a `dec`, by an owned argument of a call, a constructor
or a jump, or by `return`) and a borrowed one never: the checker gives each variable its
tokens (`Kind.owned n`, `Kind.borrowed backers n`), `consume` takes one and fails at zero
(`Rule.dead` for an owned variable, `Rule.borrowedConsumed` for a borrowed one), and `return`
needs that no other token is left (`noTokens`). Its soundness against the source model, for
every program, is `Holds` (`Source/Ownership/Holds.lean`): in particular `Holds.check_decrement`,
from an accepted `dec x` of a variable with a token, gives a decrement of a reference the
checker state holds.

This module runs it, with the witness `Tactic.Ownership.search` computes, on the recorded
bodies of `Heap.OwnedCall` and `EndToEnd.FieldOf` (each an example, checked by the kernel):

* `ownedCall_accepted`, `fieldOf_accepted`: every declaration of both recordings passes;
  `fieldOfOwned_accepted` names the body `let _x.5 := field p.4; dec[ref] p.4; return _x.5`,
  whose `dec` releases the token of the owned parameter `p.4`.
* `fieldOfOwned_decTwice_rejected`: the same body with its `dec` repeated (`decTwice`, a
  function on every body, not a copy) releases `p.4` twice and is rejected with `Rule.dead`.
* `field_decParams_rejected`: the body of `field` after a `dec` of its borrowed parameter
  (`decParams`) consumes a borrow and is rejected with `Rule.borrowedConsumed`.
* `aliasedCall_accepted`, `aliasedCall_rejected`: one object at two owned parameters of a call
  `g p p` passes after `inc p` and is rejected without it.
* `decOwned_takes`: the premises of `Invariant.checkCodeWithFuel_dec_takes` at the body
  `dec x; let r := 0; return r` of an owned `x`, so the `dec` takes the token of `x`.
* `ownedListState_aliased`, `ownedListState_scalar`: the checker state of the owned list `[x, x]`
  gives `x` two tokens at a reference type and none at a scalar type; `consumeOwned_aliased`: the
  covered route's `consumeOwned` of `x` in `[x, x]` keeps `[x]`, the premise of
  `Invariant.consume_ownedListState_of_consumeOwned` that `consume_aliased` applies;
  `ownedList_oneCell_holds`: the premise of `Invariant.Holds.of_ownedList` for the owned list of
  one reference read as `.heap 0` (`Invariant.oneCell_token_entry`).
* `decUnreach_lifted`: `Invariant.Holds.lift_final` at `dec p; unreachable` from the checker
  state of an owned `p` read as `.heap 0` (`Invariant.oneCell_holds`): the checker accepts it,
  and its logical run lifts to a counted one. `decReturn_rejected`: `dec p; return p`, whose
  `return` reads the released `p`, is rejected with `Rule.dead`.
* `casesDecUnreach_lifted`: `Invariant.Holds.lift_finalTree` at `cases p` whose only
  alternative, `default`, is `dec p; unreachable`, from the same checker state, with the names
  `[p]` and the variables `[p]`: the checker accepts the body, and its logical run lifts to a
  counted one. `casesDecTwice_rejected`: the same `cases` with `dec p; dec p; unreachable` in the
  alternative, whose second `dec` finds no token of `p`, is rejected with `Rule.dead`.
* `letErasedDecUnreach_lifted`: the same at `let x : UInt8 := ◾; dec p; unreachable`.
  `letErasedDecTwice_rejected`: `let x : UInt8 := ◾; dec p; dec p; unreachable` is rejected with
  `Rule.dead`.
* `incDecDecUnreach_lifted`: the same at `inc p; dec p; dec p; unreachable`, whose `inc` gives `p`
  the second token that the second `dec` releases. `incDecThrice_rejected`: the same body with a
  third `dec p` is rejected with `Rule.dead`.
* `letFalseDecUnreach_lifted`: the same at `let x := Bool.false; dec p; unreachable`, a
  constructor without fields. `letFalseDecTwice_rejected`: with `dec p` twice it is rejected with
  `Rule.dead`.
* `letSomeDecUnreach_lifted`: the same at `let y := Option.some p; dec y; unreachable`, whose
  constructor takes the token of `p` into the new cell. `letSomeDecP_rejected`: `dec p` after
  the constructor finds no token of `p` and is rejected with `Rule.dead`.
* `letUSizeDecUnreach_lifted`: the same at `let n : USize := uproj[0] p; dec p; unreachable`
  from `scalarCell [7] []`, where `p` points to a cell with the `USize` field `7`
  (`scalarCell_holds`, `scalarCell_present`, `scalarCell_children`). `letUSizeDecTwice_rejected`:
  with `dec p` twice it is rejected with `Rule.dead`.
* `letUSizeUsetDecUnreach_lifted`: the same at `let n : USize := uproj[0] p; uset p[0] := n;
  dec p; unreachable` (`usetP`), whose store changes the cell in both states.
  `letUSizeUsetDecTwice_rejected`: with `dec p` twice it is rejected with `Rule.dead`.
* `letByteSetDecUnreach_lifted`: the same at `let b : UInt8 := sproj[0, 0] p;
  sset p[0, 0] : UInt8 := b; dec p; unreachable` (`letByteSet`) from `scalarCell [] [5]`, where the
  byte `5` reads the same in both byte orders, with one primitive set on both sides.
  `letByteSetDecTwice_rejected`: with `dec p` twice it is rejected with `Rule.dead`.
* `letLitDecUnreach_lifted`: the same at `let x : UInt8 := 5; dec p; unreachable` (`letLit`)
  when both primitive sets evaluate literals concretely (`scalarLiteral_of_evaluation`).
  `letLitDecTwice_rejected`: with `dec p` twice it is rejected with `Rule.dead`.
* `letUnboxDecUnreach_lifted`: the same at `let n : USize := unbox p; dec p; unreachable`
  (`letUnbox`) from `scalarCell [7] []`, a box of the `USize` `7`, when both runs unbox concretely
  (`Primitives.withConcreteBoxing`). `letUnboxDecTwice_rejected`: with `dec p` twice it is rejected
  with `Rule.dead`.
* `letUnboxBoxDecUnreach_lifted`: the same at `let n : USize := unbox p; let b : obj := box n;
  dec p; unreachable` (`letBox`), whose `box` allocates a new cell in both states (`boxedState`).
  `letUnboxBoxDecTwice_rejected`: with `dec p` twice it is rejected with `Rule.dead`.
* `papDecUnreach_lifted`: the same at `let z := pap f p; dec z; unreachable` (`papP`) when both
  runs apply partially at the arity 2 of `arityTwo` (`Primitives.withPartialApply`, which gives
  `ConcretePap`): the closure takes the token of `p`. `papDecP_rejected`: `dec p` after the `pap`
  finds no token of `p` and is rejected with `Rule.dead`.
* `letConstantDecUnreach_lifted`: the same at `let k : obj := c; dec p; unreachable`
  (`letConstant`) when both primitive sets read the constant `c` as `box(0)` without a change of
  state (`constantPrimitives`, `constantPrimitives_concrete`, and `constantPrimitives_derived`
  for `DerivedCall`, since the result is persistent); the checker records `k` as
  `persistent`. `letConstantDecTwice_rejected`: with `dec p` twice it is rejected with `Rule.dead`.

Each of these is one example, checked by the kernel; the lifts themselves are the general
theorems `Invariant.Holds.lift_final` and `Invariant.Holds.lift_finalTree`.
-/

namespace CertiLeanTest.Ownership

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Source.Ownership CertiLean.Tactic.Ownership

/-- `code` with its first `dec` on the spine of `let`, `inc` and `dec` repeated. -/
def decTwice : Code .impure → Code .impure
  | .let decl next => .let decl (decTwice next)
  | .inc x count check persistent next => .inc x count check persistent (decTwice next)
  | .dec x count check persistent objects next =>
      .dec x count check persistent objects (.dec x count check persistent objects next)
  | code => code

/-- `code` after a `dec` of every parameter of `decl`. -/
def decParams (decl : Decl .impure) (code : Code .impure) : Code .impure :=
  decl.params.foldr (fun param code => .dec param.fvarId 1 true false none code) code

/-- The rule `check` reports for the declaration `name` of `r` after `change` of its body, with
the witness `search` computes for the changed program; `none` when it accepts. -/
def ruleOfChanged (r : EndToEnd.Recording) (name : Name)
    (change : Decl .impure → Code .impure → Code .impure) : Option Rule :=
  let P : Source.Program :=
    { programOf r with
      decls := (programOf r).decls.map fun decl =>
        match decl.value with
        | .code code =>
            if decl.name == name then { decl with value := .code (change decl code) } else decl
        | .extern _ => decl }
  match P.decls.find? (·.name == name) with
  | some decl =>
      match checkDecl P (search P (importsOf r) (exportedOf r)) decl with
      | .ok () => none
      | .error rule => some rule
  | none => some .unbound

/-- Every declaration of `Heap.OwnedCall` passes the check. -/
theorem ownedCall_accepted : firstRejectionOf Heap.OwnedCall.recording = none := by
  decide +kernel

/-- Every declaration of `EndToEnd.FieldOf` passes the check. -/
theorem fieldOf_accepted : firstRejectionOf EndToEnd.FieldOf.recording = none := by
  decide +kernel

/-- The generated body of `fieldOfOwned`, a call and the `dec` of its owned parameter, passes. -/
theorem fieldOfOwned_accepted :
    ruleOfRecording Heap.OwnedCall.recording ``Heap.OwnedCall.fieldOfOwned = none := by
  decide +kernel

/-- With its `dec` repeated, the body of `fieldOfOwned` releases `p.4` twice and is rejected. -/
theorem fieldOfOwned_decTwice_rejected :
    ruleOfChanged Heap.OwnedCall.recording ``Heap.OwnedCall.fieldOfOwned (fun _ => decTwice) =
      some .dead := by
  decide +kernel

/-- With a `dec` of its borrowed parameter in front, the body of `field` consumes a borrow and
is rejected. -/
theorem field_decParams_rejected :
    ruleOfChanged Heap.OwnedCall.recording ``Heap.OwnedCall.field decParams =
      some .borrowedConsumed := by
  decide +kernel

/-- `g a b := dec a; dec b; return 0` with both parameters owned. -/
def ownedPair : Decl .impure :=
  decl `ownedPair [param 1 obj false, param 2 obj false]
    (.dec (uniqFVarId 1) 1 true false none (.dec (uniqFVarId 2) 1 true false none
      (.let zero (.return (uniqFVarId 3)))))

/-- `let r := ownedPair p p; return r` on an owned `p`, after `inc p` when `shared`. -/
def aliasedCall (shared : Bool) : Decl .impure :=
  let call : Code .impure :=
    .let { fvarId := uniqFVarId 5, binderName := `r, type := tobj,
           value := .fap `ownedPair #[.fvar (uniqFVarId 4), .fvar (uniqFVarId 4)] }
      (.return (uniqFVarId 5))
  decl `aliasedCall [param 4 obj false]
    (if shared then .inc (uniqFVarId 4) 1 true false call else call)

/-- With `inc p`, the object of `p` at two owned parameters passes. -/
theorem aliasedCall_accepted :
    ruleOfIn [ownedPair, aliasedCall true] (aliasedCall true) = none := by
  decide +kernel

/-- Without `inc p`, the second owned argument finds no token: `Rule.dead`. -/
theorem aliasedCall_rejected :
    ruleOfIn [ownedPair, aliasedCall false] (aliasedCall false) = some .dead := by
  decide +kernel

/-- The checker's context for a body with no other declarations and no join points. -/
def emptyCtx : Ctx :=
  { program := { decls := [], prims := [] }, witness := {}, entries := [] }

/-- The checker's state at the start of a body with one owned parameter `x` (`_uniq.1`). -/
def ownedState : State := paramState [param 1 obj false]

/-- `dec x; let r := 0; return r` on an owned `x` is accepted from `ownedState`, and its `dec`
takes the token of `x`. -/
theorem decOwned_takes :
    ∃ var', var'.kind.tokens + 1 = 1 ∧ Invariant.takesToken var'.kind = true ∧
      checkCodeWithFuel 3 emptyCtx (ownedState.set (uniqFVarId 1) var')
        (.let zero (.return (uniqFVarId 3))) = .ok {} :=
  Invariant.checkCodeWithFuel_dec_takes (fuel := 3) (ctx := emptyCtx) (state := ownedState)
    (x := uniqFVarId 1) (count := 1) (check := true) (persistent := false) (objects := none)
    (next := .let zero (.return (uniqFVarId 3))) (var := paramVar (param 1 obj false)) rfl rfl rfl

/-- The owned list `[x, x]` of a reference: `x` holds two tokens. -/
theorem ownedListState_aliased :
    ((Invariant.ownedListState (fun _ => some obj) [uniqFVarId 1, uniqFVarId 1]).get?
      (uniqFVarId 1)).map (·.kind.tokens) = some 2 := by
  decide +kernel

/-- The owned list `[x, x]` of a scalar: `x` holds no token. -/
theorem ownedListState_scalar :
    ((Invariant.ownedListState (fun _ => some (.const ``UInt32 []))
      [uniqFVarId 1, uniqFVarId 1]).get? (uniqFVarId 1)).map (·.kind.tokens) = some 0 := by
  decide +kernel

/-- The covered route's `consumeOwned` of `x` in the owned list `[x, x]` keeps `[x]`. -/
theorem consumeOwned_aliased :
    CertiLean.Runtime.consumeOwned [uniqFVarId 1] [uniqFVarId 1, uniqFVarId 1] =
      some [uniqFVarId 1] := by
  rfl

/-- `consume` of `x` in the owned list `[x, x]` of a reference leaves the tokens of `[x]`. -/
theorem consume_aliased (logical : Runtime.State) :
    ∃ state', consume (Invariant.ownedListState (fun _ => some obj)
        [uniqFVarId 1, uniqFVarId 1]) (uniqFVarId 1) = .ok state' ∧
      (Invariant.tokensOf logical state').Perm (Invariant.tokensOf logical
        (Invariant.ownedListState (fun _ => some obj) [uniqFVarId 1])) :=
  Invariant.consume_ownedListState_of_consumeOwned logical (fun _ => some obj) consumeOwned_aliased


/-- The owned list `[x]` of a reference that `oneCell` reads as `.heap 0`: its checker state
holds in `oneCell`, by `Invariant.Holds.of_ownedList`. -/
theorem ownedList_oneCell_holds :
    Invariant.Holds (Invariant.ownedListState (fun _ => some obj) [uniqFVarId 1]) [] []
      Invariant.oneCell Invariant.oneCell :=
  Invariant.Holds.of_ownedList (by exact Invariant.oneCell_token_entry)

/-- `dec p; unreachable` with a checked `dec` by one of the parameter `p`. -/
def decUnreach : Code .impure :=
  .dec (uniqFVarId 1) 1 true false none (.unreach obj)

/-- The premises of `Invariant.Holds.lift_final` at `decUnreach` from the checker state
`Invariant.ownedP` of an owned `p`, which `Invariant.oneCell` reads as `.heap 0`: the checker
accepts the body, and its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem decUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        Invariant.oneCell decUnreach resultC ∧
      Invariant.Lifted (primitives := primitives) [] (.unreachable Invariant.oneCell) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      decUnreach (.unreachable Invariant.oneCell) :=
    .decrement hread rfl .unreachable
  refine Invariant.Holds.lift_final (.decrement (.unreach [] obj)) hexec (fuel := 2)
    (ctx := emptyCtx) (out := {})
    Invariant.oneCell_holds rfl (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_children
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hread⟩

/-- `dec p; return p` with a checked `dec` reads `p` after its only token is released: the
checker rejects it with `Rule.dead`. -/
theorem decReturn_rejected :
    checkCodeWithFuel 2 emptyCtx Invariant.ownedP
      (.dec (uniqFVarId 1) 1 true false none (.return (uniqFVarId 1))) = .error .dead := by
  rfl

/-- `cases p` with the single alternative `default`, whose code is `body`. -/
def casesDefault (body : Code .impure) : Code .impure :=
  .cases (.mk `T obj (uniqFVarId 1) #[.default body])

/-- The premises of `Invariant.Holds.lift_finalTree` at `casesDefault decUnreach` from the checker
state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`, with the names `[p]` and
the variables `[p]`: the checker accepts the body, and its logical run lifts to a counted run that
also reaches `unreachable`. -/
theorem casesDecUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        Invariant.oneCell (casesDefault decUnreach) resultC ∧
      Invariant.Lifted (primitives := primitives) [] (.unreachable Invariant.oneCell) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      decUnreach (.unreachable Invariant.oneCell) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      (casesDefault decUnreach) (.unreachable Invariant.oneCell) :=
    .cases hread (Runtime.Value.readTag?_of_caseTag? rfl fun _ => by decide) rfl hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.cases fun alt halt => ?_) hexec Invariant.oneCell_holds
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · simp only [Cases.alts, List.mem_singleton] at halt
    subst halt
    exact .final (.decrement (.unreach [] obj)) fun x hx => hx
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hread⟩

/-- `casesDefault` of `dec p; dec p; unreachable` decrements `p` twice from one token: the
checker rejects it with `Rule.dead`. -/
theorem casesDecTwice_rejected :
    checkCodeWithFuel 4 emptyCtx Invariant.ownedP
      (casesDefault (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `let x : UInt8 := ◾; body`, binding the variable `x` that `uniqFVarId 2` names. -/
def letErased (body : Code .impure) : Code .impure :=
  .let { fvarId := uniqFVarId 2, binderName := `x, type := .const ``UInt8 [], value := .erased }
    body

/-- The premises of `Invariant.Holds.lift_finalTree` at `letErased decUnreach` from the checker
state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`: the checker accepts the
body, and its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem letErasedDecUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        Invariant.oneCell (letErased decUnreach) resultC ∧
      Invariant.Lifted (primitives := primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 2) .erased)) resultC := by
  have hread : (Invariant.oneCell.write (uniqFVarId 2) .erased).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty
      (Invariant.oneCell.write (uniqFVarId 2) .erased) decUnreach
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) .erased)) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      (letErased decUnreach) (.unreachable (Invariant.oneCell.write (uniqFVarId 2) .erased)) :=
    .letStep .erased hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.letScalar .erased rfl (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => hx)) hexec Invariant.oneCell_holds
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, by simp [Invariant.oneCell, Runtime.State.read]⟩

/-- `letErased` of `dec p; dec p; unreachable` decrements `p` twice from one token: the checker
rejects it with `Rule.dead`. -/
theorem letErasedDecTwice_rejected :
    checkCodeWithFuel 4 emptyCtx Invariant.ownedP
      (letErased (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `inc p; dec p; body` with a checked `inc` and `dec` by one of the parameter `p`. -/
def incDec (body : Code .impure) : Code .impure :=
  .inc (uniqFVarId 1) 1 true false (.dec (uniqFVarId 1) 1 true false none body)

/-- The premises of `Invariant.Holds.lift_finalTree` at `incDec decUnreach` from the checker
state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`: the checker accepts the
body, and its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem incDecDecUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        Invariant.oneCell (incDec decUnreach) resultC ∧
      Invariant.Lifted (primitives := primitives) [] (.unreachable Invariant.oneCell) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      decUnreach (.unreachable Invariant.oneCell) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      (incDec decUnreach) (.unreachable Invariant.oneCell) :=
    .increment hread rfl (.decrement hread rfl hexec)
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.increment List.mem_cons_self
      (.final (.decrement (.decrement (.unreach [] obj))) fun x hx => ?_)) hexec
    Invariant.oneCell_holds (fuel := 4) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP])
    (by decide) (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    rw [hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hread⟩

/-- `incDec` of `dec p; dec p; unreachable` decrements `p` three times from two tokens: the
checker rejects it with `Rule.dead`. -/
theorem incDecThrice_rejected :
    checkCodeWithFuel 5 emptyCtx Invariant.ownedP
      (incDec (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `let x : Bool := Bool.false; body`, the constructor without fields, binding the variable `x`
that `uniqFVarId 2` names. -/
def letFalse (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .ctor (CtorInfo.mk ``Bool.false 0 0 0 0) #[]
  .let { fvarId := uniqFVarId 2, binderName := `x, type := .const ``Bool [], value } body

/-- The premises of `Invariant.Holds.lift_finalTree` at `letFalse decUnreach` from the checker
state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`: the checker accepts the
body, and its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem letFalseDecUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        Invariant.oneCell (letFalse decUnreach) resultC ∧
      Invariant.Lifted (primitives := primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) resultC := by
  have hread : (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty
      (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)) decUnreach
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      (letFalse decUnreach) (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .letStep (.constructor .nil ⟨rfl, rfl⟩) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.scalarConstructor rfl rfl (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => hx)) hexec Invariant.oneCell_holds
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, by simp [Invariant.oneCell, Runtime.State.read]⟩

/-- `letFalse` of `dec p; dec p; unreachable` decrements `p` twice from one token: the checker
rejects it with `Rule.dead`. -/
theorem letFalseDecTwice_rejected :
    checkCodeWithFuel 4 emptyCtx Invariant.ownedP
      (letFalse (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `let y : obj := Option.some p; body`, a constructor with one object field, binding the
variable `y` that `uniqFVarId 2` names. -/
def letSome (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .ctor (CtorInfo.mk ``Option.some 1 1 0 0) #[.fvar (uniqFVarId 1)]
  .let { fvarId := uniqFVarId 2, binderName := `y, type := obj, value } body

/-- The state after `letSome`: the new cell with the field `.heap 0`, bound to `y`. -/
def someCell : Runtime.State :=
  let allocation := Invariant.oneCell.allocateConstructor (CtorInfo.mk ``Option.some 1 1 0 0)
    [.heap 0]
  allocation.1.write (uniqFVarId 2) allocation.2

/-- The premises of `Invariant.Holds.lift_finalTree` at `letSome (dec y; unreachable)` from the
checker state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`: the checker
accepts the body, which moves the token of `p` into the new cell, and its logical run lifts to a
counted run that also reaches `unreachable`. -/
theorem letSomeDecUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        Invariant.oneCell (letSome (.dec (uniqFVarId 2) 1 true false none (.unreach obj)))
        resultC ∧
      Invariant.Lifted (primitives := primitives) [] (.unreachable someCell) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hreadY : someCell.read (uniqFVarId 2) = some (.heap 1) := by
    simp [someCell, Runtime.State.read, Runtime.State.write]
    rfl
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty someCell
      (.dec (uniqFVarId 2) 1 true false none (.unreach obj)) (.unreachable someCell) :=
    .decrement hreadY rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      (letSome (.dec (uniqFVarId 2) 1 true false none (.unreach obj))) (.unreachable someCell) :=
    .letStep (.constructor (.cons (.fvar hread) .nil) rfl) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.constructor rfl rfl rfl (fun x hx => ?_) (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => ?_)) hexec Invariant.oneCell_holds
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · simp only [List.mem_singleton, Arg.fvar.injEq] at hx
    rw [hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hread⟩

/-- `letSome decUnreach` decrements `p` after its token moved into the new cell: the checker
rejects it with `Rule.dead`. -/
theorem letSomeDecP_rejected :
    checkCodeWithFuel 3 emptyCtx Invariant.ownedP (letSome decUnreach) = .error .dead := by
  with_unfolding_all rfl

/-- `p` read as `.heap 0`, a cell with tag 0, no object field, the `USize` fields `usizeFields`,
the scalar bytes `scalarBytes` and count 1. -/
def scalarCell (usizeFields : List UInt64) (scalarBytes : List UInt8) : Runtime.State where
  locals := Invariant.oneCell.locals
  heap := fun address => if address = 0 then
    some { Invariant.cell with payload := .constructor [] usizeFields scalarBytes } else none
  next := 1

/-- `Holds` for `Invariant.ownedP` on `scalarCell` with no frame and no reuse cells: the token of
`p` is `.heap 0`, the count of cell 0. -/
theorem scalarCell_holds (usizeFields : List UInt64) (scalarBytes : List UInt8) :
    Invariant.Holds Invariant.ownedP [] [] (scalarCell usizeFields scalarBytes)
      (scalarCell usizeFields scalarBytes) := by
  have hentry : Invariant.Entry [.heap 0] (scalarCell usizeFields scalarBytes)
      (scalarCell usizeFields scalarBytes) := by
    refine Invariant.Entry.refl (fun address object hlookup => ?_)
      (fun address object references hlookup hreferences => ?_) (fun address hmem => ?_)
    · by_cases haddress : address = 0
      · subst haddress; simp [scalarCell, Invariant.cell]
      · simp [scalarCell, haddress] at hlookup
    · by_cases haddress : address = 0
      · subst haddress
        simp only [scalarCell, ↓reduceIte, Option.some.injEq] at hlookup
        subst hlookup
        cases hreferences
        simp [scalarCell, Invariant.cell, Runtime.State.heapOwnedCount, Runtime.Heap.ownedCountUpTo,
          Runtime.Heap.ownedContribution, Runtime.HeapObject.synchronousOwnedCount,
          Runtime.Payload.synchronousChildren?, Runtime.ownedAddressCount]
      · simp [scalarCell, haddress] at hlookup
    · cases List.mem_singleton.mp hmem
      simp [scalarCell, Invariant.cell]
  have htokens : Invariant.tokensOf (scalarCell usizeFields scalarBytes) Invariant.ownedP ++ [] =
      [.heap 0] := by
    simp [Invariant.ownedP, Invariant.tokensOf, Invariant.varTokens, scalarCell, Invariant.oneCell,
      Runtime.State.read, Kind.tokens]
  exact Invariant.Holds.of_entry (htokens ▸ hentry) (by simp [Invariant.ownedP])

/-- In `scalarCell` the local `p` points to the present cell, which has no object field. -/
theorem scalarCell_present (usizeFields : List UInt64) (scalarBytes : List UInt8) :
    Invariant.ObjectsPresent (scalarCell usizeFields scalarBytes) := by
  refine ⟨fun fvarId address hread => ?_, fun address object fields usizeFields' scalarBytes'
    hlookup hpayload value hmem => ?_⟩
  · simp only [scalarCell, Invariant.oneCell, Runtime.State.read] at hread
    split at hread
    · cases hread
      simp [scalarCell, Invariant.cell]
    · cases hread
  · by_cases haddress : address = 0
    · subst haddress
      simp only [scalarCell, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      simp only [Runtime.Payload.constructor.injEq] at hpayload
      obtain ⟨rfl, -, -⟩ := hpayload
      cases hmem
    · simp [scalarCell, haddress] at hlookup

/-- Every object of `scalarCell` has synchronous children, all present: its cell has none. -/
theorem scalarCell_children (usizeFields : List UInt64) (scalarBytes : List UInt8) :
    Invariant.ChildrenPresent (scalarCell usizeFields scalarBytes) := by
  intro address object hlookup
  by_cases haddress : address = 0
  · subst haddress
    simp only [scalarCell, ↓reduceIte, Option.some.injEq] at hlookup
    subst hlookup
    exact ⟨[], rfl, fun _ hmem => by cases hmem⟩
  · simp [scalarCell, haddress] at hlookup

/-- `let n : USize := uproj[0] p; body`, binding the variable `n` that `uniqFVarId 2` names. -/
def letUSize (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .uproj 0 (uniqFVarId 1)
  .let { fvarId := uniqFVarId 2, binderName := `n, type := .const ``USize [], value } body

/-- The premises of `Invariant.Holds.lift_finalTree` at `letUSize decUnreach` from the checker
state `Invariant.ownedP`, which `scalarCell [7] []` reads as `.heap 0`: the checker accepts the
body, and its logical run, which reads the `USize` field `7`, lifts to a counted run that also
reaches `unreachable`. -/
theorem letUSizeDecUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        (scalarCell [7] []) (letUSize decUnreach) resultC ∧
      Invariant.Lifted (primitives := primitives) []
        (.unreachable ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7)))) resultC := by
  have hreadP : (scalarCell [7] []).read (uniqFVarId 1) = some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read]
  have hread : ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty
      ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))) decUnreach
      (.unreachable ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7)))) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty (scalarCell [7] [])
      (letUSize decUnreach)
      (.unreachable ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7)))) :=
    .letStep (.usizeProjection hreadP
      (Runtime.USizeProjection.constructor rfl rfl (by decide) rfl)) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.usizeProjection rfl rfl (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => hx)) hexec (scalarCell_holds [7] [])
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) (scalarCell_present [7] []) (scalarCell_children [7] [])
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letUSize` of `dec p; dec p; unreachable` decrements `p` twice from one token: the checker
rejects it with `Rule.dead`. -/
theorem letUSizeDecTwice_rejected :
    checkCodeWithFuel 4 emptyCtx Invariant.ownedP
      (letUSize (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `uset p[0] := n; body`, which stores the `USize` local `n` into the field 0 of `p`. -/
def usetP (body : Code .impure) : Code .impure :=
  .uset (uniqFVarId 1) 0 (uniqFVarId 2) body

/-- The premises of `Invariant.Holds.lift_finalTree` at `letUSize (usetP decUnreach)` from the
checker state `Invariant.ownedP`, which `scalarCell [7] []` reads as `.heap 0`: the checker
accepts the body, and its logical run, which reads the `USize` field `7` of `p` and stores it
back, lifts to a counted run that also reaches `unreachable`. -/
theorem letUSizeUsetDecUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        (scalarCell [7] []) (letUSize (usetP decUnreach)) resultC ∧
      Invariant.Lifted (primitives := primitives) []
        (.unreachable (((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).replaceObject
          0 ({ Invariant.cell with payload := .constructor [] [7] [] }.withUSizeField 0 7)))
        resultC := by
  have hreadP : (scalarCell [7] []).read (uniqFVarId 1) = some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read]
  have hread : ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hreadN : ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).read
      (uniqFVarId 2) = some (.scalar (.usize 7)) := by
    simp [Runtime.State.read, Runtime.State.write]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty
      (((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).replaceObject 0
        ({ Invariant.cell with payload := .constructor [] [7] [] }.withUSizeField 0 7))
      decUnreach
      (.unreachable (((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).replaceObject 0
        ({ Invariant.cell with payload := .constructor [] [7] [] }.withUSizeField 0 7))) :=
    have hread' : (((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).replaceObject 0
        ({ Invariant.cell with payload := .constructor [] [7] [] }.withUSizeField 0 7)).read
          (uniqFVarId 1) = some (.heap 0) := hread
    .decrement hread' rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty
      ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))) (usetP decUnreach)
      (.unreachable (((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).replaceObject 0
        ({ Invariant.cell with payload := .constructor [] [7] [] }.withUSizeField 0 7))) :=
    .usizeSet hread hreadN (Runtime.USizeSet.constructor rfl rfl (by decide) (by decide)) hexec
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty (scalarCell [7] [])
      (letUSize (usetP decUnreach))
      (.unreachable (((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).replaceObject 0
        ({ Invariant.cell with payload := .constructor [] [7] [] }.withUSizeField 0 7))) :=
    .letStep (.usizeProjection hreadP
      (Runtime.USizeProjection.constructor rfl rfl (by decide) rfl)) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.usizeProjection rfl rfl (by decide)
      (.usizeSet (.final (.decrement (.unreach [] obj)) fun x hx => hx))) hexec
    (scalarCell_holds [7] [])
    (fuel := 4) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) (scalarCell_present [7] []) (scalarCell_children [7] [])
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letUSize (usetP …)` of `dec p; dec p; unreachable` decrements `p` twice from one token: the
checker rejects it with `Rule.dead`. -/
theorem letUSizeUsetDecTwice_rejected :
    checkCodeWithFuel 5 emptyCtx Invariant.ownedP
      (letUSize (usetP (.dec (uniqFVarId 1) 1 true false none decUnreach))) = .error .dead := by
  with_unfolding_all rfl

/-- `let b : UInt8 := sproj[0, 0] p; sset p[0, 0] : UInt8 := b; body`, which reads the byte at
offset 0 of `p` into `b` (named by `uniqFVarId 2`) and stores it back. -/
def letByteSet (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .sproj 0 0 (uniqFVarId 1)
  .let { fvarId := uniqFVarId 2, binderName := `b, type := .const ``UInt8 [], value }
    (.sset (uniqFVarId 1) 0 0 (uniqFVarId 2) (.const ``UInt8 []) body)

/-- The premises of `Invariant.Holds.lift_finalTree` at `letByteSet decUnreach` from the checker
state `Invariant.ownedP`, which `scalarCell [] [5]` reads as `.heap 0`, with the same primitive set
on both sides (so the same byte order): the checker accepts the body, and its logical run lifts to
a counted run that also reaches `unreachable`. -/
theorem letByteSetDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
        (scalarCell [] [5]) (letByteSet decUnreach) resultC ∧
      Invariant.Lifted (primitives := primitives) []
        (.unreachable (((scalarCell [] [5]).write (uniqFVarId 2) (.scalar (.uint8 5))).replaceObject
          0 ({ Invariant.cell with payload := .constructor [] [] [5] }.withScalarBytes 0 [5])))
        resultC := by
  have hbytes : (Runtime.Scalar.uint8 5).storedBytes? primitives.byteOrder = some [5] := by
    cases primitives.byteOrder <;> rfl
  have hreadP : (scalarCell [] [5]).read (uniqFVarId 1) = some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read]
  have hread : ((scalarCell [] [5]).write (uniqFVarId 2) (.scalar (.uint8 5))).read
      (uniqFVarId 1) = some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hreadB : ((scalarCell [] [5]).write (uniqFVarId 2) (.scalar (.uint8 5))).read
      (uniqFVarId 2) = some (.scalar (.uint8 5)) := by
    simp [Runtime.State.read, Runtime.State.write]
  have hread' : (((scalarCell [] [5]).write (uniqFVarId 2) (.scalar (.uint8 5))).replaceObject 0
      ({ Invariant.cell with payload := .constructor [] [] [5] }.withScalarBytes 0 [5])).read
        (uniqFVarId 1) = some (.heap 0) := hread
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty
      ((scalarCell [] [5]).write (uniqFVarId 2) (.scalar (.uint8 5)))
      (.sset (uniqFVarId 1) 0 0 (uniqFVarId 2) (.const ``UInt8 []) decUnreach)
      (.unreachable (((scalarCell [] [5]).write (uniqFVarId 2) (.scalar (.uint8 5))).replaceObject
        0 ({ Invariant.cell with payload := .constructor [] [] [5] }.withScalarBytes 0 [5]))) :=
    .scalarSet hread hreadB
      (Runtime.ScalarSet.constructor (scalar := .uint8 5) rfl rfl rfl rfl hbytes (by decide))
      (.decrement hread' rfl .unreachable)
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty (scalarCell [] [5])
      (letByteSet decUnreach)
      (.unreachable (((scalarCell [] [5]).write (uniqFVarId 2) (.scalar (.uint8 5))).replaceObject
        0 ({ Invariant.cell with payload := .constructor [] [] [5] }.withScalarBytes 0 [5]))) :=
    .letStep (.scalarProjection hreadP
      (Runtime.ScalarProjection.constructor (scalar := .uint8 5) rfl rfl rfl rfl hbytes
        (by decide) rfl)) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.scalarProjection rfl rfl rfl (by decide)
      (.scalarSet rfl (.final (.decrement (.unreach [] obj)) fun x hx => hx))) hexec
    (scalarCell_holds [] [5]) (fuel := 4) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP])
    (by decide) (fun x hx => ?_) (fun x hx => ?_) (scalarCell_present [] [5])
    (scalarCell_children [] [5])
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letByteSet` of `dec p; dec p; unreachable` decrements `p` twice from one token: the checker
rejects it with `Rule.dead`. -/
theorem letByteSetDecTwice_rejected :
    checkCodeWithFuel 5 emptyCtx Invariant.ownedP
      (letByteSet (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `let x : UInt8 := 5; body`, binding the variable `x` that `uniqFVarId 2` names to a literal. -/
def letLit (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .lit (.uint8 5)
  .let { fvarId := uniqFVarId 2, binderName := `x, type := .const ``UInt8 [], value } body

/-- The premises of `Invariant.Holds.lift_finalTree` at `letLit decUnreach` from the checker state
`Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`, when both primitive sets evaluate
literals by `Runtime.LiteralEvaluation limits` (`scalarLiteral_of_evaluation`): the checker accepts
the body, and its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem letLitDecUnreach_lifted (primitives primitives' : Runtime.Primitives)
    (limits : RuntimeLimits) :
    ∃ resultC, Exec (Runtime.model (primitives'.withConcreteLiteral
        limits).withConcreteReferenceEffects) JoinEnv.empty Invariant.oneCell (letLit decUnreach)
        resultC ∧
      Invariant.Lifted (primitives := primitives.withConcreteLiteral limits) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.scalar (.uint8 5)))) resultC := by
  have hread : (Invariant.oneCell.write (uniqFVarId 2) (.scalar (.uint8 5))).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hexec : Exec (Source.ghostRC (Runtime.model (primitives.withConcreteLiteral limits)))
      JoinEnv.empty (Invariant.oneCell.write (uniqFVarId 2) (.scalar (.uint8 5))) decUnreach
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.scalar (.uint8 5)))) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model (primitives.withConcreteLiteral limits)))
      JoinEnv.empty Invariant.oneCell (letLit decUnreach)
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.scalar (.uint8 5)))) :=
    .letStep (.literal Runtime.LiteralEvaluation.uint8) hexec
  have hlit : Invariant.ScalarLiteral (primitives.withConcreteLiteral limits)
      (primitives'.withConcreteLiteral limits) (.uint8 5) :=
    Invariant.scalarLiteral_of_evaluation (Runtime.withConcreteLiteral_refines _ _) rfl
      (fun _ h => nomatch h) fun _ h => nomatch h
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.letScalar (.literal hlit) rfl (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => hx)) hexec Invariant.oneCell_holds
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, by simp [Invariant.oneCell, Runtime.State.read]⟩

/-- `letLit` of `dec p; dec p; unreachable` decrements `p` twice from one token: the checker
rejects it with `Rule.dead`. -/
theorem letLitDecTwice_rejected :
    checkCodeWithFuel 4 emptyCtx Invariant.ownedP
      (letLit (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `let n : USize := unbox p; body`, binding the variable `n` that `uniqFVarId 2` names to the
`USize` that the box `p` holds. -/
def letUnbox (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .unbox (uniqFVarId 1)
  .let { fvarId := uniqFVarId 2, binderName := `n, type := ImpureType.usize, value } body

/-- The premises of `Invariant.Holds.lift_finalTree` at `letUnbox decUnreach` from the checker
state `Invariant.ownedP`, which `scalarCell [7] []` reads as `.heap 0`, a box of the `USize` `7`,
when both runs unbox by `Runtime.UnboxEvaluation` (`Primitives.withConcreteBoxing`, which gives
`ConcreteUnbox`): the checker accepts the body, and its logical run lifts to a counted run that
also reaches `unreachable`. -/
theorem letUnboxDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteBoxing.withConcreteReferenceEffects)
        JoinEnv.empty (scalarCell [7] []) (letUnbox decUnreach) resultC ∧
      Invariant.Lifted (primitives := primitives.withConcreteBoxing) []
        (.unreachable ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7)))) resultC := by
  have hreadP : (scalarCell [7] []).read (uniqFVarId 1) = some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read]
  have hread : ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives.withConcreteBoxing)) JoinEnv.empty
      ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))) decUnreach
      (.unreachable ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7)))) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives.withConcreteBoxing)) JoinEnv.empty
      (scalarCell [7] []) (letUnbox decUnreach)
      (.unreachable ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7)))) :=
    .letStep (.unbox hreadP (Runtime.UnboxEvaluation.usize rfl rfl rfl)) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1])
    (.letScalar (.unbox ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩) rfl (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => hx)) hexec (scalarCell_holds [7] [])
    (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) (scalarCell_present [7] []) (scalarCell_children [7] [])
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letUnbox` of `dec p; dec p; unreachable` decrements `p` twice from one token: the checker
rejects it with `Rule.dead`. -/
theorem letUnboxDecTwice_rejected :
    checkCodeWithFuel 4 emptyCtx Invariant.ownedP
      (letUnbox (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `let b : obj := box n; body`, binding the variable `b` that `uniqFVarId 3` names to the box of
the `USize` local `n` that `uniqFVarId 2` names. -/
def letBox (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .box ImpureType.usize (uniqFVarId 2)
  .let { fvarId := uniqFVarId 3, binderName := `b, type := obj, value } body

/-- The state after `letUnbox (letBox …)` from `scalarCell [7] []` at the byte order `order`: `n`
holds the `USize` `7`, and `b` the new box of it. -/
def boxedState (order : Runtime.ByteOrder) : Runtime.State :=
  let allocation := ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).allocate
    (Runtime.HeapObject.initialBoxedScalar order (.usize 7))
  allocation.1.write (uniqFVarId 3) allocation.2

/-- The premises of `Invariant.Holds.lift_finalTree` at `letUnbox (letBox decUnreach)` from the
checker state `Invariant.ownedP`, which `scalarCell [7] []` reads as `.heap 0`, a box of the
`USize` `7`, when both runs box and unbox by `Runtime.BoxEvaluation` and
`Runtime.UnboxEvaluation` (`Primitives.withConcreteBoxing`, which gives `ConcreteBox` and
`ConcreteUnbox`): the checker accepts the body, whose `box` allocates a new cell in both states,
and its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem letUnboxBoxDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives.withConcreteBoxing.withConcreteReferenceEffects)
        JoinEnv.empty (scalarCell [7] []) (letUnbox (letBox decUnreach)) resultC ∧
      Invariant.Lifted (primitives := primitives.withConcreteBoxing) []
        (.unreachable (boxedState primitives.byteOrder)) resultC := by
  have hreadP : (scalarCell [7] []).read (uniqFVarId 1) = some (.heap 0) := by
    simp [scalarCell, Invariant.oneCell, Runtime.State.read]
  have hreadN : ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))).read
      (uniqFVarId 2) = some (.scalar (.usize 7)) := by
    simp [Runtime.State.read, Runtime.State.write]
  have hread : (boxedState primitives.byteOrder).read (uniqFVarId 1) = some (.heap 0) := by
    simp [boxedState, scalarCell, Invariant.oneCell, Runtime.State.read, Runtime.State.write,
      Runtime.State.allocate]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives.withConcreteBoxing)) JoinEnv.empty
      (boxedState primitives.byteOrder) decUnreach
      (.unreachable (boxedState primitives.byteOrder)) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model primitives.withConcreteBoxing)) JoinEnv.empty
      ((scalarCell [7] []).write (uniqFVarId 2) (.scalar (.usize 7))) (letBox decUnreach)
      (.unreachable (boxedState primitives.byteOrder)) :=
    .letStep (.box hreadN Runtime.BoxEvaluation.usize) hexec
  have hexec : Exec (Source.ghostRC (Runtime.model primitives.withConcreteBoxing)) JoinEnv.empty
      (scalarCell [7] []) (letUnbox (letBox decUnreach))
      (.unreachable (boxedState primitives.byteOrder)) :=
    .letStep (.unbox hreadP (Runtime.UnboxEvaluation.usize rfl rfl rfl)) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1])
    (.letScalar (.unbox ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩) rfl (by decide)
      (.box rfl rfl ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (by decide)
        (.final (.decrement (.unreach [] obj)) fun x hx => hx))) hexec (scalarCell_holds [7] [])
    (fuel := 4) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP]) (by decide)
    (fun x hx => ?_) (fun x hx => ?_) (scalarCell_present [7] []) (scalarCell_children [7] [])
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letUnbox (letBox …)` of `dec p; dec p; unreachable` decrements `p` twice from one token: the
checker rejects it with `Rule.dead`. -/
theorem letUnboxBoxDecTwice_rejected :
    checkCodeWithFuel 5 emptyCtx Invariant.ownedP
      (letUnbox (letBox (.dec (uniqFVarId 1) 1 true false none decUnreach))) = .error .dead := by
  with_unfolding_all rfl

/-- The state after `let z := pap f p` from `Invariant.oneCell` at the arity 2: the closure of `f`
with the fixed argument `.heap 0`, bound to `z`. -/
def papCell : Runtime.State :=
  let allocation := Invariant.oneCell.allocateClosure `f 2 [.heap 0]
  allocation.1.write (uniqFVarId 2) allocation.2

/-- The premises of `Invariant.Holds.lift_finalTree` at `let z := pap f p; dec z; unreachable` from
the checker state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`, when both runs
apply partially by `closurePartialApply arityTwo` (`Primitives.withPartialApply`, which gives
`ConcretePap`): the checker accepts the body, which moves the token of `p` into the closure, and its
logical run lifts to a counted run that also reaches `unreachable`. -/
theorem papDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC,
      Exec (Runtime.model (primitives.withPartialApply arityTwo).withConcreteReferenceEffects)
        JoinEnv.empty Invariant.oneCell
        (.let papP (.dec (uniqFVarId 2) 1 true false none (.unreach obj))) resultC ∧
      Invariant.Lifted (primitives := primitives.withPartialApply arityTwo) []
        (.unreachable papCell) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hreadZ : papCell.read (uniqFVarId 2) = some (.heap 1) := by
    simp [papCell, Runtime.State.read, Runtime.State.write]
    rfl
  have hexec : Exec (Source.ghostRC (Runtime.model (primitives.withPartialApply arityTwo)))
      JoinEnv.empty papCell (.dec (uniqFVarId 2) 1 true false none (.unreach obj))
      (.unreachable papCell) :=
    .decrement hreadZ rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model (primitives.withPartialApply arityTwo)))
      JoinEnv.empty Invariant.oneCell
      (.let papP (.dec (uniqFVarId 2) 1 true false none (.unreach obj))) (.unreachable papCell) :=
    .letStep (.partialApply (.cons (.fvar hread) .nil) (Runtime.closurePartialApply_iff.mpr
      ⟨2, rfl, Nat.one_lt_two, fun value hvalue => by
        rw [List.mem_singleton.mp hvalue]; trivial, rfl, rfl⟩)) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.partialApplication rfl ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
      (fun x hx => ?_) (by decide) (.final (.decrement (.unreach [] obj)) fun x hx => ?_)) hexec
    Invariant.oneCell_holds (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP])
    (by decide) (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · simp only [List.mem_singleton, Arg.fvar.injEq] at hx
    rw [hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hread⟩

/-- `let z := pap f p; dec p; unreachable` decrements `p` after its token moved into the closure:
the checker rejects it with `Rule.dead`. -/
theorem papDecP_rejected :
    checkCodeWithFuel 3 emptyCtx Invariant.ownedP (.let papP decUnreach) = .error .dead := by
  with_unfolding_all rfl

/-- `let k : obj := c; body`, binding the variable `k` that `uniqFVarId 2` names to the constant
`c`, a call without arguments. -/
def letConstant (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .fap `c #[]
  .let { fvarId := uniqFVarId 2, binderName := `k, type := obj, value } body

/-- `primitives` whose calls give `box(0)` without a change of state, on every argument list. -/
def constantPrimitives (primitives : Runtime.Primitives) : Runtime.Primitives :=
  { primitives with call := fun _ _ state state' result => state' = state ∧ result = .tagged 0 }

/-- `constantPrimitives primitives` calls every function concretely on both sides. -/
theorem constantPrimitives_concrete (primitives : Runtime.Primitives) (function : Name)
    (values : List Runtime.Value) :
    Invariant.ConcreteCall (constantPrimitives primitives) (constantPrimitives primitives)
      function values := by
  rintro logical logical' result ⟨rfl, rfl⟩
  exact ⟨rfl, fun _ _ _ => ⟨(fun _ h => nomatch h), rfl, rfl⟩⟩

/-- Every call of `constantPrimitives` returns `box(0)`, a persistent value: the premise
`hpersistent` of `Invariant.FinalTree.call` holds at every function. -/
theorem constantPrimitives_resultPersistent (primitives : Runtime.Primitives) (function : Name)
    (values : List Runtime.Value) (before after : Runtime.State) (value : Runtime.Value)
    (h : (constantPrimitives primitives).call function values before after value) :
    after.Persistent value := by
  obtain ⟨-, rfl⟩ := h
  exact fun _ h => nomatch h

/-- Every call of `constantPrimitives` returns `box(0)`, a persistent value: `DerivedCall` holds
at every function, positions and values. -/
theorem constantPrimitives_derived (primitives : Runtime.Primitives) (function : Name)
    (positions : List Nat) (values : List Runtime.Value) :
    Invariant.DerivedCall (constantPrimitives primitives) function positions values := by
  rintro _ _ _ ⟨-, rfl⟩ _ _
  exact .inl fun _ h => nomatch h

/-- The premises of `Invariant.Holds.lift_finalTree` at `letConstant decUnreach` from the checker
state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`, with the constants of
`constantPrimitives`: the checker accepts the body, and its logical run lifts to a counted run
that also reaches `unreachable`. -/
theorem letConstantDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC,
      Exec (Runtime.model (constantPrimitives primitives).withConcreteReferenceEffects)
        JoinEnv.empty Invariant.oneCell (letConstant decUnreach) resultC ∧
      Invariant.Lifted (primitives := constantPrimitives primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) resultC := by
  have hread : (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hexec : Exec (Source.ghostRC (Runtime.model (constantPrimitives primitives)))
      JoinEnv.empty (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)) decUnreach
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model (constantPrimitives primitives)))
      JoinEnv.empty Invariant.oneCell (letConstant decUnreach)
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .letStep (.fullApply .nil ⟨rfl, rfl⟩) hexec
  have hreadP : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.call rfl (.inl rfl)
      (fun values _ => constantPrimitives_concrete primitives `c values)
      (fun _ _ _ _ _ => constantPrimitives_derived primitives _ _ _)
      (fun _ => constantPrimitives_resultPersistent primitives _) (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => ?_)) hexec
    Invariant.oneCell_holds (fuel := 3) (ctx := emptyCtx) rfl (by simp [Invariant.ownedP])
    (by decide) (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · exact hx
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letConstant` of `dec p; dec p; unreachable` decrements `p` twice from one token: the checker
rejects it with `Rule.dead`. -/
theorem letConstantDecTwice_rejected :
    checkCodeWithFuel 4 emptyCtx Invariant.ownedP
      (letConstant (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- A context whose only function is `g`, imported with one parameter whose borrow flag is
`borrow`. -/
def callCtx (borrow : Bool) : Ctx :=
  { emptyCtx with witness := { imports := [(`g, [borrow])] } }

/-- `let n : UInt8 := g p; body`, binding the variable `n` that `uniqFVarId 2` names to a call of
`g` on `p` (`uniqFVarId 1`) at a type that is not a reference. -/
def letCall (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .fap `g #[.fvar (uniqFVarId 1)]
  .let { fvarId := uniqFVarId 2, binderName := `n, type := .const ``UInt8 [], value } body

/-- The premises of `Invariant.Holds.lift_finalTree` at `letCall decUnreach` from the checker state
`Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`, when `g` borrows `p`
(`callCtx true`) and both primitive sets are `constantPrimitives`: the checker accepts the body,
and its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem letCallDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC,
      Exec (Runtime.model (constantPrimitives primitives).withConcreteReferenceEffects)
        JoinEnv.empty Invariant.oneCell (letCall decUnreach) resultC ∧
      Invariant.Lifted (primitives := constantPrimitives primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) resultC := by
  have hread : (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hreadP : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model (constantPrimitives primitives)))
      JoinEnv.empty (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)) decUnreach
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model (constantPrimitives primitives)))
      JoinEnv.empty Invariant.oneCell (letCall decUnreach)
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .letStep (.fullApply (.cons (.fvar hreadP) .nil) ⟨rfl, rfl⟩) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.call rfl (.inr (.inr rfl))
      (fun values _ => constantPrimitives_concrete primitives `g values)
      (fun _ _ _ _ _ => constantPrimitives_derived primitives _ _ _)
      (fun _ => constantPrimitives_resultPersistent primitives _) (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => ?_)) hexec
    Invariant.oneCell_holds (fuel := 3) (ctx := callCtx true) (by with_unfolding_all rfl)
    (by simp [Invariant.ownedP]) (by decide) (fun x hx => ?_) (fun x hx => ?_)
    Invariant.oneCell_present.objectsPresent Invariant.oneCell_children
  · exact hx
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letCall decUnreach` when `g` takes `p` owned (`callCtx false`): the call consumes the one
token of `p`, so the checker rejects its `dec p` with `Rule.dead`. -/
theorem letCallOwnedDecUnreach_rejected :
    checkCodeWithFuel 3 (callCtx false) Invariant.ownedP (letCall decUnreach) = .error .dead := by
  with_unfolding_all rfl

/-- `let e : obj := Array.getInternalBorrowed ◾ p ◾; body`, binding the variable `e` that
`uniqFVarId 2` names to a borrowed element of the array `p` (`uniqFVarId 1`). -/
def letGetBorrowed (body : Code .impure) : Code .impure :=
  let value : LetValue .impure :=
    .fap ``Array.getInternalBorrowed #[.erased, .fvar (uniqFVarId 1), .erased]
  .let { fvarId := uniqFVarId 2, binderName := `e, type := obj, value } body

/-- The premises of `Invariant.Holds.lift_finalTree` at `letGetBorrowed decUnreach` from the
checker state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`, when both primitive
sets are `constantPrimitives`: the checker accepts the body in every context, and its logical run
lifts to a counted run that also reaches `unreachable`. -/
theorem letGetBorrowedDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC,
      Exec (Runtime.model (constantPrimitives primitives).withConcreteReferenceEffects)
        JoinEnv.empty Invariant.oneCell (letGetBorrowed decUnreach) resultC ∧
      Invariant.Lifted (primitives := constantPrimitives primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) resultC := by
  have hread : (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hreadP : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model (constantPrimitives primitives)))
      JoinEnv.empty (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)) decUnreach
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model (constantPrimitives primitives)))
      JoinEnv.empty Invariant.oneCell (letGetBorrowed decUnreach)
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .letStep (.fullApply (.cons .erased (.cons (.fvar hreadP) (.cons .erased .nil))) ⟨rfl, rfl⟩)
      hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.call rfl (.inr (.inl rfl))
      (fun values _ => constantPrimitives_concrete primitives ``Array.getInternalBorrowed values)
      (fun _ _ _ _ _ => constantPrimitives_derived primitives _ _ _)
      (fun _ => constantPrimitives_resultPersistent primitives _) (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => ?_)) hexec
    Invariant.oneCell_holds (fuel := 3) (ctx := emptyCtx) (by with_unfolding_all rfl)
    (by simp [Invariant.ownedP]) (by decide) (fun x hx => ?_) (fun x hx => ?_)
    Invariant.oneCell_present.objectsPresent Invariant.oneCell_children
  · exact hx
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letGetBorrowed` of `dec p; dec p; unreachable` decrements `p` twice from one token: the
checker rejects it with `Rule.dead`. -/
theorem letGetBorrowedDecTwice_rejected :
    checkCodeWithFuel 4 emptyCtx Invariant.ownedP
      (letGetBorrowed (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `primitives` whose calls allocate `Invariant.cell`, a constructor cell without fields, on every
argument list. -/
def allocPrimitives (primitives : Runtime.Primitives) : Runtime.Primitives :=
  { primitives with
    call := fun _ _ state state' result =>
      state' = (state.allocate Invariant.cell).1 ∧ result = .heap state.next }

/-- `allocPrimitives primitives` allocates concretely on both sides. -/
theorem allocPrimitives_allocating (primitives : Runtime.Primitives) (function : Name)
    (values : List Runtime.Value) :
    Invariant.AllocatingCall (allocPrimitives primitives) (allocPrimitives primitives) function
      values := by
  rintro logical logical' result ⟨rfl, rfl⟩
  exact ⟨Invariant.cell, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- `let s : obj := g p; body`, binding the variable `s` that `uniqFVarId 2` names to a call of `g`
on `p` (`uniqFVarId 1`) at a reference type. -/
def letCallObj (body : Code .impure) : Code .impure :=
  let value : LetValue .impure := .fap `g #[.fvar (uniqFVarId 1)]
  .let { fvarId := uniqFVarId 2, binderName := `s, type := obj, value } body

/-- The state after `let s := g p` from `Invariant.oneCell` under `allocPrimitives`: the new cell at
address 1, bound to `s`. -/
def allocCell : Runtime.State :=
  (Invariant.oneCell.allocate Invariant.cell).1.write (uniqFVarId 2) (.heap 1)

/-- The premises of `Invariant.Holds.lift_finalTree` at `let s := g p; dec s; unreachable` from the
checker state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`, when `g` takes `p`
owned (`callCtx false`) and both primitive sets are `allocPrimitives`: the checker accepts the
body, which moves the token of `p` to the callee, and its logical run lifts to a counted run that
also reaches `unreachable`. -/
theorem letCallObjAllocDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC,
      Exec (Runtime.model (allocPrimitives primitives).withConcreteReferenceEffects)
        JoinEnv.empty Invariant.oneCell
        (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj))) resultC ∧
      Invariant.Lifted (primitives := allocPrimitives primitives) [] (.unreachable allocCell)
        resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hreadS : allocCell.read (uniqFVarId 2) = some (.heap 1) := by
    simp [allocCell, Runtime.State.read, Runtime.State.write]
  have hexec : Exec (Source.ghostRC (Runtime.model (allocPrimitives primitives)))
      JoinEnv.empty allocCell (.dec (uniqFVarId 2) 1 true false none (.unreach obj))
      (.unreachable allocCell) :=
    .decrement hreadS rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model (allocPrimitives primitives)))
      JoinEnv.empty Invariant.oneCell
      (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj)))
      (.unreachable allocCell) :=
    .letStep (.fullApply (.cons (.fvar hread) .nil) ⟨rfl, rfl⟩) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.allocatingCall rfl rfl rfl rfl
      (fun values _ => allocPrimitives_allocating primitives `g values)
      (by decide) (.final (.decrement (.unreach [] obj)) fun x hx => ?_)) hexec
    Invariant.oneCell_holds (fuel := 3) (ctx := callCtx false) (by with_unfolding_all rfl)
    (by simp [Invariant.ownedP]) (by decide) (fun x hx => ?_) (fun x hx => ?_)
    Invariant.oneCell_present.objectsPresent Invariant.oneCell_children
  · rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hread⟩

/-- `let s := g p; dec p; unreachable` when `g` takes `p` owned decrements `p` after its token
moved to the callee: the checker rejects it with `Rule.dead`. -/
theorem letCallObjDecP_rejected :
    checkCodeWithFuel 3 (callCtx false) Invariant.ownedP (letCallObj decUnreach) =
      .error .dead := by
  with_unfolding_all rfl

/-- The premises of `Invariant.Holds.lift_finalTree` at `letCallObj decUnreach` from the checker
state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`, when `g` borrows `p`
(`callCtx true`) and both primitive sets are `constantPrimitives`, whose calls give the tagged
`box(0)`: the checker accepts the body, and its logical run lifts to a counted run that also
reaches `unreachable`. -/
theorem letCallObjTaggedDecUnreach_lifted (primitives : Runtime.Primitives) :
    ∃ resultC,
      Exec (Runtime.model (constantPrimitives primitives).withConcreteReferenceEffects)
        JoinEnv.empty Invariant.oneCell (letCallObj decUnreach) resultC ∧
      Invariant.Lifted (primitives := constantPrimitives primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) resultC := by
  have hread : (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)).read (uniqFVarId 1) =
      some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read, Runtime.State.write]
  have hreadP : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model (constantPrimitives primitives)))
      JoinEnv.empty (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0)) decUnreach
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .decrement hread rfl .unreachable
  have hexec : Exec (Source.ghostRC (Runtime.model (constantPrimitives primitives)))
      JoinEnv.empty Invariant.oneCell (letCallObj decUnreach)
      (.unreachable (Invariant.oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .letStep (.fullApply (.cons (.fvar hreadP) .nil) ⟨rfl, rfl⟩) hexec
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.taggedCall rfl rfl rfl rfl
      (fun values _ => constantPrimitives_concrete primitives `g values)
      (fun _ _ _ _ hcall address heq => by
        rw [hcall.2] at heq
        cases heq)
      (by decide) (.final (.decrement (.unreach [] obj)) fun x hx => ?_)) hexec
    Invariant.oneCell_holds (fuel := 3) (ctx := callCtx true) (by with_unfolding_all rfl)
    (by simp [Invariant.ownedP]) (by decide) (fun x hx => ?_) (fun x hx => ?_)
    Invariant.oneCell_present.objectsPresent Invariant.oneCell_children
  · exact hx
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hreadP⟩

/-- `letCallObj` of `dec p; dec p; unreachable` when `g` borrows `p` decrements `p` twice from one
token: the checker rejects it with `Rule.dead`. -/
theorem letCallObjDecTwice_rejected :
    checkCodeWithFuel 4 (callCtx true) Invariant.ownedP
      (letCallObj (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `jp j (z : obj) := unreachable; body`: a join point `j` (`uniqFVarId 3`) that `body` does not
jump to. -/
def jpUnused (body : Code .impure) : Code .impure :=
  .jp (.mk (uniqFVarId 3) `j #[param 4 obj false] obj (.unreach obj)) body

/-- The checker's context in search mode, with no functions. -/
def searchCtx : Ctx := { emptyCtx with search := true }

/-- The premises of `Invariant.Holds.lift_finalTree` at `jpUnused decUnreach` from the checker state
`Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`: the checker accepts the body, and
its logical run lifts to a counted run that also reaches `unreachable`. -/
theorem jpUnusedDecUnreach_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        Invariant.oneCell (jpUnused decUnreach) resultC ∧
      Invariant.Lifted (primitives := primitives) [] (.unreachable Invariant.oneCell) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      (jpUnused decUnreach) (.unreachable Invariant.oneCell) :=
    .joinPoint (.decrement hread rfl .unreachable)
  refine Invariant.Holds.lift_finalTree (names := [(uniqFVarId 1).name])
    (vars := [uniqFVarId 1]) (.joinPoint (fun _ => rfl)
      (.final (.decrement (.unreach [] obj)) fun x hx => ?_) rfl) hexec
    Invariant.oneCell_holds (fuel := 3) (ctx := searchCtx) rfl (by simp [Invariant.ownedP])
    (by decide) (fun x hx => ?_) (fun x hx => ?_) Invariant.oneCell_present.objectsPresent
    Invariant.oneCell_children
  · exact hx
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨0, hread⟩

/-- `jpUnused` of `dec p; dec p; unreachable` decrements `p` twice from one token: the checker
rejects it with `Rule.dead`. -/
theorem jpUnusedDecTwice_rejected :
    checkCodeWithFuel 4 searchCtx Invariant.ownedP
      (jpUnused (.dec (uniqFVarId 1) 1 true false none decUnreach)) = .error .dead := by
  with_unfolding_all rfl

/-- `Invariant.Tracks.perm` on `Invariant.oneCell_tracks` with the identity permutation. -/
theorem oneCell_tracks_perm :
    Invariant.Tracks .little Invariant.ownedP [] [] Invariant.oneCell Invariant.oneCell :=
  Invariant.oneCell_tracks.perm (List.Perm.refl _)

/-- `Invariant.perm_of_get?` on two variables listed in the two orders. -/
theorem perm_of_get?_twoVars :
    ([(uniqFVarId 1, { kind := .owned 1 }), (uniqFVarId 2, { kind := .scalar })] :
      State).Perm [(uniqFVarId 2, { kind := .scalar }), (uniqFVarId 1, { kind := .owned 1 })] :=
  Invariant.perm_of_get? (by simp [uniqFVarId]) (by simp [uniqFVarId])
    (fun x => by simp [or_comm]) (by simp [State.get?, uniqFVarId])

/-- `Invariant.get?_eq_lookup` on the second of two variables. -/
theorem lookup_twoVars :
    ([(uniqFVarId 1, { kind := .owned 1 }), (uniqFVarId 2, { kind := .scalar })] :
      State).lookup (uniqFVarId 2) = some { kind := .scalar } := by
  rw [← Invariant.get?_eq_lookup]
  simp [State.get?, uniqFVarId]

/-- `Invariant.bindParams_model` for one parameter of `jpUnused`, from the primitives of a run to
the ones with the concrete reference effects. -/
theorem bindParams_model_oneParam (primitives : Runtime.Primitives) :
    CertiLean.bindParams (Runtime.model primitives) [param 4 obj false] [.heap 0]
        Invariant.oneCell =
      CertiLean.bindParams (Runtime.model primitives.withConcreteReferenceEffects)
        [param 4 obj false] [.heap 0] Invariant.oneCell :=
  Invariant.bindParams_model _ _ _ _ _

/-- `Invariant.VarHolds.of_implies` from a definite `owned 1` record to a plain one. -/
theorem varHolds_of_implies_owned :
    Invariant.VarHolds .little [] Invariant.oneCell Invariant.oneCell { kind := .owned 1 }
      (.heap 0) :=
  Invariant.VarHolds.of_implies (site := { kind := .owned 1, definite := true }) (keys := [])
    ⟨by simp, by simp, by simp, by simp⟩ rfl (by simp) (by simp) (by simp)

/-- `Invariant.Values.withEntry` for the site `ownedP` with itself as the entry state, the
implications from the checker's comparison (`Invariant.implies_of_entryCheck`). -/
theorem ownedP_values_withEntry :
    Invariant.Values .little (Invariant.withEntry Invariant.ownedP Invariant.ownedP)
      Invariant.oneCell Invariant.oneCell :=
  Invariant.Values.withEntry Invariant.oneCell_tracks.values
    (Invariant.implies_of_entryCheck rfl)
    (fun x var record hmem hlookup => by
      simp only [Invariant.ownedP, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simp [Invariant.ownedP] at hlookup
      subst hlookup
      simp)

/-- `Invariant.Values.bindParams`: `ownedP` keeps `Values` when the parameter of `jpUnused` is
bound to `.heap 0` in both states. -/
theorem ownedP_values_bindParams (primitives : Runtime.Primitives) :
    Invariant.Values .little Invariant.ownedP
      (Invariant.oneCell.write (uniqFVarId 4) (.heap 0))
      (Invariant.oneCell.write (uniqFVarId 4) (.heap 0)) :=
  Invariant.Values.bindParams (primitives := primitives) (primitives' := primitives)
    (params := [param 4 obj false]) (values := [.heap 0]) Invariant.oneCell_tracks.values
    (fun address object h => by
      simp only [Invariant.oneCell] at h
      split at h
      · subst_vars
        decide
      · cases h)
    (fun entry hmem other hother => by
      simp only [Invariant.ownedP, List.mem_singleton] at hmem hother
      subst hmem hother
      simp [param, uniqFVarId])
    rfl rfl

/-- `Invariant.Values.filter` on `ownedP`, keeping its variable `p`. -/
theorem ownedP_values_filter :
    Invariant.Values .little (Invariant.ownedP.filter fun entry => entry.1 == uniqFVarId 1)
      Invariant.oneCell Invariant.oneCell :=
  Invariant.Values.filter Invariant.oneCell_tracks.values _ (fun entry hmem => by
    simp only [Invariant.ownedP, List.mem_filter, List.mem_singleton] at hmem
    obtain ⟨rfl, -⟩ := hmem
    simp)

/-- `Invariant.Values.jump_site` on `oneCell_tracks` for `jmp k p` in check mode to
`k := oneJoin`: the visible site `p` with its record `owned 0` in the entry state has `Values`
(the entry records of `oneJoin` have no field or slot facts). -/
theorem oneCell_values_jump_site (ctx : Ctx) :
    Invariant.Values .little (Invariant.withEntry Invariant.oneJoin.entry
      ((CertiLean.Source.Ownership.normalize [(uniqFVarId 1, { kind := .owned 0 })]).filter
        fun entry => Invariant.oneJoin.domain.contains entry.1)) Invariant.oneCell
      Invariant.oneCell :=
  Invariant.Values.jump_site (fuel := 0) (ctx := Invariant.jumpCtx ctx)
    (target := uniqFVarId 6) (args := #[.fvar (uniqFVarId 1)]) (out := {})
    Invariant.oneCell_tracks.values rfl rfl rfl rfl
    (by simp [Invariant.EntryOrigins, Invariant.oneJoin])
    (by simp [Invariant.oneJoin, Invariant.ownedP])

/-- `Invariant.Values.jump_entry` for `jmp k p` in check mode to `k := oneJoin` on `oneCell_tracks`,
with the parameter `q` of `k` bound to `.heap 0`: the records of `q` and the visible site have
`Values`. -/
theorem oneCell_values_jump_entry (ctx : Ctx) (primitives : Runtime.Primitives) :
    Invariant.Values .little (Invariant.paramRecords Invariant.oneJoin.params
      (Invariant.entryParams Invariant.oneJoin [.fvar (uniqFVarId 1)]) ++
      Invariant.withEntry Invariant.oneJoin.entry
      ((CertiLean.Source.Ownership.normalize [(uniqFVarId 1, { kind := .owned 0 })]).filter
        fun entry => Invariant.oneJoin.domain.contains entry.1))
      (Invariant.oneCell.write (uniqFVarId 5) (.heap 0))
      (Invariant.oneCell.write (uniqFVarId 5) (.heap 0)) :=
  Invariant.Values.jump_entry (primitives := primitives) (primitives' := primitives) (fuel := 0)
    (ctx := Invariant.jumpCtx ctx) (target := uniqFVarId 6) (args := #[.fvar (uniqFVarId 1)])
    (out := {}) (values := [.heap 0]) Invariant.oneCell_tracks.values
    (fun address object h => by
      simp only [Invariant.oneCell] at h
      split at h
      · subst_vars
        decide
      · cases h)
    rfl rfl rfl rfl
    (by simp [Invariant.EntryOrigins, Invariant.oneJoin])
    (by simp [Invariant.oneJoin, Invariant.ownedP])
    (fun entry hmem param hparam => by
      simp only [Invariant.ownedP, List.mem_singleton] at hmem
      simp only [Invariant.oneJoin, List.mem_singleton] at hparam
      subst hmem hparam
      simp [Invariant.joinParam, uniqFVarId])
    rfl rfl
    (fun entry hmem value hread => by
      simp [Invariant.paramRecords, Invariant.entryParams, Invariant.oneJoin,
        Invariant.joinParam] at hmem
      subst hmem
      exact ⟨by simp, by simp, by simp, by simp⟩)


/-- `Invariant.Tracks.jump_entry` for `jmp k p` in check mode to `k := oneJoin` on
`oneCell_tracks`, binding the parameter `q` of `oneJoin` to the value `.heap 0` of `p`, for every
two primitive sets: the counted state binds `q` as well, and `Tracks` holds for the entry state of
`oneJoin` (the entry kind of `q` is `owned 1`, so no persistent value is needed). -/
theorem oneCell_tracks_jump_entry (ctx : Ctx) (primitives primitives' : Runtime.Primitives) :
    ∃ counted, CertiLean.bindParams (Runtime.model primitives') [Invariant.joinParam]
        [.heap 0] Invariant.oneCell = some counted ∧
      Invariant.Tracks .little Invariant.oneJoin.entry [] []
        (Invariant.oneCell.write (uniqFVarId 5) (.heap 0)) counted :=
  Invariant.Tracks.jump_entry (primitives := primitives) (fuel := 0) (ctx := Invariant.jumpCtx ctx)
    (target := uniqFVarId 6) (args := #[.fvar (uniqFVarId 1)]) (out := {})
    (join := Invariant.oneJoin) Invariant.oneCell_tracks rfl rfl rfl rfl
    (.cons (.fvar (show Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) by
      simp [Invariant.oneCell, Runtime.State.read])) .nil)
    (by simp [Invariant.ownedP, Invariant.oneJoin, Invariant.joinParam, uniqFVarId])
    (by simp [Invariant.oneJoin]) rfl
    (by simp [Invariant.oneJoin, uniqFVarId])
    (by simp [Invariant.oneJoin, Invariant.joinParam])
    (by simp [Invariant.EntryOrigins, Invariant.oneJoin])
    (by simp [Invariant.oneJoin, Invariant.ownedP])
    (fun param arg hmem hkind => by
      simp [Invariant.oneJoin] at hmem
      obtain ⟨rfl, -⟩ := hmem
      simp [Invariant.oneJoin, Invariant.joinParam, uniqFVarId] at hkind)


/-- The join point `k (q) := dec q; unreachable` with the parameter `q` of `Invariant.oneJoin`. -/
def decJoin : FunDecl .impure :=
  .mk (uniqFVarId 6) `k #[Invariant.joinParam] obj
    (.dec (uniqFVarId 5) 1 true false none (.unreach obj))

@[simp] theorem decJoin_fvarId : decJoin.fvarId = uniqFVarId 6 := rfl

@[simp] theorem decJoin_params : decJoin.params = #[Invariant.joinParam] := rfl

/-- `jp k (q) := dec q; unreachable; jmp k p`. -/
def joinJump : Code .impure :=
  .jp decJoin (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])

/-- The check-mode context whose witness gives `k` the entry state of `Invariant.oneJoin`. -/
def joinCtx : Ctx :=
  { emptyCtx with entries := [(uniqFVarId 6, Invariant.oneJoin.entry)] }

/-- `Invariant.JoinsLift.lift_joinPoint` at `joinJump` from `Invariant.oneCell_tracks` (the checker
state `Invariant.ownedP`, which `Invariant.oneCell` reads as `.heap 0`): the checker accepts the
body in check mode, and its logical run, which jumps to `k` with `q := .heap 0` and reaches
`unreachable` after `dec q`, lifts to a counted run that also reaches `unreachable`. -/
theorem joinJump_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        Invariant.oneCell joinJump resultC ∧
      Invariant.Lifted (primitives := primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 5) (.heap 0))) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty Invariant.oneCell
      joinJump (.unreachable (Invariant.oneCell.write (uniqFVarId 5) (.heap 0))) :=
    .joinPoint (.jump (show JoinEnv.empty.insert decJoin (uniqFVarId 6) = some decJoin from
        rfl) (.cons (.fvar hread) .nil) rfl
      (.decrement (show (Invariant.oneCell.write (uniqFVarId 5) (.heap 0)).read (uniqFVarId 5) =
        some (.heap 0) by simp [Runtime.State.read, Runtime.State.write]) rfl .unreachable))
  refine Invariant.JoinsLift.lift_joinPoint (objects := fun (join : Join) => join.params.map Param.fvarId)
    (names := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (entry := Invariant.oneJoin.entry)
    (join := Invariant.oneJoin) (fuel := 2) (ctx := joinCtx) (out := {}) (byteOrder := .little)
    trivial Invariant.oneCell_tracks hexec rfl rfl rfl rfl (by simp [joinCtx, emptyCtx])
    (by simp [Invariant.ownedP, Invariant.joinParam, uniqFVarId]) (by simp)
    (.final (.decrement (.unreach [] obj)) fun x hx => hx)
    (by simp [Invariant.EntryOrigins, Invariant.oneJoin]) (by simp [Invariant.oneJoin])
    (by decide) (fun x hx => ?_) rfl
    (by simp [Invariant.ownedP, Invariant.oneJoin, Invariant.joinParam, uniqFVarId])
    (by simp [Invariant.oneJoin, Invariant.ownedP]) (fun param arg hmem hkind => ?_)
    (fun values bound hargs hbind => Invariant.bindParams_heap hargs hbind
      (by simp [Invariant.oneJoin]) fun x hx => .inr ⟨Invariant.joinParam, uniqFVarId 1,
        by simp [Invariant.oneJoin], by rw [List.mem_singleton.mp hx], 0, hread⟩)
    Invariant.oneCell_present.objectsPresent Invariant.oneCell_children
  · rw [List.mem_singleton.mp hx]
    rfl
  · simp [Invariant.oneJoin] at hmem
    obtain ⟨rfl, -⟩ := hmem
    simp [Invariant.oneJoin, Invariant.joinParam, uniqFVarId] at hkind

/-- `Invariant.JoinsLift` for the context `[(k, oneJoin)]` of `Invariant.jumpCtx` under the join
environment with `decJoin`: `Invariant.oneJoin` is `JoinReady`, and the body `dec q; unreachable`
of `decJoin` is a `FinalTree` that the checker accepts from the entry state of `oneJoin`, when its
parameter `q` holds an object: `Invariant.JoinsLift.joinPoint` from the checker's acceptance of `joinJump`
under `joinCtx`, which has no join point. -/
theorem decJoin_joinsLift (primitives primitives' : Runtime.Primitives) :
    Invariant.JoinsLift primitives primitives' .little (fun (join : Join) => join.params.map Param.fvarId)
      (JoinEnv.empty.insert decJoin) [(uniqFVarId 6, Invariant.oneJoin)] :=
  (Invariant.JoinsLift.joinPoint (names := [(uniqFVarId 5).name, (uniqFVarId 1).name])
    (fuel := 3) (ctx := joinCtx) (state := Invariant.ownedP) (out := {})
    (entry := Invariant.oneJoin.entry) (next := .jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])
    trivial rfl rfl rfl rfl (by simp [joinCtx, emptyCtx]) (by simp [Invariant.ownedP])
    (by simp [Invariant.ownedP, Invariant.joinParam, uniqFVarId]) (by simp)
    (.final (.decrement (.unreach [] obj)) fun x hx => hx)
    (by simp [Invariant.EntryOrigins, Invariant.oneJoin]) (by simp [Invariant.oneJoin])
    (by decide) fun x hx => by
      rw [List.mem_singleton.mp hx]
      rfl).2

/-- `Invariant.JoinsLift.lift_jump` at `jmp k p` from `Invariant.oneCell_tracks` in the context
`Invariant.jumpCtx emptyCtx` with `decJoin_joinsLift`: the logical run, which binds `q := .heap 0`
and reaches `unreachable` after `dec q`, lifts to a counted run that also reaches
`unreachable`. -/
theorem decJoin_jump_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects)
        (JoinEnv.empty.insert decJoin) Invariant.oneCell (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])
        resultC ∧
      Invariant.Lifted (primitives := primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 5) (.heap 0))) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  refine Invariant.JoinsLift.lift_jump (fuel := 0) (ctx := Invariant.jumpCtx emptyCtx) (out := {})
    (join := Invariant.oneJoin) (decJoin_joinsLift primitives primitives')
    Invariant.oneCell_tracks
    (.jump (show JoinEnv.empty.insert decJoin (uniqFVarId 6) = some decJoin from rfl)
      (.cons (.fvar hread) .nil) rfl
      (.decrement (show (Invariant.oneCell.write (uniqFVarId 5) (.heap 0)).read (uniqFVarId 5) =
        some (.heap 0) by simp [Runtime.State.read, Runtime.State.write]) rfl .unreachable))
    rfl rfl rfl (by simp [Invariant.ownedP, Invariant.oneJoin, Invariant.joinParam, uniqFVarId])
    (by simp [Invariant.oneJoin, Invariant.ownedP]) (fun param arg hmem hkind => ?_)
    (fun values bound hargs hbind => Invariant.bindParams_heap hargs hbind
      (by simp [Invariant.oneJoin]) fun x hx => .inr ⟨Invariant.joinParam, uniqFVarId 1,
        by simp [Invariant.oneJoin], by rw [List.mem_singleton.mp hx], 0, hread⟩)
    Invariant.oneCell_present.objectsPresent Invariant.oneCell_children
  simp [Invariant.oneJoin] at hmem
  obtain ⟨rfl, -⟩ := hmem
  simp [Invariant.oneJoin, Invariant.joinParam, uniqFVarId] at hkind

/-- The join point `k2 () := unreachable` without parameters. -/
def unreachJoin : FunDecl .impure :=
  .mk (uniqFVarId 7) `k2 #[] obj (.unreach obj)

@[simp] theorem unreachJoin_fvarId : unreachJoin.fvarId = uniqFVarId 7 := rfl

@[simp] theorem unreachJoin_params : unreachJoin.params = #[] := rfl

/-- `Invariant.JoinsLift.lift_joinPoint` at `jp k2 () := unreachable; jmp k p` in the context of
`k := oneJoin` (`Invariant.jumpCtx`, whose witness gives `k2` the entry state `ownedP`) with
`decJoin_joinsLift`: a jump to the OLDER join point `k` after a new one lifts, from
`Invariant.oneCell_tracks`, to a counted run that reaches `unreachable` after `dec q`. -/
theorem olderJump_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects)
        (JoinEnv.empty.insert decJoin) Invariant.oneCell
        (.jp unreachJoin (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])) resultC ∧
      Invariant.Lifted (primitives := primitives) []
        (.unreachable (Invariant.oneCell.write (uniqFVarId 5) (.heap 0))) resultC := by
  have hread : Invariant.oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [Invariant.oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) (JoinEnv.empty.insert decJoin)
      Invariant.oneCell (.jp unreachJoin (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]))
      (.unreachable (Invariant.oneCell.write (uniqFVarId 5) (.heap 0))) :=
    .joinPoint (.jump (show ((JoinEnv.empty.insert decJoin).insert unreachJoin) (uniqFVarId 6) =
        some decJoin from rfl) (.cons (.fvar hread) .nil) rfl
      (.decrement (show (Invariant.oneCell.write (uniqFVarId 5) (.heap 0)).read (uniqFVarId 5) =
        some (.heap 0) by simp [Runtime.State.read, Runtime.State.write]) rfl .unreachable))
  refine Invariant.JoinsLift.lift_joinPoint (names := [(uniqFVarId 1).name])
    (entry := Invariant.ownedP) (join := Invariant.oneJoin) (fuel := 2)
    (ctx := Invariant.jumpCtx { emptyCtx with entries := [(uniqFVarId 7, Invariant.ownedP)] })
    (out := {}) (decJoin_joinsLift primitives primitives') Invariant.oneCell_tracks hexec
    rfl rfl rfl rfl (by simp [Invariant.jumpCtx, uniqFVarId]) (by simp) (by simp)
    (.final (.unreach [] obj) fun x hx => hx)
    (by simp [Invariant.EntryOrigins, Invariant.ownedP]) (by simp [Invariant.ownedP])
    (by decide) (by simp) rfl
    (by simp [Invariant.ownedP, Invariant.oneJoin, Invariant.joinParam, uniqFVarId])
    (by simp [Invariant.oneJoin, Invariant.ownedP]) (fun param arg hmem hkind => ?_)
    (fun values bound hargs hbind => Invariant.bindParams_heap hargs hbind
      (by simp [Invariant.oneJoin]) fun x hx => .inr ⟨Invariant.joinParam, uniqFVarId 1,
        by simp [Invariant.oneJoin], by rw [List.mem_singleton.mp hx], 0, hread⟩)
    Invariant.oneCell_present.objectsPresent Invariant.oneCell_children
  simp [Invariant.oneJoin] at hmem
  obtain ⟨rfl, -⟩ := hmem
  simp [Invariant.oneJoin, Invariant.joinParam, uniqFVarId] at hkind

/-- `jp k (q) := dec q; unreachable; dec p; jmp k p` passes `p` after its only token is released:
the checker rejects it with `Rule.dead`. -/
theorem joinJumpDead_rejected :
    checkCodeWithFuel 4 joinCtx Invariant.ownedP
      (.jp decJoin (.dec (uniqFVarId 1) 1 true false none
        (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]))) = .error .dead := by
  rfl


/-- `CodeTyped` holds for the constructor `let` of `letSome` followed by the join point and the
jump of `joinJump`: an instance of the premise. -/
theorem letSome_typed : Invariant.CodeTyped (letSome joinJump) := by
  simp [Invariant.CodeTyped, Invariant.LetsHold, Invariant.LetTyped, Invariant.FunLetsHold,
    letSome, joinJump, decJoin]

/-- A constructor `let` of `Option.some` without its argument. -/
def letShort : Code .impure :=
  let value : LetValue .impure := .ctor (CtorInfo.mk ``Option.some 1 1 0 0) #[]
  .let { fvarId := uniqFVarId 2, binderName := `y, type := obj, value } (.return (uniqFVarId 2))

/-- `CodeTyped` fails for a constructor `let` with fewer arguments than fields. -/
theorem letShort_untyped : ¬ Invariant.CodeTyped letShort := by
  simp [Invariant.CodeTyped, Invariant.LetsHold, Invariant.LetTyped, letShort]

end CertiLeanTest.Ownership
