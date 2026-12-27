/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.LeafCheck
public import CertiLean.Simulation.Concrete.Heap.OwnedFlow

/-!
# The check of the owned locals along the code

* `OwnedFlow.mono`: an `OwnedFlow` stays one at every larger headroom, for every code.
* `ownedFlowCheck signature fuel owned code`: the least headroom of an `OwnedFlow` of `code` on the
  owned locals `owned` that the check builds node by node, or `none`. It takes the `return` of an
  owned local, `unreach`, nonpersistent `inc x n` (`n` more owned copies of `x`, `n` more headroom),
  the nonpersistent `dec x 1 c false none` of an owned local (one copy removed by `consumeOwned`),
  the persistent `inc` and `dec`, a read `let` (`ReadLet`) whose local no owned local names, a call
  `let` on locals that are all owned, of a callee that `signature` gives (the copies at the owned
  positions removed by `consumeOwned`, the result owned, the cost added), a constructor `let` with a
  runtime field on locals (their copies removed, the result owned), `sset` and `uset`, and a `cases`
  whose alternatives all pass on the same owned locals (the largest of their headrooms). The locals
  are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`).
* `ownedFlowCheck_sound`: every result of the check is an `OwnedFlow` at that headroom, for every
  signature, fuel, list of owned locals and code; `OwnedFlow.Holds.of_check` gives `Holds` at a
  state with the covered fact and room for that headroom.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- `ReadLet` is decidable, by cases on the let value. -/
instance : DecidablePred ReadLet := fun value => by
  cases value <;> dsimp only [ReadLet] <;> infer_instance

/-- An `OwnedFlow` at a headroom is one at every larger headroom: the headroom bounds the
increments and call costs along each path. For every signature, owned locals and code. -/
theorem OwnedFlow.mono {signature : Name → Option (List Bool × Nat)} :
    ∀ {headroom : Nat} {owned : List FVarId} {code : Code .impure},
      OwnedFlow signature headroom owned code →
        ∀ {larger : Nat}, headroom ≤ larger → OwnedFlow signature larger owned code := by
  intro headroom owned code flow
  induction flow with
  | «return» fvarId owned_mem => intro _ _; exact .return fvarId owned_mem
  | unreach type => intro _ _; exact .unreach type
  | inc _ continued =>
      intro larger le
      rw [← Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) le)]
      exact .inc (continued (Nat.le_sub_of_add_le le))
  | dec reorder _ continued => intro _ le; exact .dec reorder (continued le)
  | persistentInc _ continued => intro _ le; exact .persistentInc (continued le)
  | persistentDec _ continued => intro _ le; exact .persistentDec (continued le)
  | read reads fresh _ continued => intro _ le; exact .read reads fresh (continued le)
  | call value_eq arguments_eq signature_eq consumed_eq ownedIds reorder fresh _ continued =>
      intro larger le
      rw [← Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) le)]
      exact .call value_eq arguments_eq signature_eq consumed_eq ownedIds reorder fresh
        (continued (Nat.le_sub_of_add_le le))
  | cases _ continued =>
      intro _ le
      exact .cases fun alternative member => continued alternative member le
  | sset _ continued => intro _ le; exact .sset (continued le)
  | uset _ continued => intro _ le; exact .uset (continued le)
  | ctor value_eq arguments_eq reference reorder fresh _ continued =>
      intro _ le
      exact .ctor value_eq arguments_eq reference reorder fresh (continued le)

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `ownedFlowCheck signature fuel owned code`: the headroom of an `OwnedFlow` of `code` on the
owned locals `owned`, within `fuel` nested nodes, or `none` (see the module docstring for the
nodes it takes). -/
def ownedFlowCheck (signature : Name → Option (List Bool × Nat)) :
    Nat → List FVarId → Code .impure → Option Nat
  | 0, _, _ => none
  | _ + 1, owned, .return fvarId => if owned.elem fvarId then some 0 else none
  | _ + 1, _, .unreach _ => some 0
  | fuel + 1, owned, .inc objectId count _ persistent next =>
      if persistent then ownedFlowCheck signature fuel owned next
      else
        (ownedFlowCheck signature fuel (List.replicate count objectId ++ owned) next).map
          (· + count)
  | fuel + 1, owned, .dec objectId count _ persistent objects next =>
      if persistent then ownedFlowCheck signature fuel owned next
      else if count = 1 ∧ objects = none then
        (CertiLean.Runtime.consumeOwned [objectId] owned).bind fun kept =>
          ownedFlowCheck signature fuel kept next
      else none
  | fuel + 1, owned, .let declaration next =>
      match declaration.value with
      | .fap callee arguments =>
          match argumentLocals arguments.toList, signature callee with
          | some ids, some (flags, cost) =>
              if ids.all fun id => owned.elem id then
                match CertiLean.Runtime.consumeOwned
                    (CertiLean.Runtime.ownedArguments flags ids) owned with
                | some kept =>
                    if kept.all fun other => decide (other.name ≠ declaration.fvarId.name) then
                      (ownedFlowCheck signature fuel (declaration.fvarId :: kept) next).map
                        (· + cost)
                    else none
                | none => none
              else none
          | _, _ => none
      | .ctor info arguments =>
          if info.size = 0 && info.usize = 0 && info.ssize = 0 then none
          else
            match argumentLocals arguments.toList with
            | some ids =>
                match CertiLean.Runtime.consumeOwned ids owned with
                | some kept =>
                    if kept.all fun other => decide (other.name ≠ declaration.fvarId.name) then
                      ownedFlowCheck signature fuel (declaration.fvarId :: kept) next
                    else none
                | none => none
            | none => none
      | value =>
          if ReadLet value ∧
              (owned.all fun other => decide (other.name ≠ declaration.fvarId.name)) = true then
            ownedFlowCheck signature fuel owned next
          else none
  | fuel + 1, owned, .cases switch =>
      let arms := switch.alts.toList.map fun alternative =>
        ownedFlowCheck signature fuel owned alternative.getCode
      if arms.all Option.isSome then some ((arms.map (·.getD 0)).foldl max 0) else none
  | fuel + 1, owned, .sset _ _ _ _ _ next => ownedFlowCheck signature fuel owned next
  | fuel + 1, owned, .uset _ _ _ next => ownedFlowCheck signature fuel owned next
  | _ + 1, _, _ => none

/-- **`ownedFlowCheck` is sound**: every headroom it returns has an `OwnedFlow` of the code on the
owned locals. By induction over the fuel; for every signature, fuel, owned locals and code. -/
theorem ownedFlowCheck_sound {signature : Name → Option (List Bool × Nat)} :
    ∀ {fuel : Nat} {owned : List FVarId} {code : Code .impure} {headroom : Nat},
      ownedFlowCheck signature fuel owned code = some headroom →
        OwnedFlow signature headroom owned code := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ checked; simp [ownedFlowCheck] at checked
  | succ fuel continued =>
    intro owned code headroom checked
    cases code with
    | «return» fvarId =>
        simp only [ownedFlowCheck] at checked
        split at checked
        · rename_i owns
          exact .return fvarId (by simpa using owns)
        · cases checked
    | unreach type => exact .unreach type
    | inc objectId count check persistent next =>
        cases persistent
        · simp only [ownedFlowCheck, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
            at checked
          obtain ⟨rest, found, rfl⟩ := checked
          exact .inc (continued found)
        · simp only [ownedFlowCheck, ↓reduceIte] at checked
          exact .persistentInc (continued checked)
    | dec objectId count check persistent objects next =>
        cases persistent
        · simp only [ownedFlowCheck, Bool.false_eq_true, ↓reduceIte] at checked
          split at checked
          · rename_i shape
            obtain ⟨rfl, rfl⟩ := shape
            simp only [Option.bind_eq_some_iff] at checked
            obtain ⟨kept, found, rest⟩ := checked
            exact .dec (CertiLean.Runtime.consumeOwned_perm found) (continued rest)
          · cases checked
        · simp only [ownedFlowCheck, ↓reduceIte] at checked
          exact .persistentDec (continued checked)
    | «let» declaration next =>
        simp only [ownedFlowCheck] at checked
        split at checked
        · rename_i callee arguments value_eq
          split at checked
          · rename_i ids flags cost found signature_eq
            split at checked
            · rename_i owns
              split at checked
              · rename_i kept consumed
                split at checked
                · rename_i fresh
                  simp only [Option.map_eq_some_iff] at checked
                  obtain ⟨rest, flow, rfl⟩ := checked
                  rw [List.all_eq_true] at owns fresh
                  exact .call value_eq (argumentLocals_eq found) signature_eq rfl
                    (fun id member => by simpa using owns id member)
                    (CertiLean.Runtime.consumeOwned_perm consumed)
                    (fun other member => by simpa using fresh other member) (continued flow)
                · cases checked
              · cases checked
            · cases checked
          · cases checked
        · rename_i info arguments value_eq
          split at checked
          · cases checked
          · rename_i reference
            split at checked
            · rename_i ids found
              split at checked
              · rename_i kept consumed
                split at checked
                · rename_i fresh
                  rw [List.all_eq_true] at fresh
                  exact .ctor value_eq (argumentLocals_eq found) reference
                    (CertiLean.Runtime.consumeOwned_perm consumed)
                    (fun other member => by simpa using fresh other member) (continued checked)
                · cases checked
              · cases checked
            · cases checked
        · split at checked
          · rename_i shape
            obtain ⟨reads, fresh⟩ := shape
            rw [List.all_eq_true] at fresh
            exact .read reads (fun other member => by simpa using fresh other member)
              (continued checked)
          · cases checked
    | cases switch =>
        simp only [ownedFlowCheck] at checked
        split at checked
        · rename_i all
          cases checked
          refine .cases fun alternative member => ?_
          rw [List.all_eq_true] at all
          obtain ⟨armHeadroom, found⟩ :=
            Option.isSome_iff_exists.mp (all _ (List.mem_map_of_mem member))
          have inArms : armHeadroom ∈ (switch.alts.toList.map fun alternative =>
              ownedFlowCheck signature fuel owned alternative.getCode).map (·.getD 0) :=
            List.mem_map.mpr ⟨_, List.mem_map_of_mem member, by rw [found]; rfl⟩
          refine (continued found).mono ?_
          rw [List.foldl_max_eq_max (List.ne_nil_of_mem inArms)]
          exact Nat.le_trans (List.le_max_of_mem inArms) (Nat.le_max_right _ _)
        · cases checked
    | sset objectId index offset valueId type next =>
        simp only [ownedFlowCheck] at checked
        exact .sset (continued checked)
    | uset objectId index valueId next =>
        simp only [ownedFlowCheck] at checked
        exact .uset (continued checked)
    | «fun» _ _ purity => cases purity
    | _ => simp [ownedFlowCheck] at checked

end ByteComparisons

/-- **`Holds` from the check**: a code that `ownedFlowCheck` accepts on `owned` at `headroom`
holds at every state with the covered fact of `owned`, no unboxed scalar at an owned local of
object type in `context`, and room for `headroom` below the largest count. For every signature,
context, frame, fuel, code and state. -/
theorem OwnedFlow.Holds.of_check {signature : Name → Option (List Bool × Nat)}
    {context : CertiLean.EmitC.Direct.Context} {frame : List CertiLean.Runtime.Value}
    {fuel headroom : Nat} {owned : List FVarId} {code : Code .impure}
    {state : CertiLean.Runtime.State}
    (checked : ownedFlowCheck signature fuel owned code = some headroom)
    (fact : CoveredFact frame owned state) (boxed : ObjectLocalsBoxed context owned state)
    (fits : CountsFit headroom state) (bounded : 1 + headroom < 2 ^ 31) :
    OwnedFlow.Holds signature context frame code state :=
  ⟨headroom, owned, ownedFlowCheck_sound checked, fact, boxed, fits, bounded⟩

end CertiLean.CompCert.V318.Concrete.Runtime
