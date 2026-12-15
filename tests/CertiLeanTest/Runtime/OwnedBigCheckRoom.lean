/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# The owned-big check with a room for increments, on one body

`checkOwnedBigIncOn` on the impure body of a copy of `Substring.Raw.Internal.isEmptyImpl`, which
reads two fields of its owned parameter, increments each, releases the parameter, subtracts the
fields with `Nat.sub` and compares the difference with zero by `Nat.decEq`. The contract test
takes the calls of `Nat.sub` and `Nat.decEq`, the run test takes `return` alone, field
projections are on and the local bound to `Nat.sub` is the one big number. The check takes the
body with a room of 2 or 3 for increments and not with a room of 0 or 1, nor with no field
projections or no big numbers.

Scope: one body and stand-in contract and run tests. The soundness of the check,
`checkOwnedBigIncOn_sound_within`, covers every program.
-/

namespace CertiLeanTest.OwnedBigCheckRoom

/-- A copy of `Substring.Raw.Internal.isEmptyImpl` (exported, so its parameter is owned). -/
@[export certilean_test_owned_big_room_is_empty]
def isEmptyImpl (ss : Substring.Raw) : Bool := Substring.Raw.isEmpty ss

open Lean Elab Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd CertiLean.Tactic.Certify CertiLean.CompCert.V318.Concrete.Runtime

/-- The locals bound to a call of `Nat.sub` along the straight-line part of a body. -/
def subtractions : Code .impure → List FVarId
  | .let declaration next =>
      (match declaration.value with
        | .fap name .. => if name == ``Nat.sub then [declaration.fvarId] else []
        | _ => []) ++ subtractions next
  | .inc _ _ _ _ next _ => subtractions next
  | .dec _ _ _ _ _ next _ => subtractions next
  | _ => []

/-- The answers of `checkOwnedBigIncOn` on the body of the copy at rooms 0 to 3, with no field
projections at room 2 and with no big numbers at room 2. -/
def roomsText : TermElabM Unit := do
  match ← recordOf (← getMainModule) #[``isEmptyImpl] with
  | .error message => logInfo m!"no recording: {message}"
  | .ok recording =>
    let some context := (match recording.resolved with
        | .ok resolved => some (resolved.context recording.runtime)
        | .error _ => none) | logInfo m!"no resolution"
    match evaluate Config.lp64 recording with
    | .error _ => logInfo m!"no evaluation"
    | .ok evaluated =>
      for definition in evaluated.definitions do
        match definition.declaration.value with
        | .code code =>
          let owned := (definition.declaration.params.toList.filter (!·.borrow)).map (·.fvarId)
          let contract : LetDecl .impure → Code .impure → Bool := fun declaration _ =>
            match declaration.value with
            | .fap name .. => name == ``Nat.sub || name == ``Nat.decEq
            | _ => false
          let run : Nat → List FVarId → List FVarId → Code .impure → Bool := fun _ _ _ code =>
            match code with
            | .return _ => true
            | _ => false
          let check (projects : Bool) (bigs : List FVarId) (spare : Nat) :=
            checkOwnedBigIncOn context contract (fun _ _ => false) false projects run bigs spare
              100 owned [] code
          let bigs := subtractions code
          logInfo m!"rooms 0 {check true bigs 0} 1 {check true bigs 1} 2 {check true bigs 2} \
            3 {check true bigs 3}, no projections {check false bigs 2}, \
            no big numbers {check true [] 2}"
        | _ => logInfo m!"no code"

/-- info: rooms 0 false 1 false 2 true 3 true, no projections false, no big numbers false -/
#guard_msgs in
#eval roomsText

end CertiLeanTest.OwnedBigCheckRoom
