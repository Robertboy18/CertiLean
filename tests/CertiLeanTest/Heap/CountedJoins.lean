/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.Tactic.Quote.LCNF

/-!
# The counted route with join points, and a run through its claim

Lean 4.35 compiles `addPick` to a body that declares one join point `_jp.5 _y.6`, whose body
compares `_y.6` with `0` by a call of `UInt8.decEq` and returns `b` or `a` after an increment;
the `cases` on `c` that follows jumps to it with `x`, or with the result of a call of `UInt8.add`
on `x` and `1`. `joinInc` declares one join point and returns one of its borrowed arrays after an
increment, with no call. No route before the counted route with join points takes either body.

certify takes both by the counted route with join points (`Tactic.Certify.CountedJoins`):
`f.certified.refines` is `EntryCountedRefines` at headroom 0, from
`Closing.Input.CalleeEntryReady.joinsCountedRefines_profile`, whose premises certify discharges
at the generated input: the entry facts `f.certified.ready` (one kernel evaluation of
`Closing.Input.joinCallsEntryCheck`), the links `f.certified.links` of the functions of `lean.h`
that the body calls (`UInt8.add` and `UInt8.decEq` for `addPick`), and the body check at the
dispatcher profile.

`addPick_sourceRun` is a run of the recorded body of `addPick` at the model of the claim, on the
tagged `5` and `7`, `true` and `3`: it takes the `true` arm of the `cases` on `c`, calls
`UInt8.add`, jumps to the join point with `4`, calls `UInt8.decEq`, increments `b` and returns the
tagged `7`. `addPick_clightRun` is the Clight run that `addPick.certified.refines` gives from it,
from every caller state. The run is one example; `addPick.certified.refines` holds for every
argument list and every caller state, and `joinsCountedRefines_profile` for every input that
passes its checks.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.CountedJoins

/-- `x` or `y` by `a`, then that value or `y` by `c` when `b`, and `x` or that value by `c`
otherwise. -/
def joinInc (x y : @& Array Nat) (a b c : Bool) : Array Nat :=
  let z := if a then x else y
  if b then (if c then z else y) else (if c then x else z)

/-- `x + 1` or `x` by `c`, then `a` when that value is `0` and `b` otherwise. -/
def addPick (a b : @& Nat) (c : Bool) (x : UInt8) : Nat :=
  let y := if c then x + 1 else x
  if y == 0 then a else b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean joinInc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addPick

open Lean Elab Command in
/-- Whether the docstring of the claim `name` names the closing theorem of the route. -/
def fromJoinsProfile (name : Name) : CommandElabM Bool := do
  let some doc ← findDocString? (← getEnv) name | return false
  return (doc.splitOn "CalleeEntryReady.joinsCountedRefines_profile").length > 1

/-- info: (true, true) -/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM (Bool × Bool) from do
  return (← fromJoinsProfile ``joinInc.certified.refines, ← fromJoinsProfile ``addPick.certified.refines)

open Lean Elab Term in
/-- The impure declaration of `f` that `certilean_record f` records, after internalization. -/
def recordedDeclaration (f : Ident) : TermElabM (Decl .impure) := do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let recording ← liftM (m := CoreM) (Tactic.Certify.recordingFor #[name])
  let some declaration := recording.internalized.declarations.find? (·.name == name)
    | throwError "{name} has no recorded declaration"
  return declaration

open Lean Elab Term in
/-- `body_of% f`: the recorded impure body of `f`, quoted. -/
elab "body_of% " f:ident : term => do
  let .code code := (← recordedDeclaration f).value | throwError "the declaration is extern"
  match Tactic.Quote.quoteCode code with
  | .ok value => pure value
  | .error message => throwError "cannot quote {message}"

open Lean Elab Term in
/-- `params_of% f`: the parameters of the recorded impure declaration of `f`, quoted. -/
elab "params_of% " f:ident : term => do
  match Tactic.Quote.quoteParams (← recordedDeclaration f).params with
  | .ok value => pure value
  | .error message => throwError "cannot quote {message}"

/-- The recorded impure body of `addPick`. -/
abbrev addPickCode : Code .impure := body_of% addPick

/-- The parameters of the recorded impure declaration of `addPick`. -/
abbrev addPickParams : Array (Param .impure) := params_of% addPick

/-- The body of the claim is the recorded body, by one kernel evaluation. -/
theorem addPick_code : addPick.certified.code = addPickCode := by kernel_rfl

/-- The parameters of the claim are the recorded parameters, by one kernel evaluation. -/
theorem addPick_params : addPick.certified.declaration.params = addPickParams := by kernel_rfl

/-- The model of the claim: the top-half primitives with the partial applications of the
globals of `addPick`. -/
noncomputable abbrev addPickModel : RuntimeModel :=
  CertiLean.Runtime.model
    ((Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls [addPick.certified.input.declaration])).withApplyClosure
      Source.Model.prims.applyClosure)

/-- The arguments: the tagged `5` and `7`, `true` and `3`. -/
abbrev addPickArguments : List CertiLean.Runtime.Value :=
  [.tagged 5, .tagged 7, .scalar (.uint8 1), .scalar (.uint8 3)]

/-- The arguments have the generated types of the parameters. -/
theorem addPick_typed :
    ParametersTyped addPick.certified.declaration.params.toList addPickArguments := by
  rw [addPick_params]
  exact .cons (.tagged 5 _ (by kernel_rfl)) (.cons (.tagged 7 _ (by kernel_rfl))
    (.cons (.scalar _) (.cons (.scalar _) .nil)))

/-- **A source run of the body of `addPick` through two calls and a jump.** Entered with the
tagged `5` and `7`, `true` and `3`, from every state, the body takes the `true` arm of the `cases`
on `c`, calls `UInt8.add` on `3` and `1`, jumps to the join point with `4`, calls `UInt8.decEq`
on `4` and `0`, takes the `false` arm, increments `b` and returns the tagged `7`. -/
theorem addPick_sourceRun (state : CertiLean.Runtime.State) :
    ∃ entryState bodyState,
      bindParams addPickModel addPick.certified.declaration.params.toList addPickArguments
          (Source.Model.enter state) = some entryState ∧
        Exec addPickModel .empty entryState addPick.certified.code
          (.returned (.tagged 7) bodyState) := by
  rw [addPick_params, addPick_code]
  exact ⟨_, _, rfl,
    .joinPoint
      (.cases rfl rfl rfl
        (.letStep (.literal CertiLean.Runtime.LiteralEvaluation.uint8)
          (.letStep
            (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
              (Source.Model.Prim.row rfl))
            (.jump rfl (.cons (.fvar rfl) .nil) rfl
              (.letStep (.literal CertiLean.Runtime.LiteralEvaluation.uint8)
                (.letStep
                  (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
                    (Source.Model.Prim.row rfl))
                  (.cases rfl rfl rfl
                    (.increment rfl (.taggedChecked _ _ _) (.return rfl)))))))))⟩

/-- **The Clight function of `addPick` runs on the tagged `5` and `7`, `true` and `3`**, from
every caller state: `addPick.certified.refines` on the source run `addPick_sourceRun`, a counted
run of `addPick.certified.function` in the generated program that returns the tagged `7`. -/
theorem addPick_clightRun (state : CertiLean.Runtime.State) :
    ∃ bodyState,
      EntryCountedCallRun addPick.certified.program (dispatcher addPick.certified.program)
        dispatcherIds addPick.certified.function
        (GeneratedValueType · addPick.certified.declaration.type) 0
        (nonvoidEntries addPick.certified.declaration.params.toList addPickArguments) state
        (Source.Model.leave state bodyState) (.tagged 7) := by
  obtain ⟨entryState, bodyState, bound, run⟩ := addPick_sourceRun state
  exact ⟨bodyState,
    addPick.certified.refines _ state entryState _ bodyState addPick_typed bound run⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms addPick_clightRun

end CertiLeanTest.Heap.CountedJoins
