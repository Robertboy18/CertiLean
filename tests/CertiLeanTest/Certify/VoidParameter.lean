/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

/-!
# Tests for declarations with a void parameter

A declaration of `BaseIO` code takes the world token, a parameter of the void type `lcVoid`, which
the emitter leaves out of the parameters of its C function. The callee entry of the module route
binds every parameter in the source frame and only the others in the C function
(`nonvoidEntries`), and the entry checks of certify take the parameters of the C function
(`EndToEnd.Closing.Input.cParameters`). So `nowByte` and `nowSum`, which make no call and read no
world token, are certified, and so are `nowKept` and `nowPair`, which allocates a pair. Their
claims are `EndToEnd.CallRefines`, a run of the C function from the arguments of the parameters that
are not void. These are examples: the entry proof holds for every declaration with any number of
void parameters.

The counted claims (`EndToEnd.EntryCountedRefines` and its module forms) state the run of the C
function from the same arguments, so `nowArray`, on the counted route, is certified too; their
statement from all arguments is the corollary `EntryCountedCallRun.allArguments` (the example
below). So do the claims of the array route (`EndToEnd.ArrayCallRefines` and its module and
counted forms, and at statics `EndToEnd.ArrayGroundCallRefines` and
`EndToEnd.ArrayStaticCallRefines`), so `nowSize`, on the array route, is certified, and so is
`nowPort`, which compares its argument with a closed string, on the array route at its static.
The claims of the modules with checked drops (`EndToEnd.CountedDropsModuleCallRefinesAtPrims`,
`EndToEnd.ContractModuleCallRefinesOn` and the claims at their arguments) also state the run of the
C function from the arguments of the parameters that are not void, so `nowDown`, a self tail loop
over the Nat arithmetic of `lean.h` with drops, is certified with the claim
`EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines`; the example after it shows that its
C function has one parameter per entry of those arguments, so the entry premises of that claim can
be met. One example: the claim has this form for every program.
Certify rejects a declaration with a void parameter in S (`voidParameterCheck`) only on a claim
that relates the argument values of the C function to the arguments of all of the parameters,
which holds of every C function at a void parameter, since the C function does not take one.

`nowCall` calls `nowKept` and passes it the world token, an erased argument, which the emitter
leaves out of the C call. Its module has the members `nowCall` and `nowKept`, and the body validator
takes the call of a member at its void parameters in the body of another member
(`BodyModule.checkMemberCall`, `BodyReadyWith.ordinaryMemberCall`): the C function of the
callee runs from the arguments at the parameters that are not void, and the calls of the members
refine from those arguments (`EntriesCallee.ofReady`). So `nowCall` is certified. This is one
example: the check and its proof hold for every such call of every module.

`nowCount` calls itself, not in tail position, and passes the world token. The line route takes a
self call whose arguments are variables or erased values at parameters of the erased or the void
type (`Closing.selfCallsCheck`), so `nowCount` passes S (selection). The member call of the body
validator needs a caller other than the callee (`BodyModule.checkMemberCall`), but the counted
route has the self call. So `nowCount` is certified, with the claim
`EndToEnd.HeaderRouteModuleCallRefines`.

`nowSome` reads the tag of its argument. Without the world token the shape checker takes this body and gives the claims
`refines_any_memory`, `typed` and `refines_tag`. They relate the arguments of the C function to those of all parameters.
So certify doesn't state them for `nowSome` (`CountedRoute.addAnyMemory`), and it states them for `keptSome`, the same
body without the token.
-/

namespace CertiLean.Tactic.VoidParameterTests

set_option compiler.postponeCompile false in
/-- A byte in `BaseIO`. -/
def nowByte (x : UInt8) : BaseIO UInt8 := pure x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowByte

set_option compiler.postponeCompile false in
/-- A sum of two bytes in `BaseIO`. -/
def nowSum (x y : UInt8) : BaseIO UInt8 := pure (x + y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowSum

set_option compiler.postponeCompile false in
/-- A byte in `BaseIO`, never inlined into its callers. -/
@[noinline] def nowKept (x : UInt8) : BaseIO UInt8 := pure x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowKept

set_option compiler.postponeCompile false in
/-- One more than the byte of `nowKept`, in `BaseIO`. -/
def nowCall (x : UInt8) : BaseIO UInt8 := do
  let y ← nowKept x
  pure (y + 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowCall

set_option compiler.postponeCompile false in
/-- The byte, or one more by a call of itself that is not a tail call, in `BaseIO`. -/
partial def nowCount (more : Bool) (x : UInt8) : BaseIO UInt8 := do
  match more with
  | false => pure x
  | true =>
    let y ← nowCount false x
    pure (y + 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowCount

set_option compiler.postponeCompile false in
/-- A pair of the byte in `BaseIO`, a constructor object. -/
def nowPair (x : UInt8) : BaseIO (UInt8 × UInt8) := pure (x, x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowPair

set_option compiler.postponeCompile false in
/-- The array argument in `BaseIO`, an object that the body returns. -/
def nowArray (a : Array UInt8) : BaseIO (Array UInt8) := pure a

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowArray
#assert_axioms nowArray.certified.refines nowArray.certified.total

open CertiLean.EndToEnd CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
  CertiLean.CompCert.V318.Concrete.Runtime Lean.Compiler.LCNF in
/-- The counted claim of `nowArray` from all of its arguments (its statement before the counted
claims took the arguments of the parameters that are not void), for every C function with as many
parameters as the parameters of the declaration that are not void. -/
example (filtered :
      (nowArray.certified.declaration.params.toList.filter fun parameter =>
          !parameter.type.isVoid).length = nowArray.certified.function.parameters.length)
    {arguments state entryState result bodyState}
    (typed : ParametersTyped nowArray.certified.declaration.params.toList arguments)
    (bound :
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls [nowArray.certified.declaration])).withApplyClosure
              Source.Model.prims.applyClosure))
          nowArray.certified.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState)
    (execution :
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls [nowArray.certified.declaration])).withApplyClosure
              Source.Model.prims.applyClosure))
          .empty entryState nowArray.certified.code (.returned result bodyState)) :
    EntryCountedCallRun nowArray.certified.program (dispatcher nowArray.certified.program)
      dispatcherIds nowArray.certified.function
      (GeneratedValueType · nowArray.certified.declaration.type) 0 arguments state
      (Source.Model.leave state bodyState) result :=
  (nowArray.certified.refines arguments state entryState result bodyState typed bound
    execution).allArguments (bindParams_length_eq_of_some bound) filtered

set_option compiler.postponeCompile false in
/-- The size of the array argument in `BaseIO`. -/
def nowSize (a : Array UInt8) : BaseIO Nat := pure a.size

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowSize

set_option compiler.postponeCompile false in
/-- The port of a scheme in `BaseIO`: `String.decEq` of the argument and a closed string, a simple
ground declaration. -/
def nowPort (s : String) : BaseIO Nat := pure (if s == "http" then 80 else 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowPort

-- The claim of `nowPort`: the array route at its static, at every source value of it.
example := (nowPort.certified.refines : ∀ value,
  CertiLean.EndToEnd.ArrayStaticCallRefines nowPort.certified.program
    nowPort.certified.input.directContext ⟨nowPort.certified.statics, value⟩ nowPort.certified.function
    _ _)

set_option compiler.postponeCompile false in
/-- `acc` plus `n` in `BaseIO`, by a self call in tail position on `n - 1` and `acc + 1`. -/
def nowDown (n acc : Nat) : BaseIO Nat :=
  match n with
  | 0 => pure acc
  | k + 1 => nowDown k (acc + 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowDown

example := (nowDown.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines _ _ _ _ _)

-- The declaration of `nowDown` has three parameters, the last one void, and its C function two:
-- one per entry of three arguments at the parameters that are not void (`nonvoidEntries` keeps
-- entries by the parameters alone, so any three entries show it).
example :
    nowDown.certified.declaration.params.size = 3 ∧
      (CertiLean.CompCert.V318.Concrete.Runtime.nonvoidEntries
        nowDown.certified.declaration.params.toList [0, 1, 2]).length =
          nowDown.certified.function.parameters.length ∧
      nowDown.certified.function.parameters.length = 2 := by
  decide

set_option compiler.postponeCompile false in
/-- Whether there is a value, in `BaseIO`. The body reads the tag of its argument. -/
def nowSome (x : Option Nat) : BaseIO Bool := pure x.isSome

set_option compiler.postponeCompile false in
/-- The body of `nowSome` without the world token. -/
def keptSome (x : Option Nat) : Bool := x.isSome

open CertiLean.Tactic.Certify in
run_elab do
  for (f, shaped) in [(``nowSome, false), (``keptSome, true)] do
    let action : DecisionM Certified := do
      certifyRecorded f (← prepareDeclaration f).2.1 (← constructorCounts f) (← optionParameter f)
        (retry := CertiLeanCertify.retryConditional f)
    collectDropped
    let .ok _ ← action.run | throwError "rejected {f}"
    -- Only the world-token case must reject the shaped claim before the counted
    -- proof checks the actual C parameters. Any other dropped step is a failure.
    let dropped := (← takeDropped).filter fun item => (f ++ `certified).isPrefixOf item.1
    if shaped then
      unless dropped.isEmpty do throwError "unexpected rejections for {f}: {dropped}"
    else
      let #[(step, why)] := dropped | throwError "expected one shaped rejection for {f}: {dropped}"
      let expected := s!"S (selection): voidParameter: {f} has a void parameter, and the claim \
        CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines of the shaped route "
      unless step == f ++ `certified.«routes before the last passes» && why.startsWith expected do
        throwError "{step}: {why}"
    let env ← Lean.getEnv
    let added := [`refines_any_memory, `typed, `refines_selected, `refines_tag].filter fun suffix =>
      env.contains (f ++ `certified ++ suffix)
    unless added.isEmpty == !shaped do throwError "{f} has {added}"

end CertiLean.Tactic.VoidParameterTests
