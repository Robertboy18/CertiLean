/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for a self call on the module route of `certilean`

`wind` calls itself outside tail position, so its C function calls itself. The module route
certifies it with the module of its definition alone (`Tactic.Certify.Module.callsItself`), whose
call table has a target for its own declaration, and states `refines` as `ModuleCallRefines`
over its declaration, from `Closing.moduleCallRefines`: the calls of the module are closed
(`Runtime.Primitives.closeCalls`), and a closed call runs its body by induction on the closed
calls (`Source.closedCall_induction`).

`drain` calls itself in tail position, which the emitter writes as an assignment of the parameter
and a jump to the start of the function. The self tail module route (`Tactic.Certify.SelfTail`)
certifies its body at `tails = true` with a `hole` at the call (`BodyProfile.checkSelfTails`) and
states `refines` as `ModuleCallRefines` over its declaration, from
`Closing.selfTailsModuleCallRefines_at` with one member. `swapDown` calls itself in tail position with its first two
parameters swapped, which the emitter assigns through temporaries in a block
(`Direct.overwritesLaterParameter`): the route certifies its body with the hole at the call
checked by `selfTailBufferedCheck` (`BodyReadyWith.selfTailBuffered`). `swapDown` is one
example; the proof of the buffered call (`JoinedCallee.selfTailBufferedFramed`) holds for every
program.

`bumpUp` calls itself in tail position and calls `bump`, so its module has two members. The route
certifies `bump` as the module route does and states `refines` as `ModuleCallRefines` over the
declarations of both, from `Closing.selfTailsModuleCallRefines_at` at the one self tail callee
`bumpUp`. `countTwice` calls itself in tail position and calls `countUp`, which calls itself in
tail position too: the route certifies both bodies at `tails = true` and states `refines` from
that theorem at the two self tail callees. `countTwo` calls `countUp` and not itself: the route
takes its module too, with `countTwo` a ready callee. These are examples; the theorem holds for
every module with any number of self tail recursive members whose other members are ready
callees.

`nowLoop` calls itself in tail position in `BaseIO`, whose world token is a void parameter of the
compiled declaration that its C function does not have. The self tail call passes the erased value
at the void parameter (`SelfTailVoidErased`, part of `selfTailArgumentsCheck`), so the restart
binds the void parameter of the source frame to the erased value and every other parameter to its
C parameter, and the route certifies `nowLoop`. `nowLoop` is one example; the restart
(`SelfTailCallee.restart`) holds for every self tail callee, with or without void parameters.

`keepB` calls itself in tail position and returns its borrowed list parameter, which needs a
nonpersistent increment, so the self tail module route (at `counted = false`) does not take it,
and its body starts with a `cases` on a byte, not on an object. The shaped route with self tail
calls takes it with no shape (`Tactic.Certify.Shaped.bodyTailCandidate?`): the witness of its
whole body is `body` with a `hole` at the self call, which the counted validator certifies at
`tails = true`, and `refines` comes from
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails`. `keepB` is one example;
that theorem holds for every declaration and witness that the validator accepts. `keepN` counts in
`Nat`: its body calls `Nat.decEq` and `Nat.sub` and decrements the count, and the contract module
route takes the definition alone (`Tactic.Certify.ContractModule.tailAlone`).

`nestB` calls itself in tail position and once outside it, and passes that call's result as the list
argument of a call in tail position, so the compiler takes the list as owned (which keeps that call
in tail position) and the body has no increment or decrement. The self tail module route certifies
it at `counted = false`: the witness has a `call` node at the self call outside tail position, which
the closed calls of the module refine (`SelfTailCallee.moduleCallRun_of_closedCall`), and a `hole`
at each self call in tail position.
`args` walks a tree of three constructors (`Spine`): it calls itself outside tail position under
`arg` and in tail position under `except`. Its body starts with a `cases` on its object parameter,
which the self tail module route does not take (`BodyModule.checkAt` takes a byte discriminant).
The shaped route takes the module of `args` alone, with `args` its one member, shaped by the tree
of `Spine` (`Tactic.Certify.Shaped.selfCandidate?`): the witness has a `call` node at the self
call outside tail position and a `hole` at the one in tail position, which the shaped validator
certifies at `tails = true`, and `refines` comes from
`Closing.Input.shapedModuleCallRefines_of_tail_linked`, as `ShapedModuleCallRefines` over the
declaration of `args`. `argsOnly` calls itself outside tail position only, and the route takes it
the same way. `argCount` adds `1` to the result of its self call by `UInt32.add`, a function of
`lean.h` with a header row: the call table of the module of `argCount` alone has the header targets
of the C file after `argCount`, and the route takes it the same way. `Bin.size64` adds the results
of two self calls in one arm by `UInt64.add`, and the route takes it the same way. `argsWith` calls
itself outside tail position and another definition, `argsTail`, in tail position: the module of
`argsWith` has `argsWith` first and then `argsTail`, a shaped member, and the route takes it the
same way, as `ShapedModuleCallRefines` over the declarations of both. `units` walks a
list and reuses its cells (a join point after a `reset`), which no route takes. These are examples;
that theorem holds for every input that is a self recursive member of its module whose body the
shaped validator accepts.
-/

namespace CertiLean.Tactic.SelfCallTests

/-- The argument when the C code ends: one more than the result of its self call on `x - 1` at a
nonzero `x` (a `partial def`, an opaque constant). -/
@[noinline]
partial def wind (x : UInt32) : UInt32 := if x == 0 then 0 else wind (x - 1) + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wind

/-- The module route states `ModuleCallRefines` over the declaration of `wind` alone, from its
ready callee (`Closing.moduleCallRefines`). -/
example :
    CertiLean.EndToEnd.ModuleCallRefines wind.certified.program
      ([wind.certified.input].map CertiLean.EndToEnd.Closing.Input.declaration)
      wind.certified.function wind.certified.declaration wind.certified.code :=
  wind.certified.refines

/-- `0` when the C code ends: a self call in tail position on `x - 1` at a nonzero `x` (a
`partial def`, an opaque constant), which the emitter writes as an assignment of the parameter and
a jump to the start of the function. -/
@[noinline]
partial def drain (x : UInt32) : UInt32 := if x == 0 then 0 else drain (x - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean drain

/-- The self tail module route certifies the body of `drain` at `tails = true`
(`BodyModule.checkAt_sound_selfTails`). -/
example :=
  (drain.certified.body_ready :
    CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith
      drain.certified.input.programCertificate _ _ _ _ _ _ _ false [] [] true false
      drain.certified.input.code)

example :
    CertiLean.EndToEnd.ModuleCallRefines drain.certified.program
      ([drain.certified.input].map CertiLean.EndToEnd.Closing.Input.declaration)
      drain.certified.function drain.certified.declaration drain.certified.code :=
  drain.certified.refines

/-- `x` when `n` is even and `y` when it is odd: a self call in tail position that swaps its first
two parameters (a `partial def`, an opaque constant). -/
@[noinline]
partial def swapDown (x y n : UInt8) : UInt8 := if n == 0 then x else swapDown y x (n - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean swapDown

/-- The self tail module route certifies the body of `swapDown` at `tails = true`, its self call
through temporaries included (`BodyModule.checkAt_sound_selfTails`). -/
example :=
  (swapDown.certified.body_ready :
    CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith
      swapDown.certified.input.programCertificate _ _ _ _ _ _ _ false [] [] true false
      swapDown.certified.input.code)

/-- The module route states `ModuleCallRefines` over the declaration of `swapDown` alone
(`Closing.selfTailsModuleCallRefines_at`). -/
example :
    CertiLean.EndToEnd.ModuleCallRefines swapDown.certified.program
      ([swapDown.certified.input].map CertiLean.EndToEnd.Closing.Input.declaration)
      swapDown.certified.function swapDown.certified.declaration swapDown.certified.code :=
  swapDown.certified.refines

/-- `x`, `y` or `z` by `n` modulo 3: a self call in tail position that rotates its first three
parameters, which the emitter assigns through three temporaries (a `partial def`, an opaque
constant). -/
@[noinline]
partial def rotate (x y z n : UInt8) : UInt8 := if n == 0 then x else rotate y z x (n - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean rotate

/-- A byte incremented (a `partial def`, an opaque constant). -/
@[noinline]
partial def bump (x : UInt8) : UInt8 := x + 1

/-- A byte incremented `n` times through `bump`: a self call in tail position in a module with
`bump` (a `partial def`, an opaque constant). -/
@[noinline]
partial def bumpUp (x n : UInt8) : UInt8 := if n == 0 then x else bumpUp (bump x) (n - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bumpUp

/-- The route states `ModuleCallRefines` over the declarations of `bumpUp` and `bump`
(`Closing.selfTailsModuleCallRefines_at`). -/
example :
    CertiLean.EndToEnd.ModuleCallRefines bumpUp.certified.program
      ([bumpUp.certified.input,
          bumpUp.certified.callee.CertiLean.Tactic.SelfCallTests.bump.input].map
        CertiLean.EndToEnd.Closing.Input.declaration)
      bumpUp.certified.function bumpUp.certified.declaration bumpUp.certified.code :=
  bumpUp.certified.refines

/-- A byte counted up `n` times (a `partial def`, an opaque constant). -/
@[noinline]
partial def countUp (x n : UInt8) : UInt8 := if n == 0 then x else countUp (x + 1) (n - 1)

/-- A byte counted up through `countUp` `n` times, then three more: a self call in tail position
in a module whose other member `countUp` calls itself in tail position too (a `partial def`, an
opaque constant). -/
@[noinline]
partial def countTwice (x n : UInt8) : UInt8 :=
  if n == 0 then countUp x 3 else countTwice (countUp x 1) (n - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean countTwice

/-- The route states `ModuleCallRefines` over the declarations of `countTwice` and `countUp`, two
self tail callees (`Closing.selfTailsModuleCallRefines_at`). -/
example :
    CertiLean.EndToEnd.ModuleCallRefines countTwice.certified.program
      ([countTwice.certified.input,
          countTwice.certified.callee.CertiLean.Tactic.SelfCallTests.countUp.input].map
        CertiLean.EndToEnd.Closing.Input.declaration)
      countTwice.certified.function countTwice.certified.declaration countTwice.certified.code :=
  countTwice.certified.refines

/-- A byte counted up twice through `countUp`: no self call, in a module whose other member
`countUp` calls itself in tail position (a `partial def`, an opaque constant). -/
@[noinline]
partial def countTwo (x : UInt8) : UInt8 := countUp x 2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean countTwo

set_option compiler.postponeCompile false in
/-- The byte after `n` rounds of a self call in tail position, in `BaseIO`: the world token is a
void parameter of the compiled declaration. -/
partial def nowLoop (n x : UInt8) : BaseIO UInt8 :=
  if n == 0 then pure x else nowLoop (n - 1) x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nowLoop

/-- The route states `ModuleCallRefines` over the declaration of `nowLoop`, a self tail callee
with the void parameter of the world token (`Closing.selfTailsModuleCallRefines_at`). -/
example :
    CertiLean.EndToEnd.ModuleCallRefines nowLoop.certified.program
      ([nowLoop.certified.input].map CertiLean.EndToEnd.Closing.Input.declaration)
      nowLoop.certified.function nowLoop.certified.declaration nowLoop.certified.code :=
  nowLoop.certified.refines

set_option compiler.postponeCompile false in
/-- The borrowed list `x` after `n` rounds of a self call in tail position: the body is a `cases`
on a byte whose arm `x` increments the borrowed `x`. -/
@[noinline] partial def keepB (x : @& List UInt32) (n : UInt32) : List UInt32 :=
  if n == 0 then x else keepB x (n - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepB

/-- The route states `CountedShapedCallRefines` for `keepB`, at the shape context of its
declaration, which claims no shape at any local. -/
example := (keepB.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines _ _ _ _ _ _ _ _)

set_option compiler.postponeCompile false in
/-- `keepB` at a `Nat` count, whose body calls `Nat.decEq` and `Nat.sub` and decrements the count:
the contract module route takes the definition alone. -/
@[noinline] partial def keepN (x : @& List UInt32) (n : Nat) : List UInt32 :=
  if n == 0 then x else keepN x (n - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepN

set_option compiler.postponeCompile false in
/-- The list `x` after self calls in tail position and one outside it, whose result is the list
argument of the outer self call. -/
@[noinline] partial def nestB (x : @& List UInt32) (n : UInt32) : List UInt32 :=
  if n == 0 then x else if n > 9 then nestB (nestB x 9) (n - 1) else nestB x (n - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nestB

/-- A tree with three constructors, two of them with a subtree. -/
inductive Spine where
  | pure
  | arg (s : Spine)
  | except (s : Spine)

set_option compiler.postponeCompile false in
/-- One unit per `arg` node on the spine: a self call outside tail position under `arg` and one in
tail position under `except`. -/
def args : Spine → List Unit
  | .pure => []
  | .arg s => () :: args s
  | .except s => args s

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean args

/-- The route states `ShapedModuleCallRefines` for `args` over the module of its declaration
alone (`Closing.Input.shapedModuleCallRefines_of_tail_linked`). -/
example := (args.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines _ _ _ _ _
    ([args.certified.input].map CertiLean.EndToEnd.Closing.Input.declaration) _ _ _)

set_option compiler.postponeCompile false in
/-- One unit per `arg` node up to the first `except`: a self call outside tail position only. -/
def argsOnly : Spine → List Unit
  | .pure => []
  | .arg s => () :: argsOnly s
  | .except _ => []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean argsOnly

set_option compiler.postponeCompile false in
/-- The number of `arg` nodes on the spine as a `UInt32`: a self call outside tail position under
`arg`, whose result the body adds to `1` by `UInt32.add`, a function of `lean.h`, and one in tail
position under `except`. -/
def argCount : Spine → UInt32
  | .pure => 0
  | .arg s => 1 + argCount s
  | .except s => argCount s

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean argCount

/-- The same claim for `argCount`, whose call table has the header target of `UInt32.add` after
`argCount`. -/
example := (argCount.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines _ _ _ _ _
    ([argCount.certified.input].map CertiLean.EndToEnd.Closing.Input.declaration) _ _ _)

/-- A binary tree without fields at its leaves. -/
inductive Bin where
  | leaf
  | node (a b : Bin)

set_option compiler.postponeCompile false in
/-- The number of leaves of a tree as a `UInt64`: two self calls outside tail position in one arm,
whose results the body adds by `UInt64.add`, a function of `lean.h`. -/
def Bin.size64 : Bin → UInt64
  | .leaf => 1
  | .node a b => a.size64 + b.size64

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Bin.size64

set_option compiler.postponeCompile false in
/-- The units `units`, after one more unit for an `arg` node at the root of a spine: no self
call. -/
@[noinline] def argsTail : Spine → List Unit → List Unit
  | .arg _, units => () :: units
  | _, units => units

set_option compiler.postponeCompile false in
/-- One unit per `arg` node up to the first `except`, then the units of `argsTail` of its subtree:
a self call outside tail position under `arg` and a call of the other definition `argsTail` in tail
position under `except`. -/
def argsWith : Spine → List Unit
  | .pure => []
  | .arg s => () :: argsWith s
  | .except s => argsTail s []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean argsWith

/-- The claim for `argsWith` over the module of its declaration, first, and that of `argsTail`. -/
example := (argsWith.certified.refines :
  CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines _ _ _ _ _
    ([argsWith.certified.input,
        argsWith.certified.callee.CertiLean.Tactic.SelfCallTests.argsTail.input].map
      CertiLean.EndToEnd.Closing.Input.declaration) _ _ _)

set_option compiler.postponeCompile false in
/-- Outside the routes before the last passes: one unit per element of a list, whose cells the body
reuses. -/
def units : List UInt32 → List Unit
  | [] => []
  | _ :: t => () :: units t

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: cases on x.1 : tobj: the discriminant has the type tobj in the emitter context, not UInt8
  line: join point resetjp.4 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes units

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean units

/-- The claim for `units` is that of the counted route: its self call outside tail position is a
call of its module, and its list cell takes the cell of the argument. -/
example := (units.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

/-- Outside the route: a self tail call that passes a variable, not the erased value, at a void
parameter. The C function has no parameter there, so the restart could not bind that parameter of
the source frame: `SelfTailVoidErased` fails, so `selfTailArgumentsCheck` rejects the call, for
every emitter context whose current function has that one void parameter. -/
example (directContext : CertiLean.EmitC.Direct.Context)
    (parameter : Lean.Compiler.LCNF.Param .impure) (x : Lean.FVarId)
    (parameters : directContext.currentParameters = #[parameter])
    (isVoid : parameter.type.isVoid = true) :
    ¬ CertiLean.CompCert.V318.Concrete.Runtime.SelfTailVoidErased directContext
      #[.fvar x] := by
  intro erased
  have passed := (erased (parameter, .fvar x) (by simp [parameters]) isVoid).1
  cases passed

end CertiLean.Tactic.SelfCallTests
