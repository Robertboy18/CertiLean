/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.EndToEnd.Closing.Closure.Reached
import CertiLean.Passes.Boxing.Calls
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
import CertiLeanTest.Certify.EarlierDecision

/-!
# Applications of a closure the body receives

A body that applies a closure value it did not allocate, `let x := f a₁ … aₙ` with `f` a
parameter (`LetValue.fvar`), passes the line check (`Closing.lineValueCheck` takes it at 1 to
`closureMaxArgs` arguments), so the line route is selected, and the counted route certifies it
(`Counted.certifyClosure`): one `ClosureBodyReadyOn.apply` per application at the header
`EndToEnd.lp64ApplicationHeader` of its arity, then the body validator on the rest of the body.

* `applyParam` (`f a`, `lean_apply_1`) and `applyTwo` (`f a b`, `lean_apply_2`) are certified
  there, with `refines` stated as `EndToEnd.ModuleEntryClosureCountedRefinesWith` at the closure
  applications `MatchedApplyClosure call`, for every call relation `call` (the shapes of most of
  the Init/Std functions whose only blocker is a closure application).
* An example: the premises `callees`, `reads` and `results` of `applyParam.certified.refines` hold
  at the empty call relation. At that relation the source model has no run through the
  application, so the example shows only that the premises are consistent.
* `applyBoth` (two applications, `g (f a)`), `applySixteen` (16 arguments, `lean_apply_16`),
  `applyErased` (`f ◾ a`, an erased type argument, boxed by `lean_box(0)`), `applySome` (a
  constructor of the application's result) and `applyTagged` (a result of the impure type
  `tagged`) are certified the same way.
* `applyByte` unboxes the byte result of the application, `applyHalf` the `UInt16` result,
  `applyThenPick` branches on the unboxed `Bool` result and `applyBoolThen` passes it boxed to a
  second closure: `certilean` evaluates these bodies with the inline-closure header, where
  the closure route reads each unbox right after an application as a `ClosureBodyReadyOn.unbox`
  step, so it certifies them. `applyWord` unboxes a `UInt64` result, which `lean_unbox_uint64`
  reads from a boxed object and no `ClosureBodyReadyOn.unbox` step takes, so it needs the scalar heap
  of the counted route.
* `instDecidableEqLower`, the derived `DecidableEq` of a structure of one field, projects the
  fields, applies the instance parameter and unboxes its `Bool` result: certified.
* `applyLitArg` boxes a `UInt8` literal before the application: the closure route reads the
  literal as a `ClosureBodyReadyOn.scalarLiteral` step, so it is certified. `applyThenCompare` takes
  the literal and the unbox after the application the same way and stops at the following call
  of `instDecidableEqOrdering`, which no closure step takes. `applyWordArg` passes a boxed
  `UInt64` literal, a closed constant read under an `inc`: the routes before the counted route reject
  it, and the counted route certifies it.
* `applyEqVar` (`f a == b`, `lean_uint8_dec_eq`), `applyAddVar` (`f a + b`, `lean_uint8_add`) and
  `applyEqSeven` (`f a == 7`) call a `lean.h` function with a header row after the application:
  the closure route takes the call as a call target of the body after the applications, over the
  function map `Closing.moduleLinkedFunctions` at the links of the header rows, and the claim
  takes the links with their proof `Header.ExternLink`, so they are certified. `applyNatAdd`
  (`f a + a`) calls `Nat.add`, which has no header row of the line route, so the residual route
  rejects it in the phase G, with the hole at that call after the application; the counted route
  certifies it.
* `applyMany` applies a closure to 17 arguments, above `closureMaxArgs`, where the emitter calls
  `lean_apply_m` on an argument array: the line check rejects it, so it stays in the phase S,
  outside any route of `lean_apply_n`.
* Three examples: the line check takes `let y := f a; return y` (`Closing.lineValueCheck` takes
  the application of a bound closure to between 1 and `closureMaxArgs` bound arguments), and
  rejects it at 17 arguments and when `f` is not bound.
* `runWorld` (`x : BaseIO Nat`, returned as is) applies the closure `x` to the world token, a void
  parameter that the C function does not take: the claim
  `EndToEnd.ModuleEntryClosureCountedRefinesWith` relates the C arguments to the non-void entries
  of the arguments (`nonvoidEntries`), so it is certified, and an example states that claim at the
  empty call relation. One example; the claim has this form for every program.
* `entryCountedRefines_of_closureApplication`: for every checked program, Clight function,
  declaration, headroom and arity table, a body that starts with a closure application meets
  `EndToEnd.EntryCountedRefines`, because its source model (`Source.Model.prims`, whose
  `applyClosure` is empty) has no run through the application. This covers all programs. The counted
  route therefore states the claim at closure applications that have runs
  (`MatchedApplyClosure call`, under the premises `callees`, `reads` and `results` on the calls
  of `call`); a claim at `EntryCountedRefines` would hold of every C function.

The other bodies of this route are in `ClosureParameter.Cases` (a branch at the head),
`ClosureParameter.Results` (a branch on the result of an application) and `ClosureParameter.Callees`
(applications in a callee).
-/

namespace CertiLean.Tactic.ClosureParameterTests

/-- A closure parameter applied to one argument. -/
def applyParam (f : Nat → Nat) (a : Nat) : Nat := f a

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyParam

/-- A closure parameter applied to two arguments. -/
def applyTwo (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTwo

open Lean CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
  CertiLean.EndToEnd in
/-- The premises of `applyParam.certified.refines` hold at the empty call relation, where the
conclusion has no source run through the application. At a code map that points every function
to the block of its emitted C function (`pointers`), the claim keeps the closure blocks;
`ModuleEntryClosureCountedRefinesAt.toWith` drops them at the return. -/
example {code : Name → Value}
    (pointers :
      ∀ {f : Name} {info : CertiLean.EmitC.Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (applyParam.certified.ready.callee applyParam.certified.program
              (ClosureApplicationRuntimeLayer.extend applyParam.certified.program
                (dispatcher applyParam.certified.program))).directContext
            CertiLean.EmitC.LP64ClightContext.context f info)
        block,
        (clightModel applyParam.certified.program
              (ClosureApplicationRuntimeLayer.extend applyParam.certified.program
                (dispatcher applyParam.certified.program))).findSymbol
            source.identifier = some block →
          code f = .pointer block Offset.zero) :
    ModuleEntryClosureCountedRefinesWith applyParam.certified.program
      (ClosureApplicationRuntimeLayer.extend applyParam.certified.program
        (dispatcher applyParam.certified.program))
      dispatcherIds (GlobalInfo.ofDecls [applyParam.certified.declaration]) []
      applyParam.certified.function applyParam.certified.declaration applyParam.certified.code code 0
      (MatchedApplyClosure fun _ _ _ _ _ => False) :=
  (applyParam.certified.refines (fun _ _ _ _ _ empty => empty.elim)
    (fun _ _ _ _ _ empty => empty.elim) (fun empty => empty.elim) pointers).1.2.toWith

/-- A `BaseIO` action run on the world token: the closure `x` applied at a void parameter. -/
def runWorld (x : BaseIO Nat) : BaseIO Nat := x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean runWorld

open Lean CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
  CertiLean.EndToEnd in
/-- The claim of `runWorld`, whose world parameter is void, at the empty call relation. At a code
map that points every function to the block of its emitted C function (`pointers`), the claim
keeps the closure blocks; `ModuleEntryClosureCountedRefinesAt.toWith` drops them at the return. -/
example {code : Name → Value}
    (pointers :
      ∀ {f : Name} {info : CertiLean.EmitC.Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (runWorld.certified.ready.callee runWorld.certified.program
              (ClosureApplicationRuntimeLayer.extend runWorld.certified.program
                (dispatcher runWorld.certified.program))).directContext
            CertiLean.EmitC.LP64ClightContext.context f info)
        block,
        (clightModel runWorld.certified.program
              (ClosureApplicationRuntimeLayer.extend runWorld.certified.program
                (dispatcher runWorld.certified.program))).findSymbol
            source.identifier = some block →
          code f = .pointer block Offset.zero) :
    ModuleEntryClosureCountedRefinesWith runWorld.certified.program
      (ClosureApplicationRuntimeLayer.extend runWorld.certified.program
        (dispatcher runWorld.certified.program))
      dispatcherIds (GlobalInfo.ofDecls [runWorld.certified.declaration]) []
      runWorld.certified.function runWorld.certified.declaration runWorld.certified.code code 0
      (MatchedApplyClosure fun _ _ _ _ _ => False) :=
  (runWorld.certified.refines (fun _ _ _ _ _ empty => empty.elim)
    (fun _ _ _ _ _ empty => empty.elim) (fun empty => empty.elim) pointers).1.2.toWith

/-- Two closure parameters, the second applied to the result of the first. -/
def applyBoth (f g : Nat → Nat) (a : Nat) : Nat := g (f a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyBoth

/-- A closure parameter applied to 16 arguments, `closureMaxArgs` (`lean_apply_16`). -/
def applySixteen (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat) (a b c d e g h i j k l m n o p q : Nat) : Nat :=
  f a b c d e g h i j k l m n o p q

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applySixteen

/-- A closure parameter applied to an erased type argument and a variable (`f ◾ a`). -/
def applyErased (f : (α : Type) → α → α) (a : Nat) : Nat := f Nat a

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyErased

/-- A constructor of the result of a closure application. -/
def applySome (f : Nat → Nat) (a : Nat) : Option Nat := some (f a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applySome

/-- A closure application whose result is an instance of `Lean.Order.CCPO`, a class whose fields
are a relation and proofs, all erased, so the result has the impure type `tagged`. -/
@[instance_reducible] def applyTagged (inst : (α : Type) → Lean.Order.CCPO (Option α)) :
    Lean.Order.CCPO (Option Nat) :=
  inst Nat

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyTagged

/-- A closure application whose byte result is unboxed after it. -/
def applyByte (f : Nat → UInt8) (a : Nat) : UInt8 := f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean applyByte

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms applyByte.certified.refines_placed

/-- A closure application whose `UInt16` result is unboxed after it. -/
def applyHalf (f : Nat → UInt16) (a : Nat) : UInt16 := f a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyHalf

/-- A branch on the unboxed `Bool` result of a closure application to a borrowed argument. -/
def applyThenPick (p : Nat → Bool) (a : @& Nat) : Nat := if p a then 1 else 2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyThenPick

/-- The `Bool` result of one closure application passed to a second closure. -/
def applyBoolThen (p : Nat → Bool) (q : Bool → Bool) (a : @& Nat) : Bool := q (p a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyBoolThen

/-- A closure application whose `UInt64` result is unboxed after it, by `lean_unbox_uint64`. -/
def applyWord (f : Nat → UInt64) (a : Nat) : UInt64 := f a

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyWord (witness hole): let _x.3 := f.1 a.2; the residual CertiLean.Tactic.ClosureParameterTests.applyWord.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ applyWord.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady applyWord.certified.input.programCertificate applyWord.certified.program (EndToEnd.dispatcher applyWord.certified.program) EndToEnd.dispatcherIds [applyWord.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [applyWord.certified.declaration])) applyWord.certified.input.functions (applyWord.certified.ready.callee applyWord.certified.program (EndToEnd.dispatcher applyWord.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes applyWord

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyWord

/-- A boxed `UInt8` literal passed to a closure application. -/
def applyLitArg (f : UInt8 → Nat) : Nat := f 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyLitArg

/-- A structure of one field with a derived `DecidableEq`: the instance projects the two fields,
applies the instance parameter to them and unboxes the `Bool` result. -/
structure Lower (α : Type) where
  lower : α
deriving DecidableEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqLower

/-- A decision on an `Ordering` result: a literal and the unbox after the application, then a call
of `instDecidableEqOrdering`. -/
def applyThenCompare (cmp : Nat → Nat → Ordering) (a b : Nat) :
    Decidable (cmp a b = .lt) := inferInstance

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyThenCompare (witness value (hole), without node checks): let _x.7 := instDecidableEqOrdering _uniq.6 _uniq.5; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean applyThenCompare

/-- A boxed `UInt64` literal, a closed constant that `lean_unbox_uint64` would read, passed to a
closure application. -/
def applyWordArg (f : UInt64 → Nat) : Nat := f 5

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyWordArg (witness read (rc (hole)), without node checks): let _x.5 := f.3 _uniq.4; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes applyWordArg

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyWordArg
example := fun value typed => (applyWordArg.certified.refines value typed :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := false, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-- `lean_uint8_dec_eq` on the unboxed byte result of a closure application and a parameter. -/
def applyEqVar (f : Nat → UInt8) (a : Nat) (b : UInt8) : Bool := f a == b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyEqVar

/-- `lean_uint8_add` on the unboxed byte result of a closure application and a parameter. -/
def applyAddVar (f : Nat → UInt8) (a : Nat) (b : UInt8) : UInt8 := f a + b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyAddVar

/-- `lean_uint8_dec_eq` on the unboxed byte result of a closure application and a literal. -/
def applyEqSeven (f : Nat → UInt8) (a : Nat) : Bool := f a == 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyEqSeven

/-- `Nat.add` on the result of a closure application, which has no header row of the line route. -/
def applyNatAdd (f : Nat → Nat) (a : Nat) : Nat := f a + a

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ClosureParameterTests.applyNatAdd (witness hole, without node checks): let _x.4 := Nat.add _uniq.3 a.2; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes applyNatAdd

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyNatAdd
open CertiLean.CompCert.V318.Concrete.Runtime in
example := (applyNatAdd.certified.refines :
  EndToEnd.HeaderRouteClosuresModuleCallRefines
    { drops := true, closures := true, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ _ _ _ (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- A closure parameter applied to 17 arguments, past `closureMaxArgs`. -/
def applyMany (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat) (a : Nat) : Nat :=
  f a a a a a a a a a a a a a a a a a

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let _x.3 := f.1 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 is not an erased value, a small natural literal or a scalar literal
  line: let _x.3 := f.1 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2 a.2: a closure application to 17 arguments, which the line route takes only to between 1 and 16
-/
#guard_msgs (drop warning, all) in
certilean applyMany

open Lean Lean.Compiler.LCNF in
/-- The line check takes `let y := f a; return y`. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`f⟩, ⟨`a⟩]
    (.let ⟨⟨`y⟩, `y, .const ``Nat [], .fvar ⟨`f⟩ #[.fvar ⟨`a⟩]⟩ (.return ⟨`y⟩)) = true := rfl

open Lean Lean.Compiler.LCNF in
/-- The line check rejects the application of `f` to 17 arguments, past `closureMaxArgs`. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`f⟩, ⟨`a⟩]
    (.let ⟨⟨`y⟩, `y, .const ``Nat [], .fvar ⟨`f⟩ (Array.replicate 17 (.fvar ⟨`a⟩))⟩
      (.return ⟨`y⟩)) = false := rfl

open Lean Lean.Compiler.LCNF in
/-- The line check rejects the application of a variable bound by no `let` or parameter. -/
example : CertiLean.EndToEnd.Closing.lineCheck (GlobalInfo.ofDecls []) [⟨`a⟩]
    (.let ⟨⟨`y⟩, `y, .const ``Nat [], .fvar ⟨`f⟩ #[.fvar ⟨`a⟩]⟩ (.return ⟨`y⟩)) = false := rfl

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete in
/-- A body that starts with a closure application meets `EntryCountedRefines` at every checked
program and Clight function: the source model has no run through the application. -/
theorem entryCountedRefines_of_closureApplication (program : CheckedProgram)
    (function : CertiLean.CompCert.V318.Clight.Function) (declaration : Decl .impure)
    (headroom : Nat) (globals : GlobalInfo) {decl : LetDecl .impure} {next : Code .impure}
    {closure : FVarId} {arguments : Array (Arg .impure)}
    (value_eq : decl.value = .fvar closure arguments) :
    CertiLean.EndToEnd.EntryCountedRefines program function declaration (.let decl next)
      headroom globals := by
  intro _ _ _ _ _ _ _ execution
  obtain ⟨_, _, step, _⟩ := (CertiLean.Exec.let_iff _ _ _ _ _ _).mp execution
  rw [value_eq] at step
  obtain ⟨_, _, _, _, apply⟩ := CertiLean.Runtime.evalLet_closureApply_data step
  exact apply.elim

/--
info: 'CertiLean.Tactic.ClosureParameterTests.entryCountedRefines_of_closureApplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (drop warning, all) in
#print axioms entryCountedRefines_of_closureApplication

-- Keep the refinement and check the precise source theorem, including the
-- callback condition. The audit count alone cannot distinguish proof shapes.
run_meta do
  for f in [``applyParam, ``applyTwo, ``runWorld, ``applySixteen, ``applyErased, ``applyTagged] do
    discard <| Lean.getConstInfo (f ++ `certified.refines)
    let info ← Lean.getConstInfo (f ++ `certified.total)
    unless info.type.getForallBody.isAppOf ``CertiLean.EmitC.Callback.Computes do
      throwError "missing callback theorem for {f}"

end CertiLean.Tactic.ClosureParameterTests
