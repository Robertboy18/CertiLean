/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# Default arms on objects

A `cases` on an object may have a default arm. The C code reads the tag of the object with
`lean_obj_tag`, whose result has 32 bits, and a boxed scalar can hold a payload of 63 bits. At a
payload of `2 ^ 32` or more the C code can take the arm of a constructor where the source takes the
default arm (`source_default`, `target_dark`). So the claim of a function with such an arm is at
`smallTags = true`: a `cases` of its source model reads only tags below `2 ^ 32`
(`Primitives.smallTags`), and the source has no run at a larger one (`source_bounded`). No inductive
type has more constructors, so the claim leaves out no value of a Lean type. certify states the
restriction as a domain of the function (`CertiLeanCertify.defaultArmDomains`).

* `darker` has one arm for two constructors, and puts a new number in place of a smaller one in the
  other arm;
* `place` takes the number of the constructor in its default arm (`getObjTagNat`);
* `levels` also reads a once cell, so it has the claim over the values of the cell and the one after
  its initializer;
* `adder` builds a closure in one arm, and `applyDark` applies one.

They are examples; the theorems of the route hold for every module whose bodies pass the check. A
module without such an arm keeps its claim at `smallTags = false` (`Certify.CountedRoute`), where
the check takes no default arm on an object.
-/

namespace CertiLeanTest.Certify.CountedDefaults

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- A type with three constructors. -/
inductive Shade
  | light (n : Nat)
  | dark (n : Nat)
  | mixed (left right : Shade)

/-- Puts `n` in place of a smaller level of a dark shade, and makes every other shade dark. -/
def darker (n : Nat) (x : Shade) : Shade :=
  match x with
  | .dark m => if m < n then .dark n else x
  | _ => .dark n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean darker

/-- The claim of `darker` calls no table of standard externs (`false`) and reads only tags below
`2 ^ 32` (`true`). -/
example := (darker.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ .none true (asked := Contract.registry))

/-- `darker` at every reached memory: no premise on the arguments. -/
example : ∃ runtime projectionIds model view,
    CountedReachedRuns darker.certified.program runtime projectionIds model view
      darker.certified.function darker.certified.declaration darker.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, darker.certified.refines_reached _ (.least _ _ _)⟩

/-- The level of a dark shade, the number of the constructor of every other one. -/
def place : Shade → Nat
  | .dark n => n
  | x => x.ctorIdx

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean place

example := (place.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ .none true
  (asked := []))

/-! ## The arm that C takes at a tag of `2 ^ 32` or more -/

/-- A `cases` on the local `x` with an arm for the constructor `dark`, which has the tag 1, and a
default arm. The first one reads the field of the object, the second one returns `x`. -/
def arms (x y : FVarId) : Code .impure :=
  .cases (.mk ``Shade ImpureType.object x #[
    .ctorAlt ⟨``Shade.dark, 1, 1, 0, 0⟩
      (.let ⟨y, `n, ImpureType.object, .oproj 0 x⟩ (.return y)),
    .default (.return x)])

section WrongArm

variable {joins : JoinEnv} {state : CertiLean.Runtime.State} {x y : FVarId}

/-- **The source takes the default arm** at the boxed scalar `2 ^ 32 + 1`, which is no value of
`Shade`: in the model of a claim at `smallTags = false` the body returns the scalar. -/
theorem source_default (read : state.read x = some (.tagged (2 ^ 32 + 1))) :
    Exec (CertiLean.Runtime.model Source.Model.prims) joins state (arms x y)
      (.returned (.tagged (2 ^ 32 + 1)) state) :=
  .cases read rfl rfl (.return read)

/-- **The C code takes the arm of `dark`**: in the program of `darker` the call of `lean_obj_tag` on
the word of the boxed scalar `2 ^ 32 + 1` returns 1, the tag of `dark`. The C function would then
read the field of an object at an address that is no pointer. -/
theorem target_dark (base : Runtime.Interface) (memory : Memory.State) (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment
      (clightModel darker.certified.program (IsScalarRuntimeLayer.extend base)))
    (callerTemps : ClightSemantics.TempEnvironment
      (clightModel darker.certified.program (IsScalarRuntimeLayer.extend base))) :
    ∃ finalMemory, Nonempty (RuntimeRefinement.InternalCalleeExecution
      (clightModel darker.certified.program (IsScalarRuntimeLayer.extend base))
      (Laws.Clight1FunctionEntry darker.certified.program (IsScalarRuntimeLayer.extend base))
      (Clight1Header.objectTagFunction Program.GeneratedMainInlineHeader.identifiers)
      (LeanObjectTagClight.taggedScalarObjectValue
        (clightModel darker.certified.program (IsScalarRuntimeLayer.extend base)) (2 ^ 32 + 1))
      (.int 1) result callerLocals callerTemps memory finalMemory) :=
  have ⟨finalMemory, run, _⟩ := IsScalarRuntimeLayer.exists_clight1ObjectTagTaggedCallee_of_lt
    darker.certified.program base
    (darker.certified.input.objectTagLayer rfl (IsScalarRuntimeLayer.includes_extend base)).slice
    memory (payload := 2 ^ 32 + 1) (by decide) result callerLocals callerTemps
  ⟨finalMemory, run⟩

/-- At `smallTags = true` the source has no run there, so the claim says nothing about it. -/
theorem source_bounded (read : state.read x = some (.tagged (2 ^ 32 + 1)))
    (result : ExecResult (CertiLean.Runtime.model (Source.Model.primsAt true))) :
    ¬ Exec (CertiLean.Runtime.model (Source.Model.primsAt true)) joins state (arms x y)
      result := by
  intro execution
  obtain ⟨value, tag, _, found, tagRead, _⟩ := (Exec.cases_iff _ _ _ _ _).mp execution
  obtain rfl : value = .tagged (2 ^ 32 + 1) := Option.some.inj (found.symm.trans read)
  have read : (CertiLean.Runtime.Value.tagged (2 ^ 32 + 1)).readTag? true state = some tag :=
    tagRead
  have small := CertiLean.Runtime.Value.lt_of_readTag? rfl read
  cases CertiLean.Runtime.Value.caseTag?_of_readTag? read
  exact absurd small (by decide)

/-- At `smallTags = true` the tag of every constructor of `Shade` is read as before. -/
example (address : CertiLean.Runtime.Address) (object : CertiLean.Runtime.HeapObject)
    (found : state.heap address = some object) (small : object.header.tag < 3) :
    (CertiLean.Runtime.model (Source.Model.primsAt true)).tag (.heap address) state =
      some object.header.tag :=
  have tag : (CertiLean.Runtime.Value.heap address).caseTag? state = some object.header.tag := by
    simp [CertiLean.Runtime.Value.caseTag?, found]
  CertiLean.Runtime.Value.readTag?_of_caseTag? (small := true) tag
    fun _ => Nat.lt_trans small (by decide)

end WrongArm

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms source_default target_dark source_bounded

/-! ## The check -/

/-- Without the bound no `cases` with a default arm on an object passes the check. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    (layer : Option (ObjectTagLayer program runtime)) (callee : JoinedCallee program runtime)
    (tags : Bool) {x : FVarId} {type : Expr} {alternatives : List (Alt .impure)}
    (lookup : callee.directContext.localType x = some type)
    (object : isConstType ``UInt8 type = false) (default : constructorArms alternatives = false) :
    RouteWitness.casesCheck layer callee tags false x alternatives = false := by
  simp [RouteWitness.casesCheck, lookup, object, default]

/-! ## Closed terms and closures beside a default arm -/

/-- The first element two times. -/
@[noinline] def again (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | n :: rest => n :: n :: rest

/-- A closed list after the level of a dark shade. Its initializer calls a function of the
module. -/
def levels : Shade → List Nat
  | .dark n => n :: again [1, 2]
  | _ => again [1, 2]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean levels

example := fun value typed => (levels.certified.refines value typed :
  HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ .none true)
example := fun base runtime => (levels.certified.refines_initial_cells base runtime :
  EvaluatedStaticRuns _ _ _ _ levels.certified.initializer_plan _ _ levels.certified.once_units
    _ _ _ _ (AfterCells.tables _ _ _ _ _ _ _ _ _ _ .none true false))

/-- Adds the level of a dark shade. -/
def adder : Shade → Option (Nat → Nat)
  | .dark n => some fun x => x + n
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean adder

example := (adder.certified.refines :
  HeaderRouteBuiltModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ .none true (asked := []))

/-- Applies `f` to the level of each dark shade. -/
def applyDark (f : Nat → Nat) : List Shade → List Nat
  | [] => []
  | .dark n :: rest => f n :: applyDark f rest
  | _ :: rest => applyDark f rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyDark

example := (applyDark.certified.refines :
  HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ _ .none true (asked := []))

/-! ## Reports -/

-- The restriction is a domain of the function, not a premise of its claim, and a claim without the
-- switch has none.
run_meta do
  let env ← getEnv
  for f in [``darker, ``place, ``levels, ``adder, ``applyDark] do
    let refines := f ++ `certified ++ `refines
    unless CertiLeanCertify.defaultArmDomains env [refines] ==
        #[CertiLeanCertify.defaultArmDomain] do throwError "{f}: no domain"
  unless (CertiLeanCertify.claimReportWithReached env ``darker.certified.refines_reached).1.1 ==
      some #[] do throwError "darker: premises at the reached memories"
  -- The claim after the initializers names their cells, and it has the domain too.
  let filled := ``levels.certified.refines_initial_cells
  let some evaluated := env.find? filled | throwError "no claim for levels"
  unless (CertiLeanCertify.claimReportWithReached env filled).1.1 == some #[] &&
      (CertiLeanCertify.initializersRun env filled).isEmpty &&
      (CertiLeanCertify.initializerCells? env evaluated.type.getForallBody.getAppArgs).any (·.size == 1) &&
      CertiLeanCertify.defaultArmDomains env [filled] == #[CertiLeanCertify.defaultArmDomain] do
    throwError "levels: {CertiLeanCertify.initializersRun env filled}"
  let some info := env.find? ``darker.certified.refines | throwError "no claim of darker"
  let head := info.type.getAppFn
  let some switch := CertiLeanCertify.binderIndex? env head.constName! `smallTags | throwError "no switch"
  let plain := mkAppN head (info.type.getAppArgs.set! switch (toExpr false))
  if CertiLeanCertify.boundsTags env plain then throwError "a domain without the switch"

/-! ## A sparse switch after a previous match -/

namespace Narrow

open Closing.Sparse

inductive Reply where
  | data (n : Nat)
  | error (n : Nat)
  | pending
  | absent

@[inline] def resolved : Reply → Bool
  | .data _ | .error _ => true
  | .pending | .absent => false

@[noinline] def resolveSlow (x : Reply) : { y // resolved y } :=
  match x with
  | .pending => ⟨.data 5, rfl⟩
  | _ => ⟨.error 7, rfl⟩

@[inline] def resolve (x : Reply) : { y // resolved y } :=
  if h : resolved x then ⟨x, h⟩ else resolveSlow x

/-- The compiled body tests for pending and absent replies and jumps to
a second switch. Only the two resolved constructors have arms there. -/
def read (x : Reply) : Nat :=
  match resolve x with
  | ⟨.data n, _⟩ => n
  | ⟨.error n, _⟩ => n + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean read

/-- A tag from another switch cannot execute an absent arm, even if
the tag is in the whole-body table. -/
theorem missingArm {whole active : GlobalInfo} {c : Cases .impure}
    (checked : Selection whole active c) {rt : RuntimeModel} {joins : JoinEnv}
    {state : rt.State} {discr : rt.Value} {tag : Nat} {result : ExecResult rt}
    (read : rt.read state c.discr = some discr) (tagged : rt.tag discr state = some tag)
    (missing : tag ∉ explicitTags c.alts)
    (noDefault : ∀ body, .default body ∉ c.alts.toList) :
    ¬ CertiLean.Exec rt joins state (.cases c) result := by
  intro run
  obtain ⟨d, t, body, lookup, tagOf, _, selected, _⟩ := checked.runs rt joins state result run
  obtain rfl := Option.some.inj (lookup.symm.trans read)
  obtain rfl := Option.some.inj (tagOf.symm.trans tagged)
  rcases selected with ⟨info, mem, same, _, _⟩ | ⟨_, mem⟩
  · exact missing (List.mem_filterMap.mpr ⟨_, mem, congrArg some same⟩)
  · exact noDefault body mem

/-- A local domain cannot justify a tag missing from the original table. -/
example (x : FVarId) :
    let c : Cases .impure := .mk ``Reply ImpureType.object x #[
      .ctorAlt ⟨``Reply.error, 1, 1, 0, 0⟩ (.return x)]
    let whole := GlobalInfo.ofConstructorTags fun _ => [0]
    let unchecked := GlobalInfo.ofConstructorTags fun _ => [1]
    legal unchecked c = true ∧ legal whole c = false ∧ legal (activeGlobals whole) c = false := by
  exact ⟨rfl, rfl, rfl⟩

#assert_axioms read.certified.refines read.certified.refines_reached missingArm
  selection_of_legal of_check

end Narrow

end CertiLeanTest.Certify.CountedDefaults
