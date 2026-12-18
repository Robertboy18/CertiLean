/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ClosureContracts
import CertiLean.EndToEnd.Closing.ClosureHeader
import CertiLean.EndToEnd.Closing.ClosureModule
import CertiLean.EndToEnd.Closing.ClosureOwned
import CertiLean.EndToEnd.Closing.Counted
import CertiLean.EndToEnd.Closing.PapLine
import CertiLean.EndToEnd.Closing.TableDeclarations
import CertiLean.Runtime.Contract.ClosureNatSubLet
import CertiLean.Simulation.Concrete.Body.RunValidate
import CertiLean.Simulation.Concrete.Closure.OwnedApply
import CertiLean.Tactic.Body.ClosureProfile
import CertiLean.Tactic.Certify.Calls
import CertiLean.Tactic.Certify.Module

/-!
# The steps of a body that applies closures

The counted route of `certilean` certifies a body of the line route that starts with closure
applications by `ClosureBodyReady` (`Closure/BodyReady.lean`): one constructor of
`ClosureBodyReadyOn` per `let` of its head, and the setter check of the body with the steps of the
primitives (`ClosureLeafReady`). This module reads that head and builds the proof of each step:

* `ClosureStep` and `closureApplications`: the closure applications `let x := f y₁ … yₙ` at the
  head of a body, as the kernel's head normal forms show, with the natural literals, boxes,
  constructors, scalar stores, increments, projections, releases, boxed scalars, partial
  applications, unboxes and unboxed scalar literals around them, a final `cases` block on the C
  `if` route whose arms apply closures, and the body after them;
* `natSubApplied` and `bigApplied`: whether the body after a `Nat.sub` let applies a closure to
  its result right away, or on every path after projections, increments, releases and `cases`;
* `closureTail?`, `closureTail`, `appliesCases`, `takesClosure` and `releasesClosure`: the same
  reading on the LCNF body itself, for the routes that look past such a head (`appliesCases`: a
  `cases` on the result of the first application, after increments; `releasesClosure`: a head
  with a release, projection or unboxing that the head without projections,
  `closureTail? false`, does not read);
* `constructorParam` and `closureParam`: whether a released parameter is of a constructor type or
  a closure, and `releasedParams`: the parameters that the releases of a head release;
* `applicationReady`, `naturalReady`, `boxReady`, `constructorReady`, `scalarSetReady`,
  `incrementReady`, `projectionReady`, `boxedScalarReady`, `unboxReady`, `scalarLiteralReady` and
  `papReady`: the proof of `ClosureBodyReadyOn` of a body before one step from the proof of the
  body after it, with the premises of the step by `Eq.refl` or `decide`;
* `closureLeafReady`, `closureLeafProof` and `closureBodyReady`: the proof of `ClosureLeafReady`
  (the setter check by one kernel evaluation, the steps by
  `Source.Model.closurePrims_keepsCountedSteps`) and of `ClosureBodyReady` from the steps;
  `noClosures` and `ownedClosureReady`: the leaf `ClosureOwnedBodyReady.closure` of an owned head;
  `trueImpliesProof` and `guardedProof`: the setter check of the declarations and of a body;
* `ownedReady`: the proof of `ClosureOwnedBodyReady` of a head that releases owned parameters,
  with `ownedErase` (the owned locals that a closure application consumes and their permutation),
  `headApplies`, `incrementAfterApply` and `withKeeps` (the premise `ApplicationsKeepReady` of its
  closure applications, and `ApplicationsKeepCounts` with it when an increment follows one).

The counted route itself (`certifyClosure`) is in `Tactic/Certify/Counted.lean`.
-/

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether objects of the LCNF mono type `type` are constructors: its head is an inductive type
without builtin runtime support (`isRuntimeBuiltinType`: strings, arrays, thunks, tasks, big
numbers and the scalar types). Closures, `lcAny` and opaque types (references, promises and
other external objects, which the mono type shows through their trivial structure) are not. -/
def constructorType (type : Expr) : CoreM Bool := do
  let .const name _ := type.getAppFn | return false
  return !isRuntimeBuiltinType name && (← getEnv).find? name matches some (.inductInfo _)

/-- The LCNF mono type of the declaration `name`, when the compiler gives one. -/
def monoType? (name : Name) : CoreM (Option Expr) :=
  tryCatch (some <$> (toMonoType =<< getOtherDeclBaseType name [])) fun _ => pure none

/-- The domain of the parameter of binder name `binderName` in the LCNF mono type `type` of its
declaration: at `position = some (i, n)` when `type` has `n` leading binders at least (one per
parameter of the declaration, then those of a result of function type, such as an instance of a
class with one field), the binder at the parameter's index `i`, whatever its name (the
binder of an arrow `α → β` is `a`, while the compiler names the parameter of a definition by
equations `x`, and instance parameters share the name `inst`); otherwise the only binder of its
name (`source`); `none` when there is no such binder. -/
def paramDomain? (type : Expr) (binderName : Name) (position : Option (Nat × Nat) := none) :
    Option Expr :=
  let all := binders type
  match position with
  | some (index, count) =>
    if count ≤ all.length then (all[index]?).map (·.2) else named all
  | none => named all
where
  /-- The domain of the only binder of the name of `binderName`. -/
  named (all : List (Name × Expr)) : Option Expr :=
    match all.filter (·.1 == source binderName) with
    | [(_, domain)] => some domain
    | _ => none
  /-- A binder name without its macro scopes and the numeric suffix of the compiler's copy. -/
  source (name : Name) : Name :=
    match name.eraseMacroScopes with
    | .num stem _ => stem
    | name => name
  /-- The binder names and domains of the leading `∀`s of a type. -/
  binders : Expr → List (Name × Expr)
    | .forallE name domain body _ => (source name, domain) :: binders body
    | _ => []

/-- Whether the parameter of binder name `binderName` has a `constructorType` in the LCNF mono type
`type` of its declaration, at its domain `paramDomain? type binderName position`. -/
def constructorParam (type : Expr) (binderName : Name) (position : Option (Nat × Nat) := none) :
    CoreM Bool := do
  let some domain := paramDomain? type binderName position | return false
  constructorType domain

/-- Whether the parameter of binder name `binderName` is a closure in the LCNF mono type `type` of
its declaration: its domain `paramDomain? type binderName position` is a function type. -/
def closureParam (type : Expr) (binderName : Name) (position : Option (Nat × Nat) := none) :
    Bool :=
  (paramDomain? type binderName position).any (·.isForall)

/-- A `let` at the head of a body that applies closure parameters, as `closureApplications`
reads it: a closure application `let x := f y₁ … yₙ` (`apply`: its declaration, the body after
it, the closure, the arguments and `n`) or a `let` of a natural literal below `UInt32.size` with an
object-represented destination before an application (`natural`: its declaration, the body after
it and the literal) or a box `let x := box y` before an application (`box`: its declaration, the
body after it, the type and the boxed variable) or a `let x := ctor info arguments` of a
constructor with a field before an application (`constructor`: its declaration, the body after it,
the constructor and the arguments) or a scalar store `sset x[i, offset] : type := y` before an
application (`scalarSet`: `x`, `y`, `i`, `offset`, `type` and the body after it) or a
nonpersistent increment `inc x n c false` with `n ≤ LEAN_RC_INC_MAX` before an application
(`increment`: `x`, `n`, `c` and the body after it) or a field projection `let y := x.i` with an
object-represented destination before an application (`projection`: its declaration and the body
after it) or a release `dec x 1 c false` of an object before an application, with no object
count or a literal one below `2 ^ 32` (`decrement`: `x`, `c`, the count and the body after it) or
a `let` of an erased value or of a constructor without fields with an
object-represented destination before an application (`boxedScalar`: its declaration, the body
after it, the index of its `lean_box` and the proof of `Clight1.BoxedScalarValue`) or, last, a
`cases` block on the C `if` route whose arms apply closures (`branch`: the type name, the result
type, the discriminant and the list of alternatives of the block and, for each alternative, the
alternative, its body, the steps of its body and the body after them). A `let` of a partial
application `pap g ys` before an application is a step too (`pap`: its declaration, the body after
it, its value and `g`), on the line route and at the inline-closure header in a body without
releases, and so is, at the inline-closure header, a `let y := unbox x` of type `UInt8`, `UInt16`
or `UInt32` before an application or right after one (`unbox`: its declaration, the body after it,
`x` and the proof of `ScalarUnbox` of its type), and so is a `let` of an unboxed scalar literal
before an application or right after one (`scalarLiteral`: its declaration, the body after it and
the literal). A call `let y := g ys` of a function `g` among the callees whose bodies apply
closures ends the steps (`call`: its declaration, the body after it and `g`). A call
`let y := g ys` of a function `g` among the contract names that the route reads is a step too
(`contractLet`: its declaration, the body after it and `g`). A `let n := Nat.sub ys` right before
a closure application `let z := g xs` that consumes `n` once among its arguments is a step when the
route reads it (`natArithApply`: the declarations of the call and of the application, the body
after the application, the closure, the arguments `ys` of the call, the arguments `xs` and their
number). -/
inductive ClosureStep where
  | apply (declaration next closure arguments : Expr) (size : Nat)
  | natural (declaration next literal : Expr)
  | box (declaration next sourceType valueId : Expr)
  | constructor (declaration next info arguments : Expr)
  | scalarSet (objectId valueId wordIndex offset type next : Expr)
  | increment (objectId count check next : Expr)
  | projection (declaration next : Expr)
  | decrement (objectId check objects next : Expr)
  | boxedScalar (declaration next index valueShape : Expr)
  | branch (typeName resultType discriminant alternatives : Expr)
      (arms : Array (Expr × Expr × Array ClosureStep × Expr))
  | pap (declaration next value : Expr) (function : Name)
  | unbox (declaration next valueId scalar : Expr)
  | scalarLiteral (declaration next literal : Expr)
  | call (declaration next : Expr) (function : Name)
  | contractLet (declaration next : Expr) (function : Name)
  | natArithApply (declaration application next closure values arguments : Expr) (size : Nat)

/-- The proof of `ScalarUnbox` of the impure type `type`, by the Surface-C type that the kernel
reduces `Direct.ofImpureType? type` to: `ScalarUnbox.narrow` of `NarrowUnbox.uint8` or
`NarrowUnbox.uint16`, or `ScalarUnbox.uint32`; `none` for the other types. -/
def scalarUnbox? (type : Expr) : MetaM (Option Expr) := do
  let (``Option.some, #[_, surface]) := (← Body.kernelWhnf
      (mkApp (mkConst ``EmitC.Direct.ofImpureType?) type)).getAppFnArgs
    | return none
  let narrow (proof : Name) : MetaM Expr := do
    let #[source, surface, size] := (← inferType (mkConst proof)).getAppArgs
      | throwError "counted: unexpected statement of {proof}"
    return mkApp4 (mkConst ``ScalarUnbox.narrow) source surface size (mkConst proof)
  match (← Body.kernelWhnf surface).constName? with
  | some ``CertiLean.EmitC.Surface.CType.uint8 => some <$> narrow ``NarrowUnbox.uint8
  | some ``CertiLean.EmitC.Surface.CType.uint16 => some <$> narrow ``NarrowUnbox.uint16
  | some ``CertiLean.EmitC.Surface.CType.uint32 => return some (mkConst ``ScalarUnbox.uint32)
  | _ => return none

/-- The release `dec x 1 c false o` at the head `head` (a kernel head normal form) with no object
count `o` (`lean_dec`, `lean_dec_ref`) or a literal one below `2 ^ 32` (`lean_dec_ref_known`), as
a step (`ClosureStep.decrement`) with the body after it; `none` for any other head. -/
def releaseStep? (head : Expr) : MetaM (Option (ClosureStep × Expr)) := do
  let (``Code.dec, #[_, objectId, count, check, persistent, objects, next, _]) :=
      head.getAppFnArgs | return none
  let .lit (.natVal value) ← Body.kernelWhnf count | return none
  unless value == 1 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do return none
  if let (``Option.some, #[_, known]) := (← Body.kernelWhnf objects).getAppFnArgs then
    let .lit (.natVal knownValue) ← Body.kernelWhnf known | return none
    unless knownValue < 2 ^ 32 do return none
  else unless (← Body.kernelWhnf objects).isAppOf ``Option.none do return none
  return some (.decrement objectId check objects next, next)

/-- The releases at the head of `code` (`releaseStep?`), as steps, with the body after them. -/
partial def leadingReleases (code : Expr) (steps : Array ClosureStep := #[]) :
    MetaM (Array ClosureStep × Expr) := do
  let some (step, next) ← releaseStep? (← Body.kernelWhnf code) | return (steps, code)
  leadingReleases next (steps.push step)

/-- The closure application `let z := g xs` (`LetValue.fvar`) at the head of the body `code`, at
`1 ≤ n ≤ closureMaxArgs` arguments, whose closure is not the local `result` and whose arguments
name `result` exactly once: its declaration, the body after it, the closure, the arguments and
their number; `none` otherwise. -/
def natApplication? (code result : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Nat)) := do
  let (``Code.let, #[_, application, next]) := (← Body.kernelWhnf code).getAppFnArgs
    | return none
  let value ← Body.kernelWhnf
    (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) application)
  let (``LetValue.fvar, #[_, closure, arguments]) := value.getAppFnArgs | return none
  let elements ← Body.listElements (← mkAppM ``Array.toList #[arguments])
  unless 0 < elements.size && elements.size ≤ EmitC.RuntimeHeaderClight.closureMaxArgs do
    return none
  let name (fvarId : Expr) : MetaM (Option Name) :=
    Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)
  let some resultName ← name result | return none
  if (← name closure) == some resultName then return none
  let mut uses := 0
  for element in elements do
    if let (``Arg.fvar, #[_, fvarId]) := (← Body.kernelWhnf element).getAppFnArgs then
      if (← name fvarId) == some resultName then uses := uses + 1
  unless uses == 1 do return none
  return some (application, next, closure, arguments, elements.size)

/-- The closure applications `let x := f y₁ … yₙ` (`LetValue.fvar`) at the head of the body
`code`, as the kernel's head normal forms show, at `1 ≤ n ≤ closureMaxArgs` arguments, and the
`let`s of natural literals below `UInt32.size` with an object-represented destination
(`Direct.isObjectType`), the boxes, the constructors with a field, the scalar stores whose
offsets fit and are aligned (the conditions of `ScalarSetChain`) and the nonpersistent
increments by at most `LEAN_RC_INC_MAX` before an application and, when `projections` holds, the
field projections with an object-represented destination and the releases `dec x 1 c false`
before an application, and the erased values and constructors without fields with an
object-represented destination and an index below `2 ^ 31`, and the partial applications
`let x := pap g ys`, and when `projections` holds the unboxes `let y := unbox x` of type `UInt8`,
`UInt16` or `UInt32` (`scalarUnbox?`), as steps (`steps`, the natural literals, boxes,
constructors, stores, increments, projections, releases, boxed scalars, partial applications and
unboxes after the last application in `pending`, except the unboxes right after an application or
such an unbox, which `steps` takes), and the `let`s of unboxed scalar literals
(`isScalarLiteral`), as the unboxes, then the body after the last application and the unboxes
and scalar literals right after it (`tail`). A
`cases` block whose arms read such steps without further blocks (with such blocks when `nested`
holds), one arm at least with an application or, when `projections` holds and an application
comes before the block or another arm applies a closure (`apply`, `natArithApply`), and the block
is not on the result of an application (as `applyCasesHead?` reads it), with a leading release
(`leadingReleases`, the steps of an arm that reads no other step), ends the
steps (`ClosureStep.branch`, with the block as `tail`), on the C `if` route
(`caseAlternativesUseSwitch` false) and, when an arm releases, on the C `switch` route. So does a
call `let y := g ys` of a function `g` among `callees` (`ClosureStep.call`, with the body after it
as `tail`). A `let y := g ys` of a function `g` whose `Source.canonical` name is among `contracts`
is a step (`ClosureStep.contractLet`) before the next one. When `natApplies` holds, a
`let n := Nat.sub ys` right before a closure application that consumes `n` once among its arguments
(`natApplication?`) is a step (`ClosureStep.natArithApply`), with the body after the application
next. -/
partial def closureApplications (projections : Bool) (callees : List Name) (code : Expr)
    (steps : Array ClosureStep := #[]) (tail : Expr := code) (pending : Array ClosureStep := #[])
    (nested : Bool := false) (contracts : List Name := []) (natApplies : Bool := false) :
    MetaM (Array ClosureStep × Expr) := do
  let head ← Body.kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.sset, #[_, objectId, wordIndex, offset, valueId, type, next, _]) =>
    let word ← mkAdd (← mkMul (mkNatLit 8) wordIndex) offset
    let fits ← mkLt word (mkConst ``UInt32.size)
    let aligned ← mkEq
      (← mkAppM ``HMod.hMod #[mkApp (mkConst ``Int.ofNat) (← mkAdd (mkNatLit 8) word),
        mkApp (mkConst ``ScalarSetRuntimeLayer.storeAlignment) type])
      (← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0, none])
    unless ← Body.kernelTrue (← mkDecide (mkAnd fits aligned)) do return (steps, tail)
    return ← closureApplications (nested := nested) (contracts := contracts)
      (natApplies := natApplies)
      projections callees next steps tail
      (pending.push (.scalarSet objectId valueId wordIndex offset type next))
  | (``Code.inc, #[_, objectId, count, check, persistent, next, _]) =>
    let .lit (.natVal value) ← Body.kernelWhnf count | return (steps, tail)
    unless value ≤ 0x10000 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do
      return (steps, tail)
    return ← closureApplications (nested := nested) (contracts := contracts)
      (natApplies := natApplies)
      projections callees next steps tail
      (pending.push (.increment objectId count check next))
  | (``Code.dec, _) =>
    unless projections do return (steps, tail)
    let some (step, next) ← releaseStep? head | return (steps, tail)
    return ← closureApplications (nested := nested) (contracts := contracts)
      (natApplies := natApplies)
      projections callees next steps tail
      (pending.push step)
  | (``Code.cases, #[_, cases]) =>
    let cases ← Body.kernelWhnf cases
    let #[_, typeName, resultType, discriminant, alternativesArray] := cases.getAppArgs
      | return (steps, tail)
    let alternatives ← mkAppM ``Array.toList #[alternativesArray]
    let switch ← Body.kernelTrue
      (mkApp (mkConst ``EmitC.SemanticBridge.caseAlternativesUseSwitch) alternatives)
    -- Whether the block is on the result of the application right before it, whose arms
    -- `applyCasesHead?` reads.
    let onResult ← match pending.isEmpty, steps.back? with
      | true, some (.apply declaration ..) => do
        let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
        match ← Body.decodeName (mkApp (mkConst ``FVarId.name) result),
            ← Body.decodeName (mkApp (mkConst ``FVarId.name) discriminant) with
        | some result, some name => pure (result == name)
        | _, _ => pure false
      | _, _ => pure false
    let mut arms := #[]
    for alternative in ← Body.listElements alternatives do
      let armCode ← mkAppM ``Alt.getCode #[alternative]
      let (armSteps, armTail) ← closureApplications (nested := nested) (contracts := contracts)
        (natApplies := natApplies)
        projections callees armCode
      if !nested && armSteps.any fun | .branch .. => true | _ => false then
        return (steps, tail)
      arms := arms.push (alternative, armCode, armSteps, armTail)
    -- The leading releases of the arms that read no step, after an application or when another
    -- arm applies a closure, after a `Nat.sub` let or not.
    let applies := arms.any (·.2.2.1.any fun | .apply .. | .natArithApply .. => true | _ => false)
    if projections && !onResult && (!steps.isEmpty || applies) then
      arms ← arms.mapM fun (alternative, armCode, armSteps, armTail) => do
        if !armSteps.isEmpty then return (alternative, armCode, armSteps, armTail)
        let (armSteps, armTail) ← leadingReleases armCode
        return (alternative, armCode, armSteps, armTail)
    if arms.all (·.2.2.1.isEmpty) then return (steps, tail)
    if switch && !arms.any (·.2.2.1.any fun | .decrement .. => true | _ => false) then
      return (steps, tail)
    return ((steps ++ pending).push
      (.branch typeName resultType discriminant alternatives arms), head)
  | _ => pure ()
  let (``Code.let, #[_, declaration, next]) := head.getAppFnArgs | return (steps, tail)
  let value ← Body.kernelWhnf
    (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)
  match value.getAppFnArgs with
  | (``LetValue.fvar, #[_, closure, arguments]) =>
    let argumentType := mkApp (mkConst ``Arg) (mkConst ``Purity.impure)
    let size :=
      (← Body.listElements (mkApp2 (mkConst ``Array.toList [0]) argumentType arguments)).size
    unless 0 < size && size ≤ EmitC.RuntimeHeaderClight.closureMaxArgs do
      return (steps, tail)
    closureApplications (nested := nested) (contracts := contracts)
      (natApplies := natApplies) projections callees next
      ((steps ++ pending).push (.apply declaration next closure arguments size)) next #[]
  | (``LetValue.lit, #[_, literalValue]) =>
    let literalValue ← Body.kernelWhnf literalValue
    let (``LitValue.nat, #[literal]) := literalValue.getAppFnArgs
      | unless ← Body.kernelTrue (mkApp (mkConst ``isScalarLiteral) literalValue) do
          return (steps, tail)
        let step := ClosureStep.scalarLiteral declaration next literalValue
        if pending.isEmpty && !steps.isEmpty then
          closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
            projections callees next (steps.push step) next #[]
        else
          closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
            projections callees next steps tail
            (pending.push step)
    let .lit (.natVal literal) ← Body.kernelWhnf literal | return (steps, tail)
    unless literal < UInt32.size do return (steps, tail)
    unless (← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
        (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration))) do
      return (steps, tail)
    closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
      projections callees next steps tail
      (pending.push (.natural declaration next (mkRawNatLit literal)))
  | (``LetValue.oproj, _) =>
    unless projections && (← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
        (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration))) do
      return (steps, tail)
    closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
      projections callees next steps tail
      (pending.push (.projection declaration next))
  | (``LetValue.box, #[_, sourceType, valueId, _]) =>
    closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
      projections callees next steps tail
      (pending.push (.box declaration next sourceType valueId))
  | (``LetValue.ctor, #[_, info, arguments, _]) =>
    let field (projection : Name) : MetaM Nat := do
      let .lit (.natVal value) ← Body.kernelWhnf (mkApp (mkConst projection) info) | return 0
      return value
    if (← field ``CtorInfo.size) + (← field ``CtorInfo.usize) + (← field ``CtorInfo.ssize) == 0 then
      unless (← field ``CtorInfo.cidx) < 2 ^ 31 && (← Body.kernelTrue
          (mkApp (mkConst ``EmitC.Direct.isObjectType)
            (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration))) do
        return (steps, tail)
      let zero (projection : Name) : MetaM Expr := do
        mkEq (mkApp (mkConst projection) info) (mkNatLit 0)
      let scalar ← mkDecideProof (mkAnd (← zero ``CtorInfo.size)
        (mkAnd (← zero ``CtorInfo.usize) (← zero ``CtorInfo.ssize)))
      let valueShape :=
        mkApp3 (mkConst ``EmitC.Clight1.BoxedScalarValue.constructor) info arguments scalar
      return ← closureApplications (nested := nested) (contracts := contracts)
        (natApplies := natApplies)
        projections callees next steps tail
        (pending.push
          (.boxedScalar declaration next (mkApp (mkConst ``CtorInfo.cidx) info) valueShape))
    closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
      projections callees next steps tail
      (pending.push (.constructor declaration next info arguments))
  | (``LetValue.erased, _) =>
    unless (← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
        (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration))) do
      return (steps, tail)
    closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
      projections callees next steps tail
      (pending.push (.boxedScalar declaration next (mkNatLit 0)
        (mkConst ``EmitC.Clight1.BoxedScalarValue.erased)))
  | (``LetValue.fap, #[_, function, values, _]) =>
    let some name ← Body.decodeName function | return (steps, tail)
    if natApplies && name == ``Nat.sub then
      let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      if let some (application, after, closure, arguments, size) ← natApplication? next result then
        return ← closureApplications (nested := nested) (contracts := contracts)
          (natApplies := natApplies) projections callees after
          ((steps ++ pending).push
            (.natArithApply declaration application after closure values arguments size))
          after #[]
    if contracts.contains (Source.canonical name) then
      return ← closureApplications (nested := nested) (contracts := contracts)
        (natApplies := natApplies) projections callees
        next steps tail (pending.push (.contractLet declaration next name))
    unless callees.contains name do return (steps, tail)
    return ((steps ++ pending).push (.call declaration next name), next)
  | (``LetValue.pap, #[_, function, _, _]) =>
    let some name ← Body.decodeName function | return (steps, tail)
    closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
      projections callees next steps tail
      (pending.push (.pap declaration next value name))
  | (``LetValue.unbox, #[_, valueId, _]) =>
    unless projections do return (steps, tail)
    let some scalar ← scalarUnbox?
        (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration)
      | return (steps, tail)
    let step := ClosureStep.unbox declaration next valueId scalar
    if pending.isEmpty && !steps.isEmpty then
      closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
        projections callees next (steps.push step) next #[]
    else
      closureApplications (nested := nested) (contracts := contracts) (natApplies := natApplies)
        projections callees next steps tail (pending.push step)
  | _ => return (steps, tail)

/-- Whether `closureApplications` reads an `unbox` at the impure type `type` (`scalarUnbox?`):
`UInt8`, `UInt16` or `UInt32`. -/
def scalarUnboxType (type : Expr) : Bool :=
  match EmitC.Direct.ofImpureType? type with
  | some .uint8 | some .uint16 | some .uint32 => true
  | _ => false

/-- The body `code` after the unboxes, when `projections` holds, and the unboxed scalar literals
at its head that `closureApplications` reads right after an application. -/
def afterScalarLets (projections : Bool) : Code .impure → Code .impure
  | .let declaration next =>
    match declaration.value with
    | .unbox .. =>
      if projections && scalarUnboxType declaration.type then afterScalarLets projections next
      else .let declaration next
    | .lit literal =>
      if isScalarLiteral literal then afterScalarLets projections next else .let declaration next
    | _ => .let declaration next
  | code => code

/-- Whether the body `next` after a `let r := …` starts with a closure application
`let z := g xs` at `1 ≤ n ≤ closureMaxArgs` arguments whose closure is not `r` and whose
arguments name `r` exactly once, the application that `natApplication?` reads after a `Nat.sub`
let. -/
def natSubApplied (result : FVarId) : Code .impure → Bool
  | .let application _ =>
    match application.value with
    | .fvar closure arguments =>
      closure != result && 0 < arguments.size &&
        arguments.size ≤ EmitC.RuntimeHeaderClight.closureMaxArgs &&
        (arguments.filter (· == .fvar result)).size == 1
    | _ => false
  | _ => false

/-- Whether every path of the body `code` after a `let r := Nat.sub a b` ends at a closure
application that consumes `r` (`natSubApplied`) after field projections with an
object-represented destination, nonpersistent increments by at most `LEAN_RC_INC_MAX`, releases
`dec x 1 c false k` (`k` none or a field count below `2 ^ 32`) and `cases` blocks, the code that
`ClosureBigCasesReadyOn` certifies. -/
partial def bigApplied (result : FVarId) : Code .impure → Bool
  | code@(.let declaration next) =>
    natSubApplied result code ||
      match declaration.value with
      | .oproj .. => EmitC.Direct.isObjectType declaration.type && bigApplied result next
      | _ => false
  | .inc _ count _ persistent next _ => count ≤ 0x10000 && !persistent && bigApplied result next
  | .dec _ count _ persistent objects next _ =>
    count == 1 && !persistent && objects.all (· < 2 ^ 32) && bigApplied result next
  | .cases ⟨_, _, _, alternatives⟩ =>
    alternatives.all fun alternative => bigApplied result alternative.getCode
  | _ => false

/-- The body of an impure LCNF body after the head `let`s that `closureApplications` reads, when
they include a closure application: the applications at `1 ≤ n ≤ closureMaxArgs` arguments and the
natural literals below `UInt32.size` with an object-represented destination, the boxes, the
constructors with a field, the scalar stores whose offsets fit and are aligned and the
nonpersistent increments by at most `LEAN_RC_INC_MAX` before an application and, when
`projections` holds, the field projections with an object-represented destination and the
releases `dec x 1 c false o` with no object count `o` or one below `2 ^ 32` before an application,
and the erased values and constructors without fields with an object-represented destination and
an index below `2 ^ 31` and the partial applications, and when `projections` holds the unboxes of
type `UInt8`, `UInt16` or `UInt32`, and the unboxed scalar literals, the unboxes and literals
right after an application included (`afterScalarLets`); `none` when the body does not start
with such `let`s, stores, increments and releases and an application. A `cases` block with an arm
that starts so gives the block with each such arm replaced by its body after them, on the C `if`
route and, when `projections` holds and no arm starts so at `projections := false` (each such arm
has a release, projection or unboxing in its head), on the C `switch` route. When `natApplies`
holds, it reads a `let r := Nat.sub a b` right before a closure application that names `r` once
(`natSubApplied`), the step `ClosureStep.natArithApply` of `closureApplications`, or one whose
result the body after it holds up to the closure applications that consume it (`bigApplied`).
When `contracts` holds, it reads the calls of comparisons of the contract registry
(`CallResultType.contractNames`), as in an arm of a block that compares before it subtracts. -/
partial def closureTailWith? (projections natApplies contracts : Bool) :
    Code .impure → Option (Code .impure)
  | .let declaration next =>
    match declaration.value with
    | .fvar _ arguments =>
      if 0 < arguments.size && arguments.size ≤ EmitC.RuntimeHeaderClight.closureMaxArgs then
        some ((closureTailWith? projections natApplies contracts next).getD (afterScalarLets projections next))
      else none
    | .lit (.nat literal) =>
      if literal < UInt32.size && EmitC.Direct.isObjectType declaration.type then
        closureTailWith? projections natApplies contracts next
      else none
    | .lit literal => if isScalarLiteral literal then closureTailWith? projections natApplies contracts next else none
    | .box _ _ _ => closureTailWith? projections natApplies contracts next
    | .ctor info .. =>
      if info.size == 0 && info.usize == 0 && info.ssize == 0 then
        if info.cidx < 2 ^ 31 && EmitC.Direct.isObjectType declaration.type then
          closureTailWith? projections natApplies contracts next
        else none
      else closureTailWith? projections natApplies contracts next
    | .erased =>
      if EmitC.Direct.isObjectType declaration.type then closureTailWith? projections natApplies contracts next else none
    | .oproj .. =>
      if projections && EmitC.Direct.isObjectType declaration.type then
        closureTailWith? projections natApplies contracts next
      else none
    | .pap .. => closureTailWith? projections natApplies contracts next
    | .fap name arguments =>
      if natApplies && name == ``Nat.sub && arguments.size == 2 &&
          (natSubApplied declaration.fvarId next || bigApplied declaration.fvarId next) then
        closureTailWith? projections natApplies contracts next
      else if contracts && Source.canonical name ∈ CallResultType.contractNames then
        closureTailWith? projections natApplies contracts next
      else none
    | .unbox .. =>
      if projections && scalarUnboxType declaration.type then closureTailWith? projections natApplies contracts next
      else none
    | _ => none
  | .sset _ wordIndex offset _ type next _ =>
    if 8 * wordIndex + offset < UInt32.size &&
        Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type == 0 then
      closureTailWith? projections natApplies contracts next
    else none
  | .inc _ count _ persistent next _ =>
    if count ≤ 0x10000 && !persistent then closureTailWith? projections natApplies contracts next else none
  | .dec _ count _ persistent objects next _ =>
    if projections && count == 1 && !persistent && (objects.all fun known => known < 2 ^ 32) then
      closureTailWith? projections natApplies contracts next
    else none
  | .cases ⟨typeName, resultType, discriminant, alternatives⟩ =>
    if EmitC.SemanticBridge.caseAlternativesUseSwitch alternatives.toList &&
        !(projections &&
          alternatives.all fun alternative => (closureTailWith? false natApplies contracts alternative.getCode).isNone) then
      none
    else
      let arms := alternatives.map fun alternative => closureTailWith? projections natApplies contracts alternative.getCode
      if arms.all Option.isNone then none else
        some (.cases ⟨typeName, resultType, discriminant,
          (alternatives.zip arms).map fun (alternative, arm) =>
            alternative.updateCode (arm.getD alternative.getCode)⟩)
  | _ => none

/-- `closureTailWith?` without the `Nat.sub` lets (`natApplies` unset). -/
def closureTail? (projections : Bool) (code : Code .impure) : Option (Code .impure) :=
  closureTailWith? projections false false code

/-- The body after the head `let`s of `closureTailWith? projections natApplies contracts`, or
`code` when it has none. -/
def closureTail (code : Code .impure) (projections : Bool) (natApplies contracts : Bool := false) :
    Code .impure :=
  (closureTailWith? projections natApplies contracts code).getD code

/-- Whether the impure body `code` starts with nonpersistent increments `inc x n c false` with
`n ≤ LEAN_RC_INC_MAX` and then a closure application `let y := f y₁ … yₙ` at
`1 ≤ n ≤ closureMaxArgs` arguments whose result is the discriminant of the `cases` block right
after it, a head that `BodyProfile.closureApplication` does not read. -/
def appliesCases : Code .impure → Bool
  | .inc _ count _ persistent next _ => count ≤ 0x10000 && !persistent && appliesCases next
  | .let declaration (.cases cases) =>
    (match declaration.value with
      | .fvar _ arguments =>
        0 < arguments.size && arguments.size ≤ EmitC.RuntimeHeaderClight.closureMaxArgs
      | _ => false) && cases.discr == declaration.fvarId
  | _ => false

/-- Whether the impure body `code` starts with closure applications after the head `let`s of
`closureTail? true` and partially applies a function (`let x := pap g ys`) among its `let`s, before
or after a closure application, or is one `cases` block with an arm of that kind, at any depth. The
counted route takes a member with such a body as a pap callee (`certifyClosure`), whose partial
applications are certified at its own input. -/
partial def papsApply : Code .impure → Bool
  | .cases cases => cases.alts.any fun alternative => papsApply alternative.getCode
  | code => (closureTail? true code).isSome && paps code
where
  /-- Whether a `pap` comes among the `let`s, increments, releases and scalar stores of `code`. -/
  paps : Code .impure → Bool
    | .let declaration next => declaration.value matches .pap .. || paps next
    | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .sset _ _ _ _ _ next _ => paps next
    | _ => false

/-- Whether the closure route may take the impure body `code` at the inline-closure header
(`Context.header`): it starts with closure applications after the head `let`s of
`closureTail? true`, and it projects or unboxes an object (`Module.projects`) or starts with a
`cases` on the result of a closure application (`appliesCases`), whose facts
`BodyProfile.closureApplication` lacks. -/
def takesClosure (code : Code .impure) : Bool :=
  (closureTail? true code).isSome && (Module.projects code || appliesCases code)

/-- Whether the closure route may take the impure body `code` at the inline-closure header
(`Context.header`) after the other routes of that header: it starts with closure applications
after the head `let`s of `closureTail? true`, and either that head has a release, projection or
unboxing before an application, which `closureTail? false` does not read, or the body has a
non-persistent increment or decrement anywhere (`Module.persistentCounts` fails), such as a
release in an arm of a `cases` block beside an arm that applies a closure. The counted route reads
both only at that header. -/
def releasesClosure (code : Code .impure) (natApplies : Bool := false) : Bool :=
  (closureTailWith? true natApplies false code).isSome &&
    ((closureTailWith? false natApplies false code).isNone || !Module.persistentCounts code)

/-- Whether the closure route may take the impure body `code` at the inline-closure header for the
call of another definition of `evaluation`: `code` starts with a full application `let y := g ys`
of a definition `g` whose body `takes` takes (`takesClosure` by default), which the route
certifies at that header with the call node (`ClosureStep.call`). -/
def takesClosureCall (evaluation : Evaluation) (code : Code .impure)
    (takes : Code .impure → Bool := takesClosure) : Bool :=
  match code with
  | .let declaration _ =>
    match declaration.value with
    | .fap name _ =>
      match evaluation.definitions.find? (·.declaration.name == name) with
      | some definition =>
        match definition.declaration.value with
        | .code code => takes code
        | .extern _ => false
      | none => false
    | _ => false
  | _ => false

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (the certificate and its
implicit arguments, program, runtime, projection identifiers, module, primitives, function map and
callee) of the closure application `declaration` with the body `next` after it, of the closure
`closure` to the `size` arguments `arguments`, from the proof `nextReady` of `next`: the
constructor `ClosureBodyReadyOn.apply` at the fixed arity `size`, whose header is
`EndToEnd.lp64ApplicationHeader`, the value, size and type equations by `rfl`, the arity bound by
`decide`, the argument types by `CallArgumentTypes.of_check`, and the erased arguments by
`EndToEnd.lp64BoxHeader`, all of which the kernel checks. At the inline-closure header, whose build
`built?` proves, the header is `EndToEnd.inlineApplicationHeader` and the erased arguments are
boxed by the `lean_box` of that header
(`InlineRuntimeHeaderClight.boxCertificate_of_build`). -/
def applicationReady (parameters : Array Expr) (declaration next closure arguments : Expr)
    (size : Nat) (nextReady : Expr) (built? : Option Expr) : TermElabM Expr := do
  let sizeE := mkNatLit size
  let arityE := mkApp3 (mkConst ``EmitC.ClosureApplicationHeaderClight.FixedArity.mk) sizeE
    (← mkDecideProof (← mkLt (mkNatLit 0) sizeE))
    (← mkDecideProof (← mkLe sizeE (mkConst ``EmitC.RuntimeHeaderClight.closureMaxArgs)))
  let constructor := mkConst ``ClosureBodyReadyOn.apply
  let type ← Meta.instantiateForall (← inferType constructor)
    (parameters ++ #[declaration, next, closure, arguments, arityE])
  let reflOf (equation : Expr) : MetaM Expr := do
    let some (sort, _, right) := equation.eq?
      | throwError "counted: unexpected premise {equation} of ClosureBodyReadyOn.apply"
    return mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right
  let .forallE _ headerType type _ := type
    | throwError "counted: unexpected ClosureBodyReadyOn.apply"
  let header := mkApp2 (mkConst ``Classical.choice [← getLevel headerType]) headerType
    (← match built? with
      | none => pure (mkApp (mkConst ``EndToEnd.lp64ApplicationHeader) arityE)
      | some built => mkAppM ``EndToEnd.inlineApplicationHeader #[built, arityE])
  let .forallE _ valueType type _ := type.instantiate1 header
    | throwError "counted: unexpected ClosureBodyReadyOn.apply"
  let value ← reflOf valueType
  let .forallE _ sizeType type _ := type.instantiate1 value
    | throwError "counted: unexpected ClosureBodyReadyOn.apply"
  let sizeEq ← reflOf sizeType
  let .forallE _ objectType type _ := type.instantiate1 sizeEq
    | throwError "counted: unexpected ClosureBodyReadyOn.apply"
  let object ← reflOf objectType
  let .forallE _ boundedType type _ := type.instantiate1 object
    | throwError "counted: unexpected ClosureBodyReadyOn.apply"
  let bounded ← mkDecideProof boundedType
  let .forallE _ typesType type _ := type.instantiate1 bounded
    | throwError "counted: unexpected ClosureBodyReadyOn.apply"
  let #[directContext, argumentList, types] := typesType.getAppArgs
    | throwError "counted: unexpected premise {typesType} of ClosureBodyReadyOn.apply"
  let argumentTypes := mkApp4 (mkConst ``CallArgumentTypes.of_check) directContext argumentList
    types (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  let .forallE _ erasedPremise@(.forallE erasedName erasedType _ _) _ _ :=
      type.instantiate1 argumentTypes
    | throwError "counted: unexpected ClosureBodyReadyOn.apply"
  let erasedBox ← match built? with
    | none => pure (Expr.lam erasedName erasedType (mkConst ``EndToEnd.lp64BoxHeader) .default)
    | some built => do
      let builtT ← Term.exprToSyntax built
      let box ← Term.elabTermEnsuringType
        (← `(fun _ =>
          CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
            $builtT))
        erasedPremise
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars box
  return mkAppN constructor (parameters ++
    #[declaration, next, closure, arguments, arityE, header, value, sizeEq, object, bounded,
      argumentTypes, erasedBox, nextReady])

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the `let` `declaration` of the natural literal `literal` with the body `next` after it, from the
proof `nextReady` of `next`, for the primitives of the arities `globals`: the constructor
`ClosureBodyReadyOn.natural`, whose header is `EndToEnd.lp64LiteralHeader`, the literal steps
`prims_withPartialApply_literalRefinement globals`, the value and type equations by `rfl` and the
range by `decide`, all of which the kernel checks. At the inline-closure header, whose build
`built?` proves, the header is `InlineRuntimeHeaderClight.literalCertificate_of_build`. -/
def naturalReady (parameters : Array Expr) (globals declaration next literal nextReady : Expr)
    (built? : Option Expr) : MetaM Expr := do
  let constructor := mkConst ``ClosureBodyReadyOn.natural
  let type ← Meta.instantiateForall (← inferType constructor)
    (parameters ++ #[declaration, next, literal])
  let reflOf (equation : Expr) : MetaM Expr := do
    let some (sort, _, right) := equation.eq?
      | throwError "counted: unexpected premise {equation} of ClosureBodyReadyOn.natural"
    return mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right
  let .forallE _ headerType type _ := type
    | throwError "counted: unexpected ClosureBodyReadyOn.natural"
  let header := mkApp2 (mkConst ``Classical.choice [← getLevel headerType]) headerType
    (← match built? with
      | none => pure (mkConst ``EndToEnd.lp64LiteralHeader)
      | some built => do
        let some (_, _, right) := (← instantiateMVars (← inferType built)).eq?
          | throwError "counted: unexpected build {built} of the inline-closure header"
        let header := right.appArg!
        pure (mkAppN
          (mkConst ``EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build)
          #[mkConst ``EmitC.LP64ClightContext.context, mkApp (mkConst ``List.nil [0])
            (mkConst ``String), header, built]))
  let .forallE _ _ type _ := type.instantiate1 header
    | throwError "counted: unexpected ClosureBodyReadyOn.natural"
  let refinement := mkApp (mkConst ``prims_withPartialApply_literalRefinement) globals
  let .forallE _ valueType type _ := type.instantiate1 refinement
    | throwError "counted: unexpected ClosureBodyReadyOn.natural"
  let value ← reflOf valueType
  let .forallE _ rangeType type _ := type.instantiate1 value
    | throwError "counted: unexpected ClosureBodyReadyOn.natural"
  let range ← mkDecideProof rangeType
  let .forallE _ objectType _ _ := type.instantiate1 range
    | throwError "counted: unexpected ClosureBodyReadyOn.natural"
  let object ← reflOf objectType
  return mkAppN constructor (parameters ++
    #[declaration, next, literal, header, refinement, value, range, object, nextReady])

/-- The proof of the `ClosureBodyReady` constructor `constructor` at the parameters `parameters`
(as for `applicationReady`), its implicit arguments `arguments` and the proof `nextReady` of the
body after the `let`: its premises are the elaborations of `terms`, in order, then the proofs that
`closing` builds from the remaining premise types, in order. -/
def letReady (constructor : Name) (parameters arguments : Array Expr) (terms : Array Term)
    (closing : Array (Expr → MetaM Expr)) (nextReady : Expr) : TermElabM Expr := do
  let constructorE := mkConst constructor
  let mut type ← Meta.instantiateForall (← inferType constructorE) (parameters ++ arguments)
  let mut premises := #[]
  for term in terms do
    let .forallE _ premiseType rest _ := type | throwError "counted: unexpected {constructor}"
    let premise ← Term.elabTermEnsuringType term premiseType
    Term.synthesizeSyntheticMVarsNoPostponing
    let premise ← instantiateMVars premise
    premises := premises.push premise
    type := rest.instantiate1 premise
  for close in closing do
    let .forallE _ premiseType rest _ := type | throwError "counted: unexpected {constructor}"
    let premise ← close premiseType
    premises := premises.push premise
    type := rest.instantiate1 premise
  return mkAppN constructorE (parameters ++ arguments ++ premises ++ #[nextReady])

/-- The proof of an equation `b = true` of a Boolean check `b` that the kernel reduces to `true`;
it throws, naming the check `name`, otherwise. -/
def kernelTrueEq (name : String) (equation : Expr) : MetaM Expr := do
  let some (_, check, _) := equation.eq? | throwError "counted: {name} is not an equation"
  unless ← Body.kernelTrue check do
    throwError "counted: a call fails {name}"
  mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) equation

/-- `Eq.refl` of the right side of the equation `equation`. -/
def reflOfEquation (equation : Expr) : MetaM Expr := do
  let some (sort, _, right) := equation.eq?
    | throwError "counted: unexpected premise {equation}, not an equation"
  return mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the `let` `declaration` of a value that lowers to `lean_box(index)`, by the proof `valueShape` of
`Clight1.BoxedScalarValue index`, with the body `next` after it, from the proof `nextReady` of
`next`, for the primitives of the arities `globals`: the constructor
`ClosureBodyReadyOn.boxedScalar` at the header of `lean_box` of `EndToEnd.lp64BoxHeader`, the
literal steps `prims_withPartialApply_literalRefinement globals`, the index bound by `decide` and
the type equation by `rfl`, all of which the kernel checks. At the inline-closure header, whose
build `built?` proves, the header of `lean_box` is
`InlineRuntimeHeaderClight.boxCertificate_of_build`. -/
def boxedScalarReady (parameters : Array Expr)
    (globals declaration next index valueShape nextReady : Expr) (built? : Option Expr) :
    TermElabM Expr := do
  let refinement := mkApp (mkConst ``prims_withPartialApply_literalRefinement) globals
  let given (value : Expr) : Expr → MetaM Expr := fun _ => pure value
  let rest : Array (Expr → MetaM Expr) :=
    #[given refinement, given valueShape, mkDecideProof, reflOfEquation]
  match built? with
  | none =>
    letReady ``ClosureBodyReadyOn.boxedScalar parameters #[declaration, next, index] #[]
      (#[given (mkConst ``EndToEnd.lp64BoxHeader)] ++ rest) nextReady
  | some built =>
    letReady ``ClosureBodyReadyOn.boxedScalar parameters #[declaration, next, index]
      #[← `(CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
        $(← Term.exprToSyntax built))] rest nextReady

/-- The data runtime layers of `EndToEnd.dispatcher` of the program `program` lifted across
`ClosureApplicationRuntimeLayer.Call`, as in `BodyProfile.closureApplication`; at the inline-closure
header (`header`), the data runtime layers over `EndToEnd.dispatcherBase` at the generated-main
projection identifiers lifted across it, as in `BodyProfile.closureHeader`; at the runtime
`runtime?` of the contract route (`Closing.Input.headerClosureContractRuntime`), those layers
lifted across the contract layer and across it, as in `Closing.Input.headerClosureContractProfile`.
-/
def closureDataIncludes (program : Term) (header : Bool) (runtime? : Option Expr := none) :
    TermElabM Term := do
  if let some runtime := runtime? then
    if runtime.isAppOf ``CertiLean.EndToEnd.Closing.Input.headerClosureContractRuntime then
      return ← `((show CertiLean.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes
          $(← Term.exprToSyntax runtime) $program
          Concrete.Program.GeneratedMainInlineHeader.identifiers.projection from
        ((CertiLean.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataRuntime
          _ _ _).lift _).lift _))
    if (runtime.find? (·.isConstOf ``CertiLean.Tactic.Header.NatArithRun.extend)).isSome then
      return ← `((show CertiLean.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes
          $(← Term.exprToSyntax runtime) $program
          Concrete.Program.GeneratedMainInlineHeader.identifiers.projection from
        (((CertiLean.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataRuntime
          _ _ _).lift _).lift _).lift _))
  if header then
    `((CertiLean.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataRuntime
        CertiLean.EndToEnd.dispatcherBase $program
        Concrete.Program.GeneratedMainInlineHeader.identifiers.projection).lift
      (CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.Call $program
        (CertiLean.CompCert.V318.Concrete.Runtime.DataRuntime
          CertiLean.EndToEnd.dispatcherBase $program
          Concrete.Program.GeneratedMainInlineHeader.identifiers.projection)))
  else
    `((CertiLean.EndToEnd.dataRuntimeIncludes_dispatcher $program).lift
      (CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.Call $program
        (CertiLean.EndToEnd.dispatcher $program)))

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the box `let` `declaration` of the variable `valueId` of type `sourceType` with the body `next`
after it, from the proof `nextReady` of `next`, in the program `program`: the constructor
`ClosureBodyReadyOn.box` at the premises of `BodyProfile.closureApplication`, the specialized-boxing
layer of `EndToEnd.dataRuntimeIncludes_dispatcher` lifted across
`ClosureApplicationRuntimeLayer.Call`, the helper headers of the LP64 header
(`Clight1.ScalarBoxingHeader.boxCertificate_of_build`), the concrete box and unbox steps, and the
byte order and value equations by `rfl`, all of which the kernel checks. At the inline-closure
header, whose build `built?` proves, the layer is that of `closureDataIncludes` at the header and
the helper headers are `InlineRuntimeHeaderClight.scalarBoxCertificate_of_build`. -/
def boxReady (parameters : Array Expr)
    (program declaration next sourceType valueId nextReady : Expr) (built? : Option Expr) :
    TermElabM Expr := do
  let includes ← closureDataIncludes (← Term.exprToSyntax program) built?.isSome parameters[9]?
  let helpers ← match built? with
    | none =>
      `(fun type => Classical.choice
        (CertiLean.EmitC.Clight1.ScalarBoxingHeader.boxCertificate_of_build _ _ _ type
          CertiLean.EndToEnd.Config.lp64Facts.header_eq))
    | some built =>
      `(fun type => Classical.choice
        (CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build
          _ _ _ type $(← Term.exprToSyntax built)))
  letReady ``ClosureBodyReadyOn.box parameters #[declaration, next, sourceType, valueId]
    #[← `(($includes).scalarBoxing), helpers,
      ← `(⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩)]
    #[reflOfEquation, reflOfEquation] nextReady

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the `let` `declaration` of the constructor `info` with a field, at the arguments `arguments`, with
the body `next` after it, from the proof `nextReady` of `next`, in the program `program`: the
constructor `ClosureBodyReadyOn.constructor` at the premises of `BodyProfile.closureApplication`,
the constructor layer of `EndToEnd.dataRuntimeIncludes_dispatcher` lifted across
`ClosureApplicationRuntimeLayer.Call` and the header of `lean_ctor_set`
(`EndToEnd.lp64ObjectSetHeader`), the value equation by `rfl` and the field condition by `decide`,
all of which the kernel checks. At the inline-closure header, whose build `built?` proves, the
layer is that of `closureDataIncludes` at the header and the header of `lean_ctor_set` is that of
`InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build`. -/
def constructorReady (parameters : Array Expr)
    (program declaration next info arguments nextReady : Expr) (built? : Option Expr) :
    TermElabM Expr := do
  let includes ← closureDataIncludes (← Term.exprToSyntax program) built?.isSome parameters[9]?
  let setter ← match built? with
    | none => `(Classical.choice CertiLean.EndToEnd.lp64ObjectSetHeader)
    | some built =>
      `(Classical.choice
        ((EmitC.GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build
          _ _ _ $(← Term.exprToSyntax built)).elim fun ids initialization =>
            ⟨{ ids, initialization }⟩))
  letReady ``ClosureBodyReadyOn.constructor parameters #[declaration, next, info, arguments]
    #[← `(($includes).constructor), setter]
    #[reflOfEquation, mkDecideProof] nextReady

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the scalar store `sset objectId[wordIndex, offset] : type := valueId` with the body `next` after
it, from the proof `nextReady` of `next`, in the program `program`: the constructor
`ClosureBodyReadyOn.scalarSet` at the premises of `BodyProfile.closureApplication`, the
scalar-setter layer of `EndToEnd.dataRuntimeIncludes_dispatcher` lifted across
`ClosureApplicationRuntimeLayer.Call`, the external setter routes of the LP64 header
(`ScalarSetters.ofBuild`), the byte order equation by `rfl` and the offset bound and the alignment
by `decide`, all of which the kernel checks. At the inline-closure header, whose build `built?`
proves, the layer is that of `closureDataIncludes` at the header and the setter routes are those of
`ScalarSetters.ofInlineBuild`. -/
def scalarSetReady (parameters : Array Expr)
    (program objectId valueId wordIndex offset type next nextReady : Expr) (built? : Option Expr) :
    TermElabM Expr := do
  let includes ← closureDataIncludes (← Term.exprToSyntax program) built?.isSome parameters[9]?
  let setters ← match built? with
    | none =>
      `(CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters.ofBuild
        CertiLean.EndToEnd.Config.lp64Facts.header_eq)
    | some built =>
      `(CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters.ofInlineBuild
        $(← Term.exprToSyntax built))
  letReady ``ClosureBodyReadyOn.scalarSet parameters
    #[objectId, valueId, wordIndex, offset, type, next]
    #[← `(($includes).scalarSet), setters]
    #[reflOfEquation, mkDecideProof, mkDecideProof] nextReady

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the nonpersistent increment `inc x n c false` (`objectId`, `count`, `check`) with the body `next`
after it, from the proof `nextReady` of `next`, in the program `program`: the constructor
`ClosureBodyReadyOn.increment` at the reference-count layer of
`EndToEnd.dataRuntimeIncludes_dispatcher` lifted across `ClosureApplicationRuntimeLayer.Call`,
the increment declarations of the LP64 header (`EndToEnd.lp64OwnershipHeader`) and the bound
`n ≤ LEAN_RC_INC_MAX` by `decide`, all of which the kernel checks. At the inline-closure header,
whose build `built?` proves, the layer is that of `closureDataIncludes` at the header and the
increment declarations are those of `EndToEnd.inlineOwnershipHeader`. -/
def incrementReady (parameters : Array Expr) (program objectId count check next nextReady : Expr)
    (built? : Option Expr) : TermElabM Expr := do
  let includes ← closureDataIncludes (← Term.exprToSyntax program) built?.isSome parameters[9]?
  let header ← match built? with
    | none => `(Classical.choice CertiLean.EndToEnd.lp64OwnershipHeader)
    | some built =>
      `(Classical.choice (CertiLean.EndToEnd.inlineOwnershipHeader $(← Term.exprToSyntax built)))
  letReady ``ClosureBodyReadyOn.increment parameters #[objectId, count, check, next]
    #[← `(($includes).refCount), header]
    #[mkDecideProof] nextReady

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the field projection `declaration` with the body `next` after it, from the proof `nextReady` of
`next`, at the inline-closure header of the certificate `certificate`, whose build `built` proves:
the constructor `ClosureBodyReadyOn.projection` at the generated-main projection identifiers, the
transparent helpers of the header in the program
(`EmittedProgram.Certificate.ofProgram certificate [] built`), and the composite, value and type
equations by `rfl`, all of which the kernel checks. -/
def projectionReady (parameters : Array Expr)
    (certificate built declaration next nextReady : Expr) : TermElabM Expr := do
  let value := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration
  let (``LetValue.oproj, #[_, index, objectId, _]) := (← Body.kernelWhnf value).getAppFnArgs
    | throwError "counted: the value of {declaration} is not a projection"
  letReady ``ClosureBodyReadyOn.projection parameters #[declaration, next, index, objectId]
    #[← `(rfl),
      ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
        $(← Term.exprToSyntax certificate) [] $(← Term.exprToSyntax built))]
    #[reflOfEquation, reflOfEquation, reflOfEquation] nextReady

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the `let y := unbox x` `declaration` (`valueId` is `x`) with the body `next` after it, from the
proof `nextReady` of `next`, at the inline-closure header of the certificate `certificate`, whose
build `built` proves, by the proof `scalar` of `ScalarUnbox` of its type (`scalarUnbox?`): the
constructor `ClosureBodyReadyOn.unbox` at the generated-main projection identifiers, the transparent
helpers of the header in the program (`EmittedProgram.Certificate.ofProgram certificate [] built`),
the concrete box and unbox steps, and the value and type equations by `rfl`, all of which the
kernel checks. -/
def unboxReady (parameters : Array Expr)
    (certificate built declaration next valueId scalar nextReady : Expr) : TermElabM Expr := do
  let #[type, surface, destinationClightType] := (← inferType scalar).getAppArgs
    | throwError "counted: unexpected proof {scalar} of ScalarUnbox"
  letReady ``ClosureBodyReadyOn.unbox parameters
    #[declaration, next, valueId, type, surface, destinationClightType]
    #[← `(rfl),
      ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
        $(← Term.exprToSyntax certificate) [] $(← Term.exprToSyntax built)),
      ← `(⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩)]
    #[fun _ => pure scalar, reflOfEquation, reflOfEquation] nextReady

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`) of
the `let` `declaration` of the unboxed scalar literal `literal` with the body `next` after it, from
the proof `nextReady` of `next`, for the primitives of the arities `globals`: the constructor
`ClosureBodyReadyOn.scalarLiteral` at the literal steps
`prims_withPartialApply_literalRefinement globals`, the value equation by `rfl` and the literal
class by `isScalarLiteral_sound` of `rfl`, all of which the kernel checks. -/
def scalarLiteralReady (parameters : Array Expr)
    (globals declaration next literal nextReady : Expr) : TermElabM Expr := do
  let given (value : Expr) : Expr → MetaM Expr := fun _ => pure value
  letReady ``ClosureBodyReadyOn.scalarLiteral parameters #[declaration, next, literal] #[]
    #[given (mkApp (mkConst ``prims_withPartialApply_literalRefinement) globals), reflOfEquation,
      given (mkApp2 (mkConst ``isScalarLiteral_sound) literal
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))]
    nextReady

/-- A proof of `element ∈ list` (`List.Mem`, by its constructors) when the kernel reduces `list`
to a list whose element of the name of the local `element` it finds; `none` otherwise. -/
partial def memberProof (element list : Expr) : MetaM (Option Expr) := do
  let fvarIdType := mkConst ``FVarId
  let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) element) | return none
  let rec go (list : Expr) : MetaM (Option Expr) := do
    let (``List.cons, #[_, head, tail]) := (← Body.kernelWhnf list).getAppFnArgs | return none
    if (← Body.decodeName (mkApp (mkConst ``FVarId.name) head)) == some name then
      return some (mkApp3 (mkConst ``List.Mem.head [0]) fvarIdType element tail)
    let some rest ← go tail | return none
    return some (mkApp5 (mkConst ``List.Mem.tail [0]) fvarIdType element head tail rest)
  go list

/-- The proof of the premise `x ∈ owned ∨ x ∈ borrowed` (`premise`) of a step of
`ClosureOwnedBodyReady` on the local `objectId`, by `memberProof`. -/
def sourceProof (objectId owned borrowed premise : Expr) : MetaM Expr := do
  let (``Or, #[left, right]) := premise.getAppFnArgs
    | throwError "counted: unexpected premise {premise}"
  if let some proof ← memberProof objectId owned then
    return mkApp3 (mkConst ``Or.inl) left right proof
  if let some proof ← memberProof objectId borrowed then
    return mkApp3 (mkConst ``Or.inr) left right proof
  throwError "counted: the local {objectId} is neither owned nor borrowed"

/-- Whether the step `step` releases: a release, or a `cases` block with an arm with a step that
releases. A `Nat.sub` let in front of a closure application (`ClosureStep.natArithApply`) counts as
one too: only the owned head (`ClosureOwnedBodyReady.natArithApply`) reads it. -/
partial def ClosureStep.releases : ClosureStep → Bool
  | .decrement .. | .natArithApply .. => true
  | .branch _ _ _ _ arms => arms.any fun arm => arm.2.2.1.any ClosureStep.releases
  | _ => false

/-- The steps of `steps` up to the last one that releases (`ClosureStep.releases`), which
`ClosureOwnedBodyReady` reads; empty when no step releases. -/
def ownedPrefix (steps : Array ClosureStep) : Array ClosureStep := Id.run do
  let mut size := 0
  for index in [:steps.size] do
    if steps[index]?.any ClosureStep.releases then size := index + 1
  return steps.extract 0 size

/-- The steps `steps` where the arms of a final `cases` block (`ClosureStep.branch`) that read no
step read their leading releases (`leadingReleases`) instead, with the body after them as the
arm's body: an arm that only releases and returns is then part of the owned head (`ownedPrefix`).
The steps of the other arms are read the same way, for the arms of their own final `cases`
block. -/
partial def armReleases (steps : Array ClosureStep) : MetaM (Array ClosureStep) := do
  let some (.branch typeName resultType discriminant alternatives arms) := steps.back?
    | return steps
  let arms ← arms.mapM fun (alternative, armCode, armSteps, armTail) => do
    unless armSteps.isEmpty do
      return (alternative, armCode, ← armReleases armSteps, armTail)
    let (releases, rest) ← leadingReleases armCode
    return (alternative, armCode, releases, rest)
  return steps.pop.push (.branch typeName resultType discriminant alternatives arms)

/-- Whether the owned head `head` (`ownedPrefix`) applies a closure, itself (also after a `Nat.sub`
let, `ClosureStep.natArithApply`) or in the owned head of an arm of its final `cases` block. -/
partial def headApplies (head : Array ClosureStep) : Bool :=
  head.any fun
    | .apply .. | .natArithApply .. => true
    | .branch _ _ _ _ arms => arms.any fun arm => headApplies (ownedPrefix arm.2.2.1)
    | _ => false

/-- Whether the owned head `head` (`ownedPrefix`) has a `Nat.sub` let in front of a closure
application (`ClosureStep.natArithApply`), itself or in the owned head of an arm of its final
`cases` block: its applications then ask the premise `ApplicationsKeepReadyBig` (`withKeeps`). -/
partial def headNatApplies (head : Array ClosureStep) : Bool :=
  head.any fun
    | .natArithApply .. => true
    | .branch _ _ _ _ arms => arms.any fun arm => headNatApplies (ownedPrefix arm.2.2.1)
    | _ => false

/-- Whether an increment follows a closure application in the steps `steps` of an owned head
(after an application when `applied`), in them or in the owned head of an arm of a `cases` block
among them: the room after that application is then above zero. -/
partial def incrementAfterApply (applied : Bool) : List ClosureStep → Bool
  | [] => false
  | .apply .. :: rest | .natArithApply .. :: rest => incrementAfterApply true rest
  | .increment .. :: rest => applied || incrementAfterApply applied rest
  | .branch _ _ _ _ arms :: rest =>
    arms.any (fun arm => incrementAfterApply applied (ownedPrefix arm.2.2.1).toList) ||
      incrementAfterApply applied rest
  | _ :: rest => incrementAfterApply applied rest

/-- Runs `k` with a local `keeps` when `needed`, the premise of a closure application in an owned
head, and with `none` otherwise: `keeps : Runtime.ApplicationsKeepReady (MatchedApplyClosure call)`,
or `keeps : Runtime.ApplicationsKeepReady (MatchedApplyClosure call) ∧ ApplicationsKeepCounts
(MatchedApplyClosure call)` when `rooms` (an increment follows an application,
`incrementAfterApply`). When `big` (a `Nat.sub` let in front of an application,
`ClosureStep.natArithApply`), `Runtime.ApplicationsKeepReadyBig` in place of
`Runtime.ApplicationsKeepReady`. `Runtime.ApplicationsKeepReady` is at the flags `bigs = scalars =
false`. -/
def withKeeps {α : Type} (needed rooms : Bool) (call : Expr) (k : Option Expr → TermElabM α)
    (big : Bool := false) : TermElabM α := do
  if needed then
    let applications := mkApp (mkConst ``MatchedApplyClosure) call
    let ready := if big then
        mkApp (mkConst ``CertiLean.Runtime.ApplicationsKeepReadyBig) applications
      else
        mkApp3 (mkConst ``CertiLean.Runtime.ApplicationsKeepReady) applications
          (mkConst ``Bool.false) (mkConst ``Bool.false)
    let premise := if rooms then
        mkApp2 (mkConst ``And) ready (mkApp (mkConst ``ApplicationsKeepCounts) applications)
      else ready
    withLocalDeclD `keeps premise fun keeps => k (some keeps)
  else k none

/-- The locals `x` of the arguments `.fvar x` of the array `arguments` of a closure application;
an error at an erased argument, which `skipErased` skips instead. -/
def argumentLocals (arguments : Expr) (skipErased : Bool := false) : MetaM (List Expr) := do
  let locals ← (← Body.listElements (← mkAppM ``Array.toList #[arguments])).filterMapM
    fun argument => do
      let (``Arg.fvar, #[_, fvarId]) := (← Body.kernelWhnf argument).getAppFnArgs
        | if skipErased then return none else
            throwError "counted: an erased argument of a closure application in an owned head"
      return some fvarId
  return locals.toList

/-- The argument locals (`argumentLocals`, skipping erased arguments) of the arguments `arguments`
of a closure application without the first one named as the local `result`, and all of them in
order. -/
def natConsumed (result arguments : Expr) : MetaM (List Expr × List Expr) := do
  let order ← argumentLocals arguments (skipErased := true)
  let name (fvarId : Expr) : MetaM (Option Name) :=
    Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)
  let resultName ← name result
  let mut before := #[]
  let mut rest := order
  repeat
    match rest with
    | [] => throwError "counted: a closure application that does not consume its Nat argument"
    | argument :: tail =>
      rest := tail
      if (← name argument) == resultName then break
      before := before.push argument
  return (before.toList ++ rest, order)

/-- The proof of the premise `premise` (`erasedBox`) of a closure application that may pass erased
arguments: each erased argument is passed as the `lean_box(0)` of the inline-closure header of the
build `built` (`InlineRuntimeHeaderClight.boxCertificate_of_build`). -/
def erasedBoxProof (built premise : Expr) : MetaM Expr := do
  let .forallE name member boxType _ := premise
    | throwError "counted: unexpected premise {premise} of a closure application"
  let box ← mkAppOptM
    ``CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build
    #[none, none, none, some built]
  unless ← isDefEq (← inferType box) boxType do
    throwError "counted: the box header of an erased argument of a closure application"
  return .lam name member box .default

/-- The locals that the closure applications of the owned head `head` (`ownedPrefix`) consume,
itself and in the owned heads of the arms of its final `cases` block: each application's closure
and argument locals (`argumentLocals`, skipping erased arguments; after a `Nat.sub` let, without
its result, `natConsumed`), which the owned locals hold at it (`ownedErase`). At `all`, the same
of every step of `head` and of the arms, at any depth. -/
partial def headConsumed (head : Array ClosureStep) (all : Bool := false) :
    MetaM (Array Expr) :=
  head.foldlM (init := #[]) fun consumed step => do
    match step with
    | .apply _ _ closure arguments _ =>
      return consumed.push closure ++ (← argumentLocals arguments (skipErased := true)).toArray
    | .natArithApply declaration _ _ closure _ arguments _ =>
      let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      return consumed.push closure ++ (← natConsumed result arguments).1.toArray
    | .branch _ _ _ _ arms =>
      arms.foldlM (init := consumed) fun consumed arm =>
        return consumed ++ (← headConsumed (if all then arm.2.2.1 else ownedPrefix arm.2.2.1) all)
    | _ => return consumed

/-- The locals that the owned head `head` (`ownedPrefix`) releases, itself and in the arms of its
final `cases` block, at any depth. -/
partial def headReleased (head : Array ClosureStep) : Array Expr :=
  head.foldl (init := #[]) fun released step => match step with
    | .decrement objectId _ _ _ => released.push objectId
    | .branch _ _ _ _ arms =>
      arms.foldl (init := released) fun released arm => released ++ headReleased arm.2.2.1
    | _ => released

/-- The owned locals `rest` that remain of `owned` when, for each local of `locals` in order, the
first local of its name leaves it, as a list literal, and the proof of
`owned.Perm (locals ++ rest)`: one `List.perm_middle` per local, at the place of its name in the
kernel reduction of the list, joined by `List.Perm.cons` and `List.Perm.trans`. -/
partial def ownedErase (owned : Expr) : List Expr → MetaM (Expr × Expr)
  | [] => return (owned, mkApp2 (mkConst ``List.Perm.refl [0]) (mkConst ``FVarId) owned)
  | element :: locals => do
    let fvarIdType := mkConst ``FVarId
    let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) element)
      | throwError "counted: the local {element} of a closure application has no name"
    let mut before := #[]
    let mut list := owned
    repeat
      let (``List.cons, #[_, head, tail]) := (← Body.kernelWhnf list).getAppFnArgs
        | throwError "counted: the local {element} that a closure application consumes is not owned"
      list := tail
      if (← Body.decodeName (mkApp (mkConst ``FVarId.name) head)) == some name then break
      before := before.push head
    let erased ← mkListLit fvarIdType (before.toList ++ (← Body.listElements list).toList)
    let (rest, perm) ← ownedErase erased locals
    let target ← locals.foldrM (init := rest) fun head tail => mkAppM ``List.cons #[head, tail]
    let middle := mkApp4 (mkConst ``List.perm_middle [0]) fvarIdType element
      (← mkListLit fvarIdType before.toList) list
    let moved := mkAppN (mkConst ``List.Perm.cons [0]) #[fvarIdType, element, erased, target, perm]
    return (rest, mkAppN (mkConst ``List.Perm.trans [0]) #[fvarIdType, owned,
      ← mkAppM ``List.cons #[element, erased], ← mkAppM ``List.cons #[element, target], middle,
      moved])

/-- The room of the increments of the owned head `steps` (`ownedPrefix`): the sum of the counts of
its increments and, at a final `cases` block, the largest room of the owned heads of its arms. -/
partial def ownedRoom (steps : Array ClosureStep) : MetaM Nat :=
  steps.foldlM (init := 0) fun room step => do
    match step with
    | .increment _ count _ _ =>
      let .lit (.natVal value) ← Body.kernelWhnf count
        | throwError "counted: an increment by a count that is not a literal"
      return room + value
    | .branch _ _ _ _ arms =>
      let mut largest := 0
      for (_, _, armSteps, _) in arms do
        largest := max largest (← ownedRoom (ownedPrefix armSteps))
      return room + largest
    | _ => return room

/-- The release at the head of `code` of a parameter among `params` of the declaration of mono
type `type` whose domain there (`paramDomain?`) is not a `constructorType`, and not among
`released`:
`dec x 1 c false none`, as its local `x`, its check `c`, the body after it and the name of `x`;
`none` for any other head. -/
def sharedRelease? (params : Array Expr) (type : Expr) (released : Array Name) (code : Expr) :
    MetaM (Option (Expr × Expr × Expr × Name)) := do
  let (``Code.dec, #[_, objectId, count, check, persistent, objects, next, _]) :=
      (← Body.kernelWhnf code).getAppFnArgs | return none
  let .lit (.natVal value) ← Body.kernelWhnf count | return none
  unless value == 1 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false &&
      (← Body.kernelWhnf objects).isAppOf ``Option.none do
    return none
  let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId) | return none
  if released.contains name then return none
  for param in params, index in [0:params.size] do
    let paramName ←
      Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]])
    if paramName == some name then
      let some binderName ← Body.decodeName (← mkAppM ``Param.binderName #[param])
        | return none
      let some domain := paramDomain? type binderName (some (index, params.size)) | return none
      if ← constructorType domain then return none
      return some (objectId, check, next, name)
  return none

/-- The proof `fun _ => rfl` of `true = true → checked = true` for the Boolean `checked`, which the
kernel evaluates once. -/
def trueImpliesProof (checked : Expr) : MetaM Expr := do
  let proof ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    (← mkEq checked (mkConst ``Bool.true))
  return mkLambda `allowed .default (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true)) proof

/-- `trueImpliesProof` of the setter check `setsGuarded true [] [] code` of the body `code`
(`codeE`, `CertiLean.Runtime.setsGuarded`). -/
def guardedProof (codeE : Expr) : MetaM Expr := do
  let contracts :=
    mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``CertiLean.Runtime.JoinContract)
  let guards := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``CertiLean.Runtime.SetGuard)
  trueImpliesProof
    (mkApp4 (mkConst ``CertiLean.Runtime.setsGuarded) (mkConst ``Bool.true) contracts guards
      codeE)

/-- `ClosureLeafReady primitives code` of the body `code` over primitives
`(Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals`: the setter check
`setsGuarded false [] [] code` by `Eq.refl`, which the kernel evaluates once (after
`Body.kernelTrue` here, so a failing body leaves the route), and
`Source.Model.closurePrims_keepsCountedSteps` at the closure applications and arities of the
primitives. -/
def closureLeafReady (primitives code : Expr) : MetaM Expr := do
  let primitives ← instantiateMVars primitives
  let keeps ← match primitives.getAppFnArgs with
    | (``CertiLean.Runtime.Primitives.withPartialApply, #[inner, globals]) =>
      match inner.getAppFnArgs with
      | (``CertiLean.Runtime.Primitives.withApplyClosure, #[_, applyClosure]) =>
        pure (mkApp2 (mkConst ``CertiLean.Source.Model.closurePrims_keepsCountedSteps)
          applyClosure globals)
      | _ => throwError "counted: the primitives {primitives} have no closure applications"
    | _ => throwError "counted: the primitives {primitives} have no partial applications"
  let contracts :=
    mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``CertiLean.Runtime.JoinContract)
  let guards := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``CertiLean.Runtime.SetGuard)
  let checked := mkApp4 (mkConst ``CertiLean.Runtime.setsGuarded) (mkConst ``Bool.false)
    contracts guards code
  unless ← Body.kernelTrue checked do
    throwError "counted: a field store or tag update of {code} acts on an object that is not \
      counted since the last call or closure application"
  let guardedType ← mkEq checked (mkConst ``Bool.true)
  let guarded ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) guardedType
  let keepsType := mkApp (mkConst ``CertiLean.Runtime.Primitives.KeepsCountedSteps) primitives
  return mkApp4 (mkConst ``And.intro) guardedType keepsType guarded keeps

/-- `closureLeafReady` at the premise type `ClosureLeafReady primitives code` (`type`). -/
def closureLeafProof (type : Expr) : MetaM Expr := do
  match (← instantiateMVars type).getAppFnArgs with
  | (``ClosureLeafReady, #[primitives, code]) => closureLeafReady primitives code
  | _ => throwError "counted: unexpected premise {type}, not ClosureLeafReady"

/-- `ClosureBodyReady` of the body `code` from `ClosureBodyReadyOn` of it (`steps`), at the
parameters `parameters` of `ClosureOwnedBodyReady` (the primitives `parameters[12]`) and the
closure map `closures`, with the leaf `closureLeafReady`. -/
def closureBodyReady (parameters : Array Expr) (closures code steps : Expr) : MetaM Expr := do
  let primitives ← instantiateMVars parameters[12]!
  let onType := mkAppN (mkConst ``ClosureBodyReadyOn) (parameters ++ #[closures, code])
  let leafType := mkApp2 (mkConst ``ClosureLeafReady) primitives code
  return mkApp4 (mkConst ``And.intro) onType leafType steps (← closureLeafReady primitives code)

/-- The closure map that maps no name, `fun _ => none`, of the leaves
`ClosureOwnedBodyReady.closure`. -/
def noClosures : Expr :=
  .lam `_ (mkConst ``Name) (mkApp (mkConst ``Option.none [0]) (mkConst ``Clight.Function)) .default

/-- The default of the argument `fromEnd` places before the last one of the constant `name` (an
optional parameter, as the last index `fun _ => none` of `ClosureOwnedBodyReady`, the index
`fun _ _ _ _ => True` before it, the last index of `ClosureCasesReadyOn` and the last argument of
`ClosureCasesReady`). -/
def afterDefault (name : Name) (fromEnd : Nat := 0) : MetaM Expr := do
  let rec domains : Expr → List Expr
    | .forallE _ domain body _ => domain :: domains body
    | _ => []
  let some after := ((domains (← inferType (← mkConstWithLevelParams name))).reverse[fromEnd]?).bind
      Expr.getOptParamDefault?
    | throwError "counted: the argument {fromEnd} before the last of {name} has no default"
  if after.hasLooseBVars then
    throwError "counted: the default argument {fromEnd} before the last of {name} is not closed"
  return after

/-- The index `after` of `ClosureOwnedBodyReady` at its default, `fun _ _ _ _ => True`: the
argument that every constructor of it takes after the parameters, before its own. -/
def ownedAfterDefault : MetaM Expr := afterDefault ``ClosureOwnedBodyReady 1

/-- The last index `nats` of `ClosureOwnedBodyReady` at its default, `fun _ => none`: the argument
that every constructor of it takes right after `after`. -/
def ownedNatsDefault : MetaM Expr := afterDefault ``ClosureOwnedBodyReady

/-- `ClosureOwnedBodyReady.closure` at the parameters `parameters`, the owned and borrowed locals
`owned` and `borrowed`, room 0 and the body `code`, of `ClosureBodyReadyOn` of `code` (`steps`) at
the closure map that maps no name, with its leaf by `closureBodyReady`, at the last index `nats?`
(`ownedNatsDefault` at none). -/
def ownedClosureReady (parameters : Array Expr) (owned borrowed code steps : Expr)
    (nats? : Option Expr := none) : MetaM Expr := do
  let nats ← match nats? with
    | some nats => pure nats
    | none => ownedNatsDefault
  return mkAppN (mkConst ``ClosureOwnedBodyReady.closure)
    (parameters ++ #[← ownedAfterDefault, nats, owned, borrowed, mkNatLit 0, code,
      ← closureBodyReady parameters noClosures code steps])

/-- The premises of a closure application in an owned head at the room `room` from the premise
`keeps` (`withKeeps`): `ApplicationsKeepReady` (from `ApplicationsKeepReadyBig` by
`ApplicationsKeepReadyBig.keepReady` unless `big`), or `ApplicationsKeepReadyBig` when `big`, and
the proof of the room premise from its type (`ApplicationsKeepRoom.zero` at room `0`,
`ApplicationsKeepCounts.keepsRoom` of the second part of `keeps` at the room, by `decide` below the
limit of a new count, otherwise). -/
def applyKeeps (keeps : Expr) (room : Nat) (big : Bool) : MetaM (Expr × (Expr → MetaM Expr)) := do
  let counts := (← inferType keeps).isAppOf ``And
  unless counts || room == 0 do
    throwError "counted: an increment after a closure application in an owned head"
  let ready ← if counts then mkAppM ``And.left #[keeps] else pure keeps
  let readyBig := (← instantiateMVars (← inferType ready)).isAppOf
    ``CertiLean.Runtime.ApplicationsKeepReadyBig
  let ready ← match big, readyBig with
    | true, false =>
      throwError "counted: a Nat.sub let in front of a closure application in an owned head \
        without the premise ApplicationsKeepReadyBig"
    | false, true => mkAppM ``CertiLean.Runtime.ApplicationsKeepReadyBig.keepReady #[ready]
    | _, _ => pure ready
  let rooms : Expr → MetaM Expr := fun roomsType => do
    if room == 0 then
      return mkApp (mkConst ``ApplicationsKeepRoom.zero) roomsType.appArg!
    let counts ← mkAppM ``And.right #[keeps]
    let keepsRoom := mkAppN (mkConst ``ApplicationsKeepCounts.keepsRoom)
      #[(← instantiateMVars (← inferType counts)).appArg!, counts, mkNatLit room]
    let .forallE _ small _ _ ← whnf (← inferType keepsRoom)
      | throwError "counted: the room of a closure application in an owned head"
    return mkApp keepsRoom (← mkDecideProof small)
  return (ready, rooms)

/-- The fixed arity of a closure application at `size` arguments, the proof of its header from
its type at the inline-closure header that `built` builds (`EndToEnd.inlineApplicationHeader`),
and the proof of its premise `CallArgumentTypes` from its type (`CallArgumentTypes.of_check`,
which the kernel evaluates). -/
def applyHeader (built : Expr) (size : Nat) :
    MetaM (Expr × (Expr → MetaM Expr) × (Expr → MetaM Expr)) := do
  let sizeE := mkNatLit size
  let arityE := mkApp3 (mkConst ``EmitC.ClosureApplicationHeaderClight.FixedArity.mk) sizeE
    (← mkDecideProof (← mkLt (mkNatLit 0) sizeE))
    (← mkDecideProof (← mkLe sizeE (mkConst ``EmitC.RuntimeHeaderClight.closureMaxArgs)))
  let header (headerType : Expr) : MetaM Expr := do
    return mkApp2 (mkConst ``Classical.choice [← getLevel headerType]) headerType
      (← mkAppM ``EndToEnd.inlineApplicationHeader #[built, arityE])
  let argumentTypes (typesType : Expr) : MetaM Expr := do
    let #[directContext, argumentList, types] := typesType.getAppArgs
      | throwError "counted: unexpected premise {typesType} of a closure application"
    return mkApp4 (mkConst ``CallArgumentTypes.of_check) directContext argumentList types
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  return (arityE, header, argumentTypes)

/-- The proof of `order.Perm (consumed ++ [result])` where `order` is `l₁ ++ result :: l₂` and
`consumed` is `l₁ ++ l₂` (`natConsumed`): `List.perm_middle`, then `List.perm_append_singleton`
backwards. -/
def natOrderPerm (result : Expr) (consumed order : List Expr) : MetaM Expr := do
  let fvarIdType := mkConst ``FVarId
  let resultName ← Body.decodeName (mkApp (mkConst ``FVarId.name) result)
  let mut position := order.length
  for argument in order, index in [0:order.length] do
    if (← Body.decodeName (mkApp (mkConst ``FVarId.name) argument)) == resultName then
      position := index
      break
  let before ← mkListLit fvarIdType (order.take position)
  let after ← mkListLit fvarIdType (order.drop (position + 1))
  let orderE ← mkListLit fvarIdType order
  let consumedE ← mkListLit fvarIdType consumed
  let middle := mkApp4 (mkConst ``List.perm_middle [0]) fvarIdType result before after
  let single := mkApp3 (mkConst ``List.perm_append_singleton [0]) fvarIdType result consumedE
  let back := mkApp4 (mkConst ``List.Perm.symm [0]) fvarIdType
    (← mkAppM ``HAppend.hAppend #[consumedE, ← mkListLit fvarIdType [result]])
    (← mkAppM ``List.cons #[result, consumedE]) single
  return mkAppN (mkConst ``List.Perm.trans [0]) #[fvarIdType, orderE,
    ← mkAppM ``List.cons #[result, consumedE],
    ← mkAppM ``HAppend.hAppend #[consumedE, ← mkListLit fvarIdType [result]], middle, back]

/-- The proof of `ClosureOwnedBodyReady` at the parameters `parameters` (as for
`applicationReady`) of the steps `steps` that end at the last release of a head, from the owned
locals `owned` and the borrowed locals `borrowed` at the first step, in the program `program` at
the inline-closure header of the certificate `certificate`, whose build `built` proves, and from
the proof `closureReady` of `ClosureBodyReady` of the body after the last release: one
`ClosureOwnedBodyReady.decrement` per release (`dec x 1 c false none`, `x` owned by
`memberProof`) and one `ClosureOwnedBodyReady.decrementKnown` per release with an object count
(`dec x 1 c false (some n)`, `n < 2 ^ 32` by `decide`), at the decrement declarations of the
header (`EndToEnd.inlineDecrementHeader`), one
`ClosureOwnedBodyReady.increment` per increment and one `ClosureOwnedBodyReady.projection` per
projection, at the premises of `incrementReady` and `projectionReady`, their local owned or
borrowed (`sourceProof`) and a projection's destination fresh among the owned locals by `decide`,
one `ClosureOwnedBodyReady.unbox`, `scalarLiteral` or `box` per unbox, unboxed scalar literal (at
the arities `globals`) or box of a tagged word (`taggedBoxType?`), at the premises of
`unboxReady`, `scalarLiteralReady` and `boxReady` and its destination fresh by `decide`, one
`ClosureOwnedBodyReady.natural` per natural literal below `UInt32.size` (at the literal header of
the build, the literal steps at the arities `globals`, the range and the destination fresh by
`decide`), one `ClosureOwnedBodyReady.apply` per closure application, at the room after it, at the
premises of `applicationReady`, the owned locals that it consumes by `ownedErase`, the premise
`keeps?` (`withKeeps`) and the room of the counts (`ApplicationsKeepRoom.zero` at room `0`,
`ApplicationsKeepCounts.keepsRoom` of the second part of `keeps?` at the room, by `decide` below
the limit of a new count, otherwise), then `ClosureOwnedBodyReady.closure` of `closureReady`.
When the last step is a `cases` block whose arms release (`ClosureStep.branch`), the block is
`ClosureOwnedBodyReady.scalarIf` or, on the C `switch` route,
`ClosureOwnedBodyReady.scalarSwitch` (by `branchReady`, from the owned and borrowed locals and
the room) over its arms: an arm without a release is `ClosureOwnedBodyReady.closure` of
`armReady` of its steps and body after them, an arm with one is this proof of its head up to its
last release (which may end with such a block in turn) from `armReady` of the rest, and an arm
whose room is below the largest one is widened to it (`ClosureOwnedBodyReady.widen`). A `Nat.sub`
let in front of a closure application (`ClosureStep.natArithApply`) is
`ClosureOwnedBodyReady.natSubApply_of_check` at the Nat call map `nats?` and the profile, the call
table and the number of its targets of `natCalls?`: the first target whose call check
`BodyModule.checkCall` the kernel reduces to `true`, the freshness check `ClosureContractLetFresh`
by the kernel, the premises of the application as for `ClosureOwnedBodyReady.apply` under the
premise `ApplicationsKeepReadyBig` of `keeps?`, and the order of the consumed arguments by
`natOrderPerm`; it may also end the head, with the body after the application. The proofs are at
the last index `nats?` (`ownedNatsDefault` at none). The room is `ownedRoom steps`; the result is
the proof and its room. -/
partial def ownedReady (parameters : Array Expr)
    (program certificate built owned borrowed globals : Expr) (keeps? : Option Expr)
    (steps : Array ClosureStep) (closureReady : TermElabM Expr)
    (armReady : Array ClosureStep → Expr → TermElabM Expr)
    (branchReady : Array Expr → Expr → Expr → Expr → Expr → List (Expr × Expr) → TermElabM Expr)
    (nats? : Option Expr := none) (natCalls? : Option (Expr × Expr × Nat) := none) :
    TermElabM (Expr × Nat) := do
  let includes ← closureDataIncludes (← Term.exprToSyntax program) true parameters[9]?
  let builtS ← Term.exprToSyntax built
  -- The owned and borrowed locals before each step.
  let mut states : Array (Expr × Expr) := #[]
  let mut state := (owned, borrowed)
  for step in steps do
    states := states.push state
    match step with
    | .increment objectId count _ _ =>
      let replicated ← mkAppM ``List.replicate #[count, objectId]
      state := (← mkAppM ``HAppend.hAppend #[replicated, state.1], state.2)
    | .projection declaration _ =>
      let destination := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      state := (state.1, ← mkAppM ``List.cons #[destination, state.2])
    | .decrement objectId _ _ _ =>
      state := (← mkAppM ``List.erase #[state.1, objectId], ← mkListLit (mkConst ``FVarId) [])
    | .branch .. | .scalarLiteral .. | .unbox .. => pure ()
    | .box declaration .. | .natural declaration .. =>
      let destination := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      state := (← mkAppM ``List.cons #[destination, state.1], state.2)
    | .apply declaration _ closure arguments _ =>
      let destination := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      let (rest, _) ← ownedErase state.1
        (closure :: (← argumentLocals arguments (skipErased := true)))
      state := (← mkAppM ``List.cons #[destination, rest], ← mkListLit (mkConst ``FVarId) [])
    | .natArithApply declaration application _ closure _ arguments _ =>
      let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      let destination := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) application
      let (rest, _) ← ownedErase state.1 (closure :: (← natConsumed result arguments).1)
      state := (← mkAppM ``List.cons #[destination, rest], ← mkListLit (mkConst ``FVarId) [])
    | _ => throwError "counted: a step before the last release that the owned head does not read"
  let after ← ownedAfterDefault
  let nats ← match nats? with
    | some nats => pure nats
    | none => ownedNatsDefault
  -- The proof of the body from the last step on, its room, and the number of steps before it.
  let (base, baseRoom, before) ← match steps.back? with
    | some (.decrement _ _ _ closureCode) | some (.natArithApply _ _ closureCode ..) =>
      pure (← ownedClosureReady parameters state.1 state.2 closureCode (← closureReady) nats?, 0,
        steps.size)
    | some (.branch typeName resultType discriminant alternatives arms) =>
      let (ownedE, borrowedE) := state
      let mut armProofs : Array (Expr × Expr × Expr × Nat) := #[]
      for (alternative, armCode, armSteps, armTail) in arms do
        let head := ownedPrefix armSteps
        let rest := armReady (armSteps.extract head.size armSteps.size) armTail
        if head.isEmpty then
          armProofs := armProofs.push (alternative, armCode,
            ← ownedClosureReady parameters ownedE borrowedE armCode (← rest) nats?, 0)
        else
          let (armProof, armRoom) ← ownedReady parameters program certificate built ownedE
            borrowedE globals keeps? head rest armReady branchReady nats? natCalls?
          armProofs := armProofs.push (alternative, armCode, armProof, armRoom)
      let largest := armProofs.foldl (fun room arm => max room arm.2.2.2) 0
      let widened ← armProofs.toList.mapM fun (alternative, armCode, armProof, armRoom) => do
        if armRoom == largest then return (alternative, armProof)
        return (alternative, mkAppN (mkConst ``ClosureOwnedBodyReady.widen)
          (parameters ++ #[after, nats, ownedE, borrowedE, mkNatLit armRoom, mkNatLit largest,
            armCode, ← mkDecideProof (← mkLe (mkNatLit armRoom) (mkNatLit largest)), armProof]))
      pure (← branchReady #[ownedE, borrowedE, mkNatLit largest] typeName resultType
        discriminant alternatives widened, largest, steps.size - 1)
    | _ => throwError "counted: an owned head that does not end with a release"
  let mut proof := base
  let mut room := baseRoom
  for index in (List.range before).reverse do
    let (ownedE, borrowedE) := states[index]!
    match steps[index]? with
    | some (.increment objectId count check next) =>
      let .lit (.natVal value) ← Body.kernelWhnf count
        | throwError "counted: an increment by a count that is not a literal"
      proof ← letReady ``ClosureOwnedBodyReady.increment parameters
        #[after, nats, ownedE, borrowedE, mkNatLit room, objectId, count, check, next]
        #[← `(($includes).refCount),
          ← `(Classical.choice (CertiLean.EndToEnd.inlineOwnershipHeader $builtS))]
        #[mkDecideProof, sourceProof objectId ownedE borrowedE] proof
      room := room + value
    | some (.projection declaration next) =>
      let value := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration
      let (``LetValue.oproj, #[_, fieldIndex, objectId, _]) :=
          (← Body.kernelWhnf value).getAppFnArgs
        | throwError "counted: the value of {declaration} is not a projection"
      proof ← letReady ``ClosureOwnedBodyReady.projection parameters
        #[after, nats, ownedE, borrowedE, mkNatLit room, declaration, next, fieldIndex, objectId]
        #[← `(rfl),
          ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
            $(← Term.exprToSyntax certificate) [] $builtS)]
        #[reflOfEquation, reflOfEquation, reflOfEquation, sourceProof objectId ownedE borrowedE,
          mkDecideProof] proof
    | some (.decrement objectId check objects next) =>
      let member : Expr → MetaM Expr := fun _ => do
        let some member ← memberProof objectId ownedE
          | throwError "counted: the released local {objectId} is not owned"
        return member
      let terms := #[← `(⟨fun step => step, fun step => step⟩),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
        ← `(($includes).refCount)]
      if let (``Option.some, #[_, known]) := (← Body.kernelWhnf objects).getAppFnArgs then
        proof ← letReady ``ClosureOwnedBodyReady.decrementKnown parameters
          #[after, nats, ownedE, borrowedE, mkNatLit room, objectId, check, known, next] terms
          #[mkDecideProof, member] proof
      else
        proof ← letReady ``ClosureOwnedBodyReady.decrement parameters
          #[after, nats, ownedE, borrowedE, mkNatLit room, objectId, check, next] terms #[member]
          proof
    | some (.scalarLiteral declaration next literal) =>
      let given (value : Expr) : Expr → MetaM Expr := fun _ => pure value
      proof ← letReady ``ClosureOwnedBodyReady.scalarLiteral parameters
        #[after, nats, ownedE, borrowedE, mkNatLit room, declaration, next, literal] #[]
        #[given (mkApp (mkConst ``prims_withPartialApply_literalRefinement) globals),
          reflOfEquation,
          given (mkApp2 (mkConst ``isScalarLiteral_sound) literal
            (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))),
          mkDecideProof] proof
    | some (.unbox declaration next valueId scalar) =>
      let #[type, surface, destinationClightType] := (← inferType scalar).getAppArgs
        | throwError "counted: unexpected proof {scalar} of ScalarUnbox"
      proof ← letReady ``ClosureOwnedBodyReady.unbox parameters
        #[after, nats, ownedE, borrowedE, mkNatLit room, declaration, next, valueId, type, surface,
          destinationClightType]
        #[← `(rfl),
          ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
            $(← Term.exprToSyntax certificate) [] $builtS),
          ← `(⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩)]
        #[fun _ => pure scalar, reflOfEquation, reflOfEquation, mkDecideProof] proof
    | some (.box declaration next sourceType valueId) =>
      unless ← Body.kernelTrue (mkApp (mkConst ``taggedBoxType?) sourceType) do
        throwError "counted: a box in an owned head of a value that is not a tagged word"
      proof ← letReady ``ClosureOwnedBodyReady.box parameters
        #[after, nats, ownedE, borrowedE, mkNatLit room, declaration, next, sourceType, valueId]
        #[← `(($includes).scalarBoxing),
          ← `(fun type => Classical.choice
            (CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build
              _ _ _ type $builtS)),
          ← `(⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩)]
        #[reflOfEquation, reflOfEquation, reflOfEquation, mkDecideProof] proof
    | some (.natural declaration next literal) =>
      let given (value : Expr) : Expr → MetaM Expr := fun _ => pure value
      proof ← letReady ``ClosureOwnedBodyReady.natural parameters
        #[after, nats, ownedE, borrowedE, mkNatLit room, declaration, next, literal]
        #[← `(Classical.choice
            (CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build
              _ _ _ $builtS))]
        #[given (mkApp (mkConst ``prims_withPartialApply_literalRefinement) globals),
          reflOfEquation, mkDecideProof, reflOfEquation, mkDecideProof] proof
    | some (.apply declaration next closure arguments size) =>
      let some keeps := keeps?
        | throwError "counted: a closure application in an owned head without its premise"
      let (ready, rooms) ← applyKeeps keeps room false
      let consumed ← argumentLocals arguments (skipErased := true)
      let (rest, perm) ← ownedErase ownedE (closure :: consumed)
      let (arityE, header, argumentTypes) ← applyHeader built size
      proof ← letReady ``ClosureOwnedBodyReady.apply parameters
        #[after, nats, ownedE, borrowedE, mkNatLit room, declaration, next, closure, arguments,
          arityE, ← mkListLit (mkConst ``FVarId) consumed, rest] #[]
        #[header, reflOfEquation, reflOfEquation, reflOfEquation, mkDecideProof, argumentTypes,
          erasedBoxProof built, reflOfEquation, fun _ => pure perm, mkDecideProof,
          fun _ => pure ready, rooms]
        proof
    | some (.natArithApply declaration application next closure values arguments size) =>
      let some keeps := keeps?
        | throwError "counted: a closure application in an owned head without its premise"
      let some (profile, module, targets) := natCalls?
        | throwError "counted: a Nat.sub let in an owned head without its call table"
      let (ready, rooms) ← applyKeeps keeps room true
      let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      let (consumed, order) ← natConsumed result arguments
      let (rest, perm) ← ownedErase ownedE (closure :: consumed)
      let (arityE, header, argumentTypes) ← applyHeader built size
      let orderPerm ← natOrderPerm result consumed order
      let profileType ← whnfR (← inferType profile)
      unless profileType.isAppOfArity ``BodyProfile 5 do
        throwError "counted: unexpected profile {profileType}"
      let profileArgs := profileType.getAppArgs
      let code ← mkAppM ``Code.let #[application, next]
      let mut index? := none
      for index in [0:targets] do
        let check ← mkAppM ``BodyModule.checkCall
          #[profile, module, parameters[11]!, parameters[14]!, mkNatLit index, declaration, code]
        if ← Body.kernelTrue check then
          index? := some index
          break
      let some index := index?
        | throwError "counted: no target of the call table takes the Nat.sub let"
      proof ← letReady ``ClosureOwnedBodyReady.natSubApply_of_check parameters
        #[after, nats, ownedE, borrowedE, mkNatLit room, declaration, application, next, closure,
          values, arguments, arityE, ← mkListLit (mkConst ``FVarId) consumed, rest,
          ← mkListLit (mkConst ``FVarId) order, profileArgs[3]!, profileArgs[4]!, profile, module,
          mkNatLit index] #[]
        #[reflOfEquation, reflOfEquation, reflOfEquation, kernelTrueEq "the call check of Nat.sub",
          kernelTrueEq "the freshness check of Nat.sub", mkDecideProof, header, reflOfEquation,
          reflOfEquation, reflOfEquation, mkDecideProof, argumentTypes, erasedBoxProof built,
          fun _ => pure orderPerm, reflOfEquation, fun _ => pure perm, mkDecideProof,
          fun _ => pure ready, rooms]
        proof
    | _ => throwError "counted: a step before the last release that the owned head does not read"
  return (proof, room)

/-- The proof of `ClosureBodyReady` at the parameters `parameters` (as for `applicationReady`,
with the list `paps` of the functions that the body partially applies last) of the partial
application `let` `declaration` of the function `function` of `paps`, whose value is `value`, with
the body `next` after it, from the proof `nextReady` of `next`, for the input `input` on the line
route and the body profile `profile`: `ClosureBodyReadyOn.ofCheckPap`, with the program input by
`rfl`, the literal compatibility of the callee's context by
`programNatLiteralTargetCompatibilityAtDeclaration` at the declaration of `input`, one kernel
evaluation of `BodyProfile.checkPap` and the membership of `function` in `paps` by
`ClosureBodyReadyOn.papMember_of_value`. -/
def papReady (parameters : Array Expr) (input profile declaration next value : Expr)
    (paps : List Name) (function : Name) (nextReady : Expr) : TermElabM Expr := do
  let nameType := mkConst ``Name
  let papsE ← mkListLit nameType (paps.map toExpr)
  let rec member : List Name → MetaM Expr
    | [] => throwError "counted: {function} is not partially applied"
    | name :: rest => do
      let restE ← mkListLit nameType (rest.map toExpr)
      if name == function then
        return mkApp3 (mkConst ``List.Mem.head [0]) nameType (toExpr function) restE
      return mkApp5 (mkConst ``List.Mem.tail [0]) nameType (toExpr function) (toExpr name) restE
        (← member rest)
  let valueEq ← mkExpectedTypeHint (← mkEqRefl value)
    (← mkEq (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration) value)
  let memberProof := mkAppN (mkConst ``ClosureBodyReadyOn.papMember_of_value)
    #[declaration, value.getArg! 1, value.getArg! 2, papsE, valueEq, ← member paps]
  let checked (type : Expr) : MetaM Expr := do
    let some (_, check, _) := type.eq? | throwError "counted: unexpected premise {type}"
    unless ← Body.kernelTrue check do
      throwError "counted: BodyProfile.checkPap does not take the partial application of \
        {function}"
    reflOfEquation type
  let inputS ← Term.exprToSyntax input
  letReady ``ClosureBodyReadyOn.ofCheckPap parameters #[profile, declaration, next]
    #[← `(rfl),
      ← `(CertiLean.EmitC.Simulation.programNatLiteralTargetCompatibilityAtDeclaration
        (declaration := CertiLean.EndToEnd.Closing.Input.declaration $inputS)
        (CertiLean.EndToEnd.Closing.Input.programCertificate $inputS) rfl rfl)]
    #[checked, fun _ => pure memberProof] nextReady

/-- The parameters that the releases among `steps` (an owned head of the body of `f`, the arms
of a head `cases` block included) release, by name in the order of their first release, then the
parameters among `consumed` (the locals that the closure applications of the head consume,
`headConsumed`) that no release releases, and whether one of them is a closure. Each such
parameter of `params` is of a constructor type (`constructorParam`), or a closure
(`closureParam`) when `closuresAllowed`, or of any other type when it is among `applied` (the
locals that closure applications consume, by default `consumed`), since the premise of the claim
on the arguments of the kept parameters (`ArgumentsReady`) is on their values, whatever their
type (it holds of every scalar); otherwise it throws. -/
def releasedParams (f : Name) (params : Array Expr) (closuresAllowed : Bool)
    (steps : Array ClosureStep) (consumed : Array Expr := #[]) (applied : Array Expr := consumed) :
    MetaM (Array Name × Bool) := do
  let some type ← monoType? f | throwError "counted: {f} has no mono type"
  let appliedNames ← applied.filterMapM fun objectId =>
    Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
  let flat := steps.foldl (init := #[]) fun steps step => match step with
    | .branch _ _ _ _ arms => arms.foldl (fun steps arm => steps ++ arm.2.2.1) steps
    | step => steps.push step
  let released := flat.filterMap fun | .decrement objectId _ _ _ => some objectId | _ => none
  let mut names : Array Name := #[]
  let mut closures := false
  for objectId in released ++ consumed, index in [0:released.size + consumed.size] do
    let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
      | throwError "counted: a release or a closure application of {objectId} in {f}"
    for param in params, index' in [0:params.size] do
      let paramName ←
        Body.decodeName (← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]])
      if paramName == some name && !names.contains name then
        let some binderName ← Body.decodeName (← mkAppM ``Param.binderName #[param])
          | throwError "counted: a parameter of {f} without a binder name"
        unless ← constructorParam type binderName (some (index', params.size)) do
          let closure := closureParam type binderName (some (index', params.size))
          unless closure && closuresAllowed || !closure && appliedNames.contains name do
            throwError "counted: {f} {if index < released.size then "releases" else
              "applies"} its parameter {binderName}, which is not of a constructor type"
          if closure then closures := true
        names := names.push name
  return (names, closures)

end CertiLean.Tactic.Certify.Counted
