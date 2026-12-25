/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ApplyCheck
import CertiLean.Simulation.Concrete.Body.RuntimeCheck
import CertiLean.Simulation.Concrete.Body.ExactCheck
import CertiLean.Simulation.Concrete.Body.PresentCall
import CertiLean.Simulation.Concrete.Body.PresentedPrimitiveCheck

/-!
# The body validator

`BodyModule.validate profile module P callee witness code` is a Boolean function, evaluated by the
kernel, that checks a body `code` of the generated function `callee` of the module `P` against a
witness `witness` found outside the kernel, under the profile `profile`. Its soundness theorem,
`BodyModule.validate_sound`, concludes `CalleeBodyReadyWith … false module.statics module.cells`
for every program, callee and body, which is `CalleeBodyReady` when the call table has no ground
static and no once target, so a body needs one kernel evaluation and no hand-written certificate.

* `BodyProfile program runtime projectionIds runtimeHeader primitives` records the semantic facts
  that the constructors of `CalleeBodyReady` take, for the LP64 Clight context
  (`LP64ClightContext.context`), the runtime header `runtimeHeader`, the runtime layers of
  `runtime` and the primitive steps `primitives`. Each fact is optional: a body whose constructs
  need a missing fact is rejected.
* `BodyModule program functions` is the call table of the module: for each target `i`, a
  declaration name, its Clight function in `functions`, its membership in the program and the
  distinct definition names of the program (`CallTarget`), the ground statics `statics`, the
  name of each closed constant with the identifier of its pointer global, and the once targets
  `onces` (`OnceTarget`): for each once cell read through `lean_obj_once` or a scalar
  `lean_*_once`, its name, type, slot, cell and init identifiers and the facts of the program on
  its once function. `module.cells` is the table of once cells of the targets (`Body/Table.lean`).
* `BodyWitness` is the per-node witness: `leaf` for a `return` or an `unreach`, `value` for a
  `let` of a value, `setters` for a `let` of a constructor followed by its front chain of scalar
  setters, `call i` for a `let` of a call of the target `i` of the call table, `rc` for a
  persistent `inc` or `dec`, `cases` with one witness per alternative, `pap` for a `let` of a
  partial application, `read` for a `let` of a closed constant of the ground statics, `once i`
  for a `let` of a once read of the target `i` of `module.onces`, and `hole` for a node the
  validator leaves to another proof. A `call i` node takes an ordinary call or a standard extern
  call (`BodyModule.checkCall`), or a call of another declaration of the module at the arguments
  that its C function takes, the arguments at the parameters that are not void
  (`BodyModule.checkMemberCall`, by `BodyModule.checkPresentCallAt`).

`BodyModule.check` checks a witness against a body by structural recursion on the witness, one
step per node; the types of locals come from the emitter's context of the callee and the layout
facts from the profile. `BodyWitness.holes` lists the bodies under the `hole` nodes, and
`BodyModule.check_sound` concludes `CalleeBodyReadyWith … false module.statics module.cells` from
the check when
every such body is certified. `BodyModule.validate` also requires that there is no hole.

`BodyModule.check` is `BodyModule.checkAt` at `counted = false`. At `counted = true` an `rc` node
also takes a nonpersistent `inc` by at most `0x10000` when the profile has `counts` (the
reference-count runtime layer and the header certificate of the increment declarations), and
`BodyModule.checkAt_sound` concludes the counted certificate `CalleeBodyReadyWith … true`; a
`pap` node, only at `counted = true`, takes a `let` of a partial application when the profile has
the closure layer and header (`closure`) and the arities of its partial applications
(`partialApplications`), and the emitted C function of the applied function checks
(`BodyProfile.checkPap`). A `read` node takes a `let` of a closed constant whose pair of name and
identifier is an entry of `module.statics` (`BodyModule.checkStaticRead`: a ground read at an
object type, `BodyModule.checkGroundRead`, or a scalar one, `BodyModule.checkScalarGroundRead`);
a `once i` node takes a
`let` of a once read of the target `i` (`BodyModule.checkOnceRead`), whose entry is in
`module.cells`; the certificates are at the table `module.statics` of ground reads and the table
`module.cells` of once cells.
An `arrayCall` node takes a `let` of a call of an operation of the `Array` table when the profile
has the callees of the table (`arrayCallees`) and the modeled extern steps
(`BodyProfile.checkArrayCall`, by `ArrayCallees.checkCall`), or of an operation of the table of the
exported `Nat` runtime functions when the profile has their calls (`natCalls`) and the modeled
extern steps (by `NatCallOp.checkCall`), or of an exact quotient (`Source.Model.ExactOp`) when the
profile has their calls (`exactCalls`) and the modeled extern steps (by `ExactOp.checkCall`). An
`isShared` node, only at
`counted = true`, takes a `let c := isShared x` at the type `UInt8` when the profile has the
header's exclusivity chain (`exclusive`, `BodyProfile.checkIsShared`). An `objectSet` node, only
at `counted = true`, takes an `oset x[i] := y` when the profile has the constructor layer
(`constructorLayer`) and the header's `lean_ctor_set` declaration (`setterHeader`,
`BodyProfile.checkObjectSet`). A `setTag` node, only at `counted = true`, takes a `setTag x c` when
the profile has the scalar-setter layer (`setterLayer`) and the header's `lean_ctor_set_tag`
declaration (`setTagHeader`, `BodyProfile.checkSetTag`).
`BodyModule.validate` is `BodyModule.validateAt` at `counted = false`, and
`BodyModule.validateAt_sound` concludes `CalleeBodyReadyWith … counted` from a witness without
holes.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-! ## The profile -/

/--
`BodyProfile program runtime projectionIds runtimeHeader primitives` is the profile of the body
validator: the semantic facts that the constructors of `CalleeBodyReady` take, for bodies of the
impure phase of the Lean 4.37 compiler emitted for the LP64 little-endian ABI
(`LP64ClightContext.context`) against the runtime header `runtimeHeader`, run over the runtime
layers of `runtime` and the primitive steps `primitives` in the checked program `program`. Each
field is optional; the validator rejects a construct whose facts are `none`. The header
certificates are recorded as `Nonempty`, as the header equations give them.
-/
structure BodyProfile (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (runtimeHeader : Program.HeaderBoundary)
    (primitives : Runtime.Primitives) : Type where
  /-- The literal steps of `primitives` are steps of the concrete literal relation at the limits of
  the 64-bit runtime (used by `erased`, `scalarConstructor`, `natural` and `scalarLiteral`). -/
  literal : Option (PLift (Runtime.LiteralRefinement primitives RuntimeLimits.lean64)) := none
  /-- The box and unbox steps of `primitives` are concrete box and unbox steps (used by `box`,
  `unboxUInt32` and `unboxNarrow`). -/
  boxing : Option (PLift (Runtime.BoxingRefinement primitives)) := none
  /-- The byte order of `primitives` is little-endian, that of the LP64 ABI (used by `box`). -/
  littleEndian : Option (PLift (primitives.byteOrder = .little)) := none
  /-- The header certificate of the source-stage `lean_box` (used by `erased`,
  `scalarConstructor` and `pap` with an erased argument). -/
  boxHeader :
    Option
      (PLift
        (Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))) :=
    none
  /-- The header certificate of the source-stage `lean_unsigned_to_nat` (used by `natural`). -/
  literalHeader :
    Option
      (PLift
        (Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))) :=
    none
  /-- The header certificate of the boxing helper of each scalar type (used by `box`). -/
  scalarBoxHeader :
    Option
      (PLift
        (∀ type : Correspondence.ScalarBoxingType,
          Nonempty
            (Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader type))) :=
    none
  /-- The header certificate of `lean_ctor_set` (used by `constructor`). -/
  setterHeader :
    Option
      (PLift
        (Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))) :=
    none
  /-- The header certificate of `lean_internal_panic_unreachable` (used by `unreachable`). -/
  unreachableHeader :
    Option
      (PLift
        (Nonempty
          (UnreachableHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))) :=
    none
  /-- `runtime` includes the specialized-boxing runtime layer (used by `box`). -/
  scalarBoxingLayer : Option (PLift (ScalarBoxingRuntimeLayer.Includes runtime)) := none
  /-- `runtime` includes the constructor runtime layer of `program` at `projectionIds` (used by
  `constructor`). -/
  constructorLayer :
    Option (PLift (ConstructorRuntimeLayer.Includes runtime program projectionIds)) := none
  /-- `projectionIds` are the projection identifiers of the generated-main inline header (used by
  `projection`, `unboxUInt32` and `unboxNarrow`). -/
  projectionHeader :
    Option (PLift (projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)) :=
    none
  /-- `program` defines the transparent helpers of the generated-main inline header (used by
  `projection`, `unboxUInt32` and `unboxNarrow`). -/
  emittedProgram : Option (PLift (GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)) :=
    none
  /-- `program` has the composite environment of the generated-main layout (used by
  `projection`). -/
  composites :
    Option (PLift (program.composites = GeneratedMain.Clight1Execution.Layout.composites)) := none
  /-- Every call step of `primitives` is a modeled extern step (`Source.Model.Prim`) (used by
  `externCall`). -/
  externCalls :
    Option
      (PLift
        (∀ name arguments state finalState result,
          primitives.call name arguments state finalState result →
            Source.Model.Prim name arguments state finalState result)) :=
    none
  /-- The header certificates of `lean_apply_n` at every fixed arity `n` (used by `apply`). -/
  applications : Option (PLift (ApplicationHeaders runtimeHeader)) := none
  /-- The decrement and deletion steps of `primitives` are the concrete relations (used by
  `persistentDec`). -/
  decrement : Option (PLift (CertiLean.Runtime.DecrementRefinement primitives)) := none
  /-- The release facts of a checked decrement `lean_dec` (used by `checkedDec`): `runtime` is the
  `lean_is_scalar` layer over a base runtime and includes the reference-count layer, the header
  has the release chain at identifiers `ids` whose projection identifiers are `projectionIds`, and
  `program` has their object layout. -/
  release :
    Option
      (PLift
        (∃ (base : Runtime.Interface) (ids : CtorReleaseHeaderClight.Identifiers),
          runtime = IsScalarRuntimeLayer.extend base ∧ RefCountRuntimeLayer.Includes runtime ∧
            Nonempty
              (GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
                LP64ClightContext.context runtimeHeader ids) ∧
            projectionIds = ids.projection ∧
            program.composites ids.projection.objectComposite =
              some ids.projection.objectLayout)) :=
    none
  /-- `runtime` includes the scalar-setter runtime layer of `program` (used by
  `constructorSetters`). -/
  setterLayer : Option (PLift (ScalarSetRuntimeLayer.Includes runtime program)) := none
  /-- The routes of the scalar setters of `program` against `runtimeHeader`, external or Clight1
  (used by `constructorSetters`). -/
  setters : Option (ScalarSetters program runtimeHeader) := none
  /-- `runtime` includes the reference-count runtime layer and `runtimeHeader` has the header
  certificate of the four increment declarations (used by `inc`, in a counted body). -/
  counts :
    Option
      (PLift
        (RefCountRuntimeLayer.Includes runtime ∧
          Nonempty
            (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))) :=
    none
  /-- `runtime` includes the closure runtime layer and `runtimeHeader` has the header certificate
  of `lean_alloc_closure` and `lean_closure_set` (used by `pap`, in a counted body). -/
  closure :
    Option
      (PLift
        (ClosureRuntimeLayer.Includes runtime ∧
          Nonempty
            (PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))) :=
    none
  /-- The arities `arity` of the partial applications of `primitives`: a partial application of
  a function to which `arity` gives `n` allocates the closure of the function at arity `n` (used by
  `pap`). -/
  partialApplications :
    Option
      (Σ' arity : Name → Option Nat,
        PLift
          (∀ functionName n, arity functionName = some n →
            ∀ {values : List CertiLean.Runtime.Value}
              {state state' : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
              primitives.partialApply functionName values state state' result →
                CertiLean.Runtime.PartialApplication functionName n values state state'
                  result)) :=
    none
  /-- The identifiers and Clight definitions of the operations of the `Array` table in `program`
  (used by `arrayCall`). -/
  arrayCallees : Option (ArrayCallees program) := none
  /-- The definition names of `program` are distinct; the profile has the calls of the table of
  the exported `Nat` runtime functions (used by `arrayCall`, by `NatCallOp.checkCall`). -/
  natCalls : Option (PLift ((program.input.definitions.map Prod.fst).Nodup)) := none
  /-- A module `Q` at whose declarations every call of `primitives` with the calls of the `Array`
  table has the result type of its name (`ModuleResultTyped`) (used by `rowCall`). -/
  rowResults :
    Option
      (Σ' Q : List (Decl .impure),
        PLift
          (∀ name arguments state finalState result,
            primitives.withArrayCalls.call name arguments state finalState result →
              ModuleResultTyped Q name result)) :=
    none
  /-- Data identifiers `ids` whose projection identifiers are `projectionIds`, with the header's
  `lean_is_exclusive` chain at them, the object layout of `program` at them, and distinct
  definition names in `program` (used by `isShared`, in a counted body). -/
  exclusive :
    Option
      (Σ' ids : GeneratedMain.DataRuntimeHeaderClight.Identifiers,
        PLift
          (projectionIds = ids.release.projection ∧
            GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate
              LP64ClightContext.context runtimeHeader
              (GeneratedMain.DataRuntimeHeaderClight.exclusiveIdentifiers ids) ∧
            program.composites ids.release.projection.objectComposite =
              some ids.release.projection.objectLayout ∧
            (program.input.definitions.map Prod.fst).Nodup)) :=
    none
  /-- The header certificate of `lean_ctor_set_tag` (used by `setTag`, in a counted body). -/
  setTagHeader :
    Option
      (PLift
        (Nonempty
          (SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))) :=
    none
  /-- The header certificate of `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known` (used by
  `externalDec`, in a counted body at `drops`). -/
  decrementHeader :
    Option
      (PLift
        (Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))) :=
    none
  /-- The definition names of `program` are distinct; the profile has the calls of the exact
  quotients `Nat.divExact` and `Int.divExact` (used by `arrayCall`, by `ExactOp.checkCall`). -/
  exactCalls : Option (PLift ((program.input.definitions.map Prod.fst).Nodup)) := none
  /-- A defined primitive at its checked erased-extern presentation, used only with counts and
  drops. The target carries the semantic call proof. -/
  presentedPrimitive : Option (PresentedPrimitiveTarget program runtime projectionIds primitives) := none
  /-- The runtime tables whose calls a body may have, and the proof that program definitions have
  unique names. -/
  tableCalls : Option (List Source.Model.CallFamily ×
    PLift ((program.input.definitions.map Prod.fst).Nodup)) := none
  /-- A checked scalar wrapper using the external reference-count helper. -/
  mixedDec : Option (PLift (∃ ids : CtorReleaseHeaderClight.Identifiers,
    IsScalarRuntimeLayer.Includes runtime ∧ RefCountRuntimeLayer.Includes runtime ∧
    DecRef.CheckedSite program ids ∧ DecRef.ExternalHeader program ids)) := none

/-! ## The witness -/

/--
`BodyWitness` is the witness of a body, one node per construct: `leaf` for `return x` or
`unreach`, `value` for a `let` of a value, `setters next` for a `let x` of a constructor followed
by its front chain of scalar setters on `x` and a body with the witness `next`, `call i` for a
`let` of a call of the target `i` of the call table, `rc` for a persistent `inc` or `dec`, `cases`
with one witness per alternative, `pap` for a `let` of a partial application, `read next` for a
`let` of a closed constant of the ground statics of the call table, `once i next` for a `let` of
a once read of the target `i` of the once targets, `arrayCall next` for a `let` of a call of an
operation of the `Array` table or of the table of the exported `Nat` runtime functions,
`rowCall i next` for a `let` of a call of the target `i` of the
call table at a name that no declaration of the module has, `isShared next` for a `let` of
`isShared`, `objectSet next` for an `oset`, `setTag next` for a `setTag`,
`apply next` for a `let` of a closure application, and `hole` for a body certified by another
proof.
-/
inductive BodyWitness : Type where
  | hole
  | leaf
  | value (next : BodyWitness)
  | setters (next : BodyWitness)
  | call (index : Nat) (next : BodyWitness)
  | rc (next : BodyWitness)
  | cases (arms : List BodyWitness)
  | pap (next : BodyWitness)
  | read (next : BodyWitness)
  | once (index : Nat) (next : BodyWitness)
  | arrayCall (next : BodyWitness)
  | rowCall (index : Nat) (next : BodyWitness)
  | isShared (next : BodyWitness)
  | objectSet (next : BodyWitness)
  | setTag (next : BodyWitness)
  | apply (next : BodyWitness)
  deriving Inhabited

mutual

/-- The bodies under the `hole` nodes of `witness` in `code`. -/
def BodyWitness.holes : BodyWitness → Code .impure → List (Code .impure)
  | .hole, code => [code]
  | .leaf, _ => []
  | .value next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  | .setters next, code =>
      match code with
      | .let declaration rest =>
          BodyWitness.holes next (ScalarSetChain.strip declaration.fvarId rest)
      | _ => []
  | .call _ next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  | .rc next, code =>
      match code with
      | .inc _ _ _ _ rest => BodyWitness.holes next rest
      | .dec _ _ _ _ _ rest => BodyWitness.holes next rest
      | _ => []
  | .cases arms, code =>
      match code with
      | .cases (.mk _ _ _ alternatives) => BodyWitness.armHoles arms alternatives.toList
      | _ => []
  | .pap next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  | .read next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  | .once _ next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  | .arrayCall next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  | .rowCall _ next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  | .isShared next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  | .objectSet next, code =>
      match code with
      | .oset _ _ _ rest _ => BodyWitness.holes next rest
      | _ => []
  | .setTag next, code =>
      match code with
      | .setTag _ _ rest _ => BodyWitness.holes next rest
      | _ => []
  | .apply next, code =>
      match code with
      | .let _ rest => BodyWitness.holes next rest
      | _ => []
  termination_by structural witness => witness

/-- The bodies under the `hole` nodes of the witnesses `arms` of the alternatives
`alternatives`. -/
def BodyWitness.armHoles : List BodyWitness → List (Alt .impure) → List (Code .impure)
  | arm :: arms, alternative :: alternatives =>
      BodyWitness.holes arm alternative.getCode ++ BodyWitness.armHoles arms alternatives
  | _, _ => []
  termination_by structural arms => arms

end

/-! ## The checks of one node -/

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- The check of a `let` of a value: the value and the type of the `let` have the shape of a
constructor of `CalleeBodyReady`, and the profile has the facts of that constructor. -/
def BodyProfile.checkValue
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .erased =>
      profile.boxHeader.isSome && profile.literal.isSome && Direct.isObjectType declaration.type
  | .lit (.nat literal) =>
      profile.literalHeader.isSome && profile.literal.isSome && decide (literal < UInt32.size) &&
        Direct.isObjectType declaration.type
  | .lit literal => profile.literal.isSome && isScalarLiteral literal
  | .box _ _ =>
      profile.scalarBoxingLayer.isSome && profile.scalarBoxHeader.isSome &&
        profile.boxing.isSome && profile.littleEndian.isSome
  | .ctor info _ =>
      profile.constructorLayer.isSome && profile.setterHeader.isSome &&
        !(info.size = 0 && info.usize = 0 && info.ssize = 0)
  | .oproj _ _ =>
      profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
        profile.composites.isSome && Direct.isObjectType declaration.type
  | .unbox _ =>
      profile.projectionHeader.isSome && profile.emittedProgram.isSome && profile.boxing.isSome &&
        (isConstType ``UInt32 declaration.type || isConstType ``UInt8 declaration.type ||
          isConstType ``UInt16 declaration.type)
  | _ => false

/-- The check of a `let` of a constructor followed by its front chain of scalar setters: the
value is a constructor with a field, and the profile has the facts of `constructorSetters`. -/
def BodyProfile.checkSetters
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .ctor info _ =>
      profile.constructorLayer.isSome && profile.setterHeader.isSome &&
        profile.setterLayer.isSome && profile.setters.isSome && profile.littleEndian.isSome &&
        !(info.size = 0 && info.usize = 0 && info.ssize = 0)
  | _ => false

/-- The check of a `let` of a constructor with no runtime field (`size`, `usize` and `ssize`
zero) and an index below `2 ^ 31` at an object type: the profile has the facts of
`scalarConstructor`. -/
def BodyProfile.checkScalarConstructor
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .ctor info _ =>
      profile.boxHeader.isSome && profile.literal.isSome && info.size == 0 && info.usize == 0 &&
        info.ssize == 0 && decide (info.cidx < 2 ^ 31) &&
        Direct.isObjectType declaration.type
  | _ => false

/-- The check of a `value` node of a witness: `BodyProfile.checkValue` or
`BodyProfile.checkScalarConstructor`. -/
def BodyProfile.checkValueNode
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (declaration : LetDecl .impure) : Bool :=
  profile.checkValue declaration || profile.checkScalarConstructor declaration

section ByteComparisons

attribute [local instance high] EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

attribute [local instance high] identifierEq in
/-- The checks of a call of an ordinary global (`CallLet`) beyond those of every call mode: the
reference mode, the parameters, the global designator and its type, the identifier of the C
name, the parameter count and the result type of the declarations of `P`. The C names are
compared by `decide` of their equality with the instance `EmitC.Utf8.decEq` (their UTF-8 bytes;
it is `instDecidableEqString` by `EmitC.Utf8.decEq_eq`), not by `==`, whose `String` instance at
Lean 4.37 is `Std.PreorderPackage.toBEq` of `String.instLinearOrderPackage`; the void parameter
types are recognized by the UTF-8 bytes of their names (`EmitC.Utf8.Expr.bytesIsVoid`). -/
def CallTarget.checkOrdinary (target : CallTarget program functions) (P : List (Decl .impure))
    (name : Name) (type : Expr) (info : Direct.FunctionInfo) : Bool :=
  decide (info.referenceMode = .ordinary) &&
    info.signature.params.toList.all (fun parameter => !EmitC.Utf8.Expr.bytesIsVoid parameter.type) &&
    (match Direct.functionGlobal info with
      | .ok (.global cName functionSurfaceType) =>
          decide (cName = info.cName) &&
            match ToClight.ofType LP64ClightContext.context functionSurfaceType with
            | .ok functionType =>
                clightTypeBEq functionType (ClightSemantics.functionType target.function)
            | .error _ => false
      | _ => false) &&
    decide (LP64ClightContext.context.identifier info.cName = some target.identifier) &&
    info.signature.params.size == target.function.parameters.length &&
    !target.function.parameters.isEmpty &&
    CallResultType.checkModule P name type

end ByteComparisons

attribute [local instance high] identifierEq in
/-- The checks of a call of the standard extern `cName` (`ExternCallLet`) beyond those of every
call mode: the profile's extern steps, the parameters, the result type of `info`, the
identifier of `cName`, the parameter count, the emitted arguments and the function type, and the
result type of the modeled extern. The void and erased parameter types are recognized by the UTF-8
bytes of their names (`EmitC.Utf8.Expr.bytesIsVoid`, `EmitC.Utf8.Expr.bytesIsErased`). -/
def CallTarget.checkExtern
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (target : CallTarget program functions) (directContext : Direct.Context)
    (P : List (Decl .impure)) (name : Name) (arguments : Array (Arg .impure)) (type : Expr)
    (resultSurfaceType : Surface.CType) (info : Direct.FunctionInfo) (cName : String) : Bool :=
  profile.externCalls.isSome &&
    info.signature.params.toList.all
      (fun parameter =>
        !(EmitC.Utf8.Expr.bytesIsVoid parameter.type || EmitC.Utf8.Expr.bytesIsErased parameter.type)) &&
    (match info.resultType with
      | .ok surfaceType => decide (surfaceType = resultSurfaceType)
      | .error _ => false) &&
    decide (LP64ClightContext.context.identifier cName = some target.identifier) &&
    info.signature.params.size == target.function.parameters.length &&
    CallResultType.checkExtern P name type &&
    match arguments.toList.mapM (Direct.emitArg directContext) with
    | .ok surfaceArguments =>
        match ToClight.ofType LP64ClightContext.context
            (.function resultSurfaceType
              (surfaceArguments.map fun argument => argument.typeOf.decayArgument)) with
        | .ok functionType =>
            clightTypeBEq functionType (ClightSemantics.functionType target.function)
        | .error _ => false
    | .error _ => false

/-- Under every profile, `CallTarget.checkExtern` is `false` for every call whose name and type
`CallResultType.checkExtern` rejects, in particular for every extern without a header row that
is neither a `Nat` comparison of the contract registry nor an extern with a `Nat` or `Int` object
result (`CallResultType.natObjectNames`) nor an `ofNat` extern
(`CallResultType.checkExtern_eq_false_of_rowOf?`). -/
theorem CallTarget.checkExtern_eq_false
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (target : CallTarget program functions) (directContext : Direct.Context)
    {P : List (Decl .impure)} {name : Name} (arguments : Array (Arg .impure)) {type : Expr}
    (resultSurfaceType : Surface.CType) (info : Direct.FunctionInfo) (cName : String)
    (rejected : CallResultType.checkExtern P name type = false) :
    CallTarget.checkExtern profile target directContext P name arguments type resultSurfaceType
      info cName = false := by
  simp [CallTarget.checkExtern, EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, rejected]

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

attribute [local instance high] identifierEq in
/-- The shared call check. The client must justify the argument setup accepted by
`accept` separately, for the call mode found in the emitter's function table. -/
def BodyModule.checkCallUsing (accept : Direct.FunctionInfo → List (Arg .impure) → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : Direct.Context) (caller : Clight.Function) (index : Nat)
    (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match module.targets[index]? with
      | some target =>
          match Direct.ofImpureType? declaration.type with
          | some resultSurfaceType =>
              match ToClight.ofType LP64ClightContext.context resultSurfaceType with
              | .ok returnType =>
                  match Direct.requireFunction directContext name with
                  | .ok info =>
                      target.name == name &&
                        !Direct.isTailCall directContext (.let declaration next) &&
                        decide
                          (target.identifier ∉
                            (caller.parameters ++ caller.variables).map Prod.fst) &&
                        CallArgumentTypes.check directContext arguments.toList
                          (target.function.parameters.map Prod.snd) &&
                        clightTypeBEq returnType target.function.returnType &&
                        CallParameterTypes.checkModule directContext P name
                          arguments.toList &&
                        accept info arguments.toList &&
                        match info.callMode with
                        | .ordinary => target.checkOrdinary P name declaration.type info
                        | .standardExtern cName =>
                            target.checkExtern profile directContext P name arguments
                              declaration.type resultSurfaceType info cName
                        | _ => false
                  | .error _ => false
              | .error _ => false
          | none => false
      | none => false
  | _ => false

/-- The check of a `let` of a call of the target `index` of the call table, followed by `next`, in
the function `caller` under the emitter context `directContext`: the
value is the full application of the target's name, and the `let` is not a self tail call (the
callee may be the current function); the target's identifier is
not a parameter or variable of the caller; the arguments are variables with the parameter types
of the target's function and of every declaration of `P` with that name; the `let`'s type emits
to a Surface C type translating to the function's return type; and the emitter's function table
calls the name as an ordinary global (`CallTarget.checkOrdinary`) or as a standard extern
(`CallTarget.checkExtern`). The names are compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`). -/
def BodyModule.checkCallAt
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : Direct.Context) (caller : Clight.Function) (index : Nat)
    (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  module.checkCallUsing (fun _ args => args.all isVariableArgument) profile P directContext
    caller index declaration next

/-- `BodyModule.checkCallAt` in the generated function of `callee`, under its emitter context. -/
def BodyModule.checkCall
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (index : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  module.checkCallAt profile P callee.directContext callee.lowered.function index declaration next

/-- The check of a `let` of an ordinary call of the target `index` of the call table, followed by
`next`, in the generated function of `callee`, at the arguments that the C function of the target
takes (`BodyModule.checkPresentCallAt`, under the emitter context of `callee`), when the name of
`callee` is the name of a declaration of `P` and the called name is not that name. The names are
compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def BodyModule.checkMemberCall (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (index : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  module.checkPresentCallAt P callee.directContext callee.lowered.function index declaration next &&
    (match declaration.value with
      | .fap name _ => !(name == callee.directContext.currentFunction)
      | _ => false) &&
    P.any fun d => d.name == callee.directContext.currentFunction

end ByteComparisons

/-- The check of a `cases` on `discriminant` with the alternatives `alternatives`: the
discriminant has the type `UInt8`, and when the emitter lowers the alternatives to a C `switch`,
a type that emits to `uint8_t`. -/
def checkCases (callee : JoinedCallee program runtime) (discriminant : FVarId)
    (alternatives : List (Alt .impure)) : Bool :=
  match callee.directContext.localType discriminant with
  | some type =>
      match caseAlternativesUseSwitch alternatives with
      | true =>
          match Direct.ofImpureType? type with
          | some .uint8 => true
          | _ => false
      | false => isConstType ``UInt8 type
  | none => false

attribute [local instance high] identifierEq in
/-- `localAbsent identifier? function`: the identifier `identifier?` exists and is not a
parameter or an automatic variable of `function`. -/
def localAbsent (identifier? : Option Clight.Ident) (function : Clight.Function) : Bool :=
  match identifier? with
  | some identifier =>
      decide (identifier ∉ (function.parameters ++ function.variables).map Prod.fst)
  | none => false

/-- `papSourceCheck info`: the result and argument types of the emitted C function `info` emit,
its C name has an LP64 identifier, and its C function type translates. -/
def papSourceCheck (info : Direct.FunctionInfo) : Bool :=
  match info.resultType, info.argumentTypes with
  | .ok resultType, .ok argumentTypes =>
      (LP64ClightContext.context.identifier info.cName).isSome &&
        match ToClight.ofType LP64ClightContext.context (.function resultType argumentTypes) with
        | .ok _ => true
        | .error _ => false
  | _, _ => false

/-- The check of a `let` of a partial application `pap f ys` in a counted body: the profile has
the closure layer and header (`closure`); the `let` has an object type and its arguments are
variables, or the profile has the header of `lean_box` (`boxHeader`), which EmitC calls as
`lean_box(0)` for an erased argument; neither `lean_alloc_closure` nor `lean_closure_set` is a
local of the callee's function; the emitter's function table has `f`, whose emitted C function checks
(`papSourceCheck`), whose arity is below `2 ^ 16` and above the number of arguments, and to which
the arities of the profile's partial applications (`partialApplications`) give that arity. -/
def BodyProfile.checkPap
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (callee : JoinedCallee program runtime) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .pap functionName arguments =>
      profile.closure.isSome && Direct.isObjectType declaration.type &&
        (arguments.toList.all isVariableArgument || profile.boxHeader.isSome) &&
        localAbsent
          (LP64ClightContext.context.identifier PartialApplicationHeaderClight.allocationName)
          callee.lowered.function &&
        localAbsent
          (LP64ClightContext.context.identifier PartialApplicationHeaderClight.setterName)
          callee.lowered.function &&
        match Direct.requireFunction callee.directContext functionName with
        | .ok info =>
            papSourceCheck info && decide (info.signature.params.size < 2 ^ 16) &&
              decide (arguments.size < info.signature.params.size) &&
              match profile.partialApplications with
              | some ⟨arity, _⟩ => arity functionName == some info.signature.params.size
              | none => false
        | .error _ => false
  | _ => false

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq identifierEq

/-- The check of a `let` of a ground read in a body of `callee`: the value is a closed constant
`fap g #[]` at an object type; `g` is not the current function; the emitter's function table has
`g` as an ordinary declaration with no parameter, a reference mode other than `closedTerm`
(`simpleGround` or `ordinary`) and a signature at an object type, whose C name has an LP64
identifier that is not a parameter or variable of the callee's function; and the pair of `g` and
that identifier is an entry of `module.statics`. The names are compared by the UTF-8 bytes of
their components (`EmitC.Utf8.Name.bytesBEq`). -/
def BodyModule.checkGroundRead (module : BodyModule program functions)
    (callee : JoinedCallee program runtime) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match Direct.requireFunction callee.directContext name with
      | .ok info =>
          match info.callMode with
          | .ordinary =>
              match LP64ClightContext.context.identifier info.cName with
              | some identifier =>
                  arguments.isEmpty && Direct.isObjectType declaration.type &&
                    !(callee.directContext.currentFunction == name) &&
                    decide (info.referenceMode ≠ .closedTerm) &&
                    info.signature.params.isEmpty &&
                    Direct.isObjectType info.signature.type &&
                    decide
                      (identifier ∉
                        (callee.lowered.function.parameters ++
                          callee.lowered.function.variables).map Prod.fst) &&
                    decide ((name, identifier) ∈ module.statics)
              | none => false
          | _ => false
      | .error _ => false
  | _ => false

/-- The check of a `let` of a ground read in a body with emitter context `context`
and Clight function `function`: the value is a closed constant
`fap g #[]` at an object type; `g` is not the current function; the emitter's function table has
`g` as an ordinary declaration with no parameter, a reference mode other than `closedTerm`
(`simpleGround` or `ordinary`) and a signature at an object type, whose C name has an LP64
identifier that is not a parameter or variable of `function`; and the pair of `g` and
that identifier is an entry of `module.statics`. The names are compared by the UTF-8 bytes of
their components (`EmitC.Utf8.Name.bytesBEq`). -/
def BodyModule.checkGroundReadAt (module : BodyModule program functions)
    (context : Direct.Context) (function : Clight.Function) (declaration : LetDecl .impure) :
    Bool :=
  match declaration.value with
  | .fap name arguments =>
      match Direct.requireFunction context name with
      | .ok info =>
          match info.callMode with
          | .ordinary =>
              match LP64ClightContext.context.identifier info.cName with
              | some identifier =>
                  arguments.isEmpty && Direct.isObjectType declaration.type &&
                    !(context.currentFunction == name) &&
                    decide (info.referenceMode ≠ .closedTerm) &&
                    info.signature.params.isEmpty &&
                    Direct.isObjectType info.signature.type &&
                    decide
                      (identifier ∉
                        (function.parameters ++
                          function.variables).map Prod.fst) &&
                    decide ((name, identifier) ∈ module.statics)
              | none => false
          | _ => false
      | .error _ => false
  | _ => false

/-- The check of a `let` of a scalar ground read in a body with the emitter context `context` and
the Clight function `function`: the value is a closed constant `fap g #[]` at an IR type that
emits as a surface type (`Direct.ofImpureType`) that lowers to a Clight type (`ToClight.ofType`);
`g` is not the current function; the emitter's function table has `g` as an ordinary declaration
with no parameter in the `ordinary` reference mode, whose signature is at the constant type of the
`let` (`isConstType`) and whose C name has an LP64 identifier that is not a parameter or variable
of `function`; and the pair of `g` and that identifier is an entry of `module.statics`. The names
are compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def BodyModule.checkScalarGroundReadAt (module : BodyModule program functions)
    (context : Direct.Context) (function : Clight.Function) (declaration : LetDecl .impure) :
    Bool :=
  match declaration.value with
  | .fap name arguments =>
      match Direct.requireFunction context name with
      | .ok info =>
          match info.callMode with
          | .ordinary =>
              match info.referenceMode with
              | .ordinary =>
                  match info.signature.type with
                  | .const typeName [] =>
                      match LP64ClightContext.context.identifier info.cName with
                      | some identifier =>
                          match Direct.ofImpureType declaration.type with
                          | .ok surface =>
                              match ToClight.ofType LP64ClightContext.context surface with
                              | .ok _ =>
                                  arguments.isEmpty &&
                                    !(context.currentFunction == name) &&
                                    info.signature.params.isEmpty &&
                                    isConstType typeName declaration.type &&
                                    decide
                                      (identifier ∉
                                        (function.parameters ++ function.variables).map
                                          Prod.fst) &&
                                    decide ((name, identifier) ∈ module.statics)
                              | .error _ => false
                          | .error _ => false
                      | none => false
                  | _ => false
              | _ => false
          | _ => false
      | .error _ => false
  | _ => false

/-- The check of a `let` of a scalar ground read in a body of `callee`:
`BodyModule.checkScalarGroundReadAt` at the emitter context and the lowered function of
`callee`. -/
def BodyModule.checkScalarGroundRead (module : BodyModule program functions)
    (callee : JoinedCallee program runtime) (declaration : LetDecl .impure) : Bool :=
  module.checkScalarGroundReadAt callee.directContext callee.lowered.function declaration

/-- The check of a `let` of a read of a static in a body of `callee`: a ground read
(`checkGroundRead`) or a scalar ground read (`checkScalarGroundRead`). -/
def BodyModule.checkStaticRead (module : BodyModule program functions)
    (callee : JoinedCallee program runtime) (declaration : LetDecl .impure) : Bool :=
  module.checkGroundRead callee declaration || module.checkScalarGroundRead callee declaration

end ByteComparisons

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq EmitC.Utf8.Name.bytesDecEq

attribute [local instance high] identifierEq in
/-- The check of a `let` of a once read in the Clight function `function` under the emitter
context `context` against the once target `index` of `module`: the value is the closed term of the
target applied to no argument, at the IR type of the target; it is not the current function; the
emitter's function table has it as an ordinary declaration with no parameter and the reference mode
`closedTerm`, whose C names `c`, `c_once` and `_init_c` have the LP64 identifiers of the target's
slot, cell and initializer; and none of these and the once read is a parameter or variable of
`function`. The names are compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`, `EmitC.Utf8.Name.bytesDecEq`).
-/
def BodyModule.checkOnceReadAt (module : BodyModule program functions)
    (context : Direct.Context) (function : Clight.Function) (index : Nat)
    (declaration : LetDecl .impure) : Bool :=
  match module.onces[index]? with
  | some target =>
      match declaration.value with
      | .fap name arguments =>
          match Direct.requireFunction context name with
          | .ok info =>
              match info.callMode with
              | .ordinary =>
                  decide (name = target.name) && arguments.isEmpty &&
                    isConstType target.typeName declaration.type &&
                    !(context.currentFunction == name) &&
                    decide (info.referenceMode = .closedTerm) && info.signature.params.isEmpty &&
                    decide (LP64ClightContext.context.identifier info.cName = some target.slot) &&
                    decide (LP64ClightContext.context.identifier (info.cName ++ "_once") =
                      some target.cell) &&
                    decide (LP64ClightContext.context.identifier info.initName =
                      some target.init) &&
                    [target.ids.once, target.slot, target.cell, target.init].all
                      fun identifier =>
                        decide
                          (identifier ∉
                            (function.parameters ++ function.variables).map Prod.fst)
              | _ => false
          | .error _ => false
      | _ => false
  | none => false

/-- The check of a `let` of a once read in a body of `callee` against the once target `index` of
`module`: `checkOnceReadAt` at the emitter context and the function of `callee`. -/
def BodyModule.checkOnceRead (module : BodyModule program functions)
    (callee : JoinedCallee program runtime) (index : Nat) (declaration : LetDecl .impure) :
    Bool :=
  module.checkOnceReadAt callee.directContext callee.lowered.function index declaration

end ByteComparisons

/-- `profile.checkArrayCall callee P declaration next`: the profile has the modeled extern steps,
and it has the callees of the `Array` table and the `let` passes `ArrayCallees.checkCall` before
`next`, or it has the calls of the table of the exported `Nat` runtime functions
(`BodyProfile.natCalls`) and the `let` passes `NatCallOp.checkCall`, or it has the calls of the
exact quotients (`BodyProfile.exactCalls`) and the `let` passes `ExactOp.checkCall`, or it has the
calls of runtime tables (`BodyProfile.tableCalls`) and the `let` passes the check of one of them
(`checkFamilyCall`). -/
def BodyProfile.checkArrayCall
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (callee : JoinedCallee program runtime) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  profile.externCalls.isSome &&
    ((match profile.arrayCallees with
      | some callees => callees.checkCall callee P declaration next
      | none => false) ||
      profile.natCalls.isSome &&
        Source.Model.NatCallOp.checkCall program callee P declaration next ||
      profile.exactCalls.isSome &&
        Source.Model.ExactOp.checkCall program callee P declaration next ||
      checkFamilyCall (profile.tableCalls.map Prod.fst) callee P declaration next)

/-- Preserve the table-call check and also accept a proof-bearing presented target only
for a counted body with checked drops. -/
def BodyProfile.checkArrayCallWithPresented
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (counted drops : Bool)
    (callee : JoinedCallee program runtime) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  profile.checkArrayCall callee P declaration next ||
    (counted && drops &&
      match profile.presentedPrimitive.map (·.data) with
      | some target => target.checkCall callee P declaration next
      | none => false)

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- `module.checkRowCall profile P callee index declaration next`: the profile has the result
types `rowResults` of a module `Q`, the `let` calls a name that no declaration of `P` has and that
the emitter's function table calls as an ordinary global, and the `let` passes
`BodyModule.checkCall` at the module `Q`. The names are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesBEq`). -/
def BodyModule.checkRowCall
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (index : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  match profile.rowResults, declaration.value with
  | some rows, .fap name _ =>
      P.all (fun d => !(d.name == name)) &&
        (match Direct.requireFunction callee.directContext name with
          | .ok info => (info.callMode matches .ordinary)
          | .error _ => false) &&
        module.checkCall profile rows.1 callee index declaration next
  | _, _ => false

end ByteComparisons

/-- The check of a `let c := isShared x` in a counted body: the profile has the exclusivity chain
(`exclusive`) and the type of `c` is `UInt8`. -/
def BodyProfile.checkIsShared
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .isShared _ => profile.exclusive.isSome && isConstType ``UInt8 declaration.type
  | _ => false

/-- The check of an `oset x[i] := y` in a counted body: the profile has the constructor layer
(`constructorLayer`) and the header's `lean_ctor_set` declaration (`setterHeader`). -/
def BodyProfile.checkObjectSet
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives) : Bool :=
  profile.constructorLayer.isSome && profile.setterHeader.isSome

/-- The check of a `setTag x c` in a counted body: the profile has the scalar-setter layer
(`setterLayer`) and the header's `lean_ctor_set_tag` declaration (`setTagHeader`). -/
def BodyProfile.checkSetTag
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives) : Bool :=
  profile.setterLayer.isSome && profile.setTagHeader.isSome

/-! ## The check of a body -/

mutual

/-- `module.checkBody profile P callee counted drops applies witness code`: the witness
`witness` matches the body `code` node by node, and every node passes its check; a `hole` passes. An
`rc` node takes a
persistent `inc`, a persistent `dec` when the profile has the decrement steps, and, when `counted`
holds, a nonpersistent `inc` by at most `0x10000` when the profile has `counts`; when `drops`
and `counted` hold, a nonpersistent `dec` of count `1` without objects, checked when the profile
has `release`, and checked or not when the profile has `counts` and `decrementHeader` (the external
`lean_dec`). An `apply` node, only when `applies` holds, takes a `let` of a closure application
(`checkApply`) when the profile has `applications`. -/
def BodyModule.checkBody
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (counted drops applies : Bool) :
    BodyWitness → Code .impure → Bool
  | .hole, _ => true
  | .leaf, code =>
      match code with
      | .return _ => true
      | .unreach _ => profile.unreachableHeader.isSome
      | _ => false
  | .value next, code =>
      match code with
      | .let declaration rest =>
          profile.checkValueNode declaration &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .setters next, code =>
      match code with
      | .let declaration rest =>
          profile.checkSetters declaration &&
            BodyModule.checkBody profile module P callee counted drops applies next
              (ScalarSetChain.strip declaration.fvarId rest)
      | _ => false
  | .call index next, code =>
      match code with
      | .let declaration rest =>
          (module.checkCall profile P callee index declaration rest ||
              module.checkMemberCall P callee index declaration rest) &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .rc next, code =>
      match code with
      | .inc _ count _ persistent rest =>
          (persistent || counted && profile.counts.isSome && decide (count ≤ 0x10000)) &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | .dec _ count check persistent objects rest =>
          (persistent && profile.decrement.isSome ||
            drops && counted && !persistent && count == 1 && check && objects.isNone &&
              (profile.release.isSome || profile.mixedDec.isSome) && profile.decrement.isSome ||
            drops && counted && !persistent && count == 1 && objects.isNone &&
              profile.counts.isSome && profile.decrementHeader.isSome &&
                profile.decrement.isSome) &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .cases arms, code =>
      match code with
      | .cases (.mk _ _ discriminant alternatives) =>
          checkCases callee discriminant alternatives.toList &&
            BodyModule.checkArms profile module P callee counted drops applies arms
              alternatives.toList
      | _ => false
  | .pap next, code =>
      match code with
      | .let declaration rest =>
          counted && profile.checkPap callee declaration &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .read next, code =>
      match code with
      | .let declaration rest =>
          module.checkStaticRead callee declaration &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .once index next, code =>
      match code with
      | .let declaration rest =>
          module.checkOnceRead callee index declaration &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .arrayCall next, code =>
      match code with
      | .let declaration rest =>
          profile.checkArrayCallWithPresented counted drops callee P declaration rest &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .rowCall index next, code =>
      match code with
      | .let declaration rest =>
          module.checkRowCall profile P callee index declaration rest &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .isShared next, code =>
      match code with
      | .let declaration rest =>
          counted && profile.checkIsShared declaration &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .objectSet next, code =>
      match code with
      | .oset _ _ _ rest _ =>
          counted && profile.checkObjectSet &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .setTag next, code =>
      match code with
      | .setTag _ _ rest _ =>
          counted && profile.checkSetTag &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  | .apply next, code =>
      match code with
      | .let declaration rest =>
          applies && profile.applications.isSome &&
            checkApply profile.boxHeader.isSome callee.directContext declaration &&
            BodyModule.checkBody profile module P callee counted drops applies next rest
      | _ => false
  termination_by structural witness => witness

/-- `module.checkArms profile P callee counted drops applies arms alternatives`: one witness of
`arms` for
each alternative of `alternatives`, in order, and each passes `BodyModule.checkBody`. -/
def BodyModule.checkArms
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (counted drops applies : Bool) :
    List BodyWitness → List (Alt .impure) → Bool
  | [], [] => true
  | arm :: arms, alternative :: alternatives =>
      BodyModule.checkBody profile module P callee counted drops applies arm alternative.getCode &&
        BodyModule.checkArms profile module P callee counted drops applies arms alternatives
  | _, _ => false
  termination_by structural arms => arms

end

/-- `module.checkAtWith profile P callee counted drops witness code` is `BodyModule.checkBody` at
`applies = false`: no `apply` node. -/
def BodyModule.checkAtWith
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (counted drops : Bool) :
    BodyWitness → Code .impure → Bool :=
  module.checkBody profile P callee counted drops false

/-- `module.checkArmsAtWith profile P callee counted drops arms alternatives` is
`BodyModule.checkArms` at `applies = false`. -/
def BodyModule.checkArmsAtWith
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (counted drops : Bool) :
    List BodyWitness → List (Alt .impure) → Bool :=
  module.checkArms profile P callee counted drops false

/-- `module.checkAt profile P callee counted witness code` is `BodyModule.checkAtWith` at
`drops = false`: its `rc` nodes take no nonpersistent `dec`. -/
def BodyModule.checkAt
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (counted : Bool) :
    BodyWitness → Code .impure → Bool :=
  module.checkAtWith profile P callee counted false

/-- `module.checkArmsAt profile P callee counted arms alternatives` is
`BodyModule.checkArmsAtWith` at `drops = false`. -/
def BodyModule.checkArmsAt
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (counted : Bool) :
    List BodyWitness → List (Alt .impure) → Bool :=
  module.checkArmsAtWith profile P callee counted false

/-- `module.check profile P callee witness code` is `BodyModule.checkAt` at `counted = false`: its
`rc` nodes take persistent `inc` and `dec` only. -/
def BodyModule.check
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) : BodyWitness → Code .impure → Bool :=
  module.checkAt profile P callee false

/-- `module.validateAtWith profile P callee counted drops witness code`: the witness has no hole
in `code` and passes `BodyModule.checkAtWith` at `counted` and `drops`. -/
def BodyModule.validateAtWith
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (counted drops : Bool) (witness : BodyWitness)
    (code : Code .impure) : Bool :=
  module.checkAtWith profile P callee counted drops witness code && (witness.holes code).isEmpty

/-- `module.validateApplied profile P callee witness code`: the witness has no hole in `code` and
passes `BodyModule.checkBody` at `counted = true`, `drops = false` and `applies = true`. -/
def BodyModule.validateApplied
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (witness : BodyWitness) (code : Code .impure) :
    Bool :=
  module.checkBody profile P callee true false true witness code && (witness.holes code).isEmpty

/-- `module.validateAt profile P callee counted witness code` is `BodyModule.validateAtWith` at
`drops = false`: the witness has no hole in `code` and passes `BodyModule.checkAt` at
`counted`. -/
def BodyModule.validateAt
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (counted : Bool) (witness : BodyWitness)
    (code : Code .impure) : Bool :=
  module.validateAtWith profile P callee counted false witness code

/-- `module.validate profile P callee witness code` is `BodyModule.validateAt` at
`counted = false`: the witness has no hole in `code` and passes `BodyModule.check`. -/
def BodyModule.validate
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (witness : BodyWitness) (code : Code .impure) :
    Bool :=
  module.validateAt profile P callee false witness code

/-- `BodyModule.checkAt` rejects every nonpersistent `dec`, at every count `n`, check flag and
known layout, at both values of `counted`: the `rc` node takes a `dec` only when it is persistent.
`LCNF.EmitC` emits only `n = 1` (`emitDec` asserts `n == 1`), and a nonpersistent `dec` with
`n ≠ 1` reaches no certified body. -/
theorem BodyModule.checkAt_rc_dec_nonpersistent
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (counted : Bool) (next : BodyWitness)
    (objectId : FVarId) (count : Nat) (check : Bool) (objects : Option Nat)
    (rest : Code .impure) :
    module.checkAt profile P callee counted (.rc next)
      (.dec objectId count check false objects rest) = false := by
  simp [BodyModule.checkAt, BodyModule.checkAtWith, BodyModule.checkBody]

end

/-! ## Soundness -/

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {counted : Bool}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails drops applies : Bool}

/-- `BodyProfile.checkValue` is sound: a `let` of a value that passes the check, followed by a
certified body, is certified. -/
theorem BodyProfile.checkValue_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkValue declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyProfile.checkValue at checked
  split at checked
  · rename_i valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨⟨boxHeader⟩⟩, _⟩, ⟨⟨literal⟩, _⟩⟩, objectType⟩ := checked
    exact .erased boxHeader literal valueShape objectType nextReady
  · rename_i literal valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨literalHeader⟩⟩, _⟩, ⟨⟨refinement⟩, _⟩⟩, range⟩, objectType⟩ := checked
    exact .natural literalHeader refinement valueShape range objectType nextReady
  · rename_i literal _ valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨refinement⟩, _⟩, scalar⟩ := checked
    exact .scalarLiteral refinement valueShape (isScalarLiteral_sound scalar) nextReady
  · rename_i valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨⟨includes⟩, _⟩, ⟨⟨scalarBoxHeader⟩, _⟩⟩, ⟨⟨boxing⟩, _⟩⟩, ⟨⟨littleEndian⟩, _⟩⟩ :=
      checked
    exact .box includes (fun type => Classical.choice (scalarBoxHeader type)) boxing littleEndian
      valueShape nextReady
  · rename_i info _ valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨includes⟩, _⟩, ⟨⟨⟨setterHeader⟩⟩, _⟩⟩, reference⟩ := checked
    exact .constructor includes setterHeader valueShape
      (fun both => by rw [both] at reference; cases reference) nextReady
  · rename_i valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩, objectType⟩ :=
      checked
    exact .projection projectionIds_eq certificate composites_eq valueShape objectType nextReady
  · rename_i valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨boxing⟩, _⟩⟩, declarationType⟩ :=
      checked
    simp only [Bool.or_eq_true] at declarationType
    rcases declarationType with (uint32 | uint8) | uint16
    · exact .unboxUInt32 projectionIds_eq certificate boxing valueShape
        (eq_of_isConstType uint32) nextReady
    · exact .unboxNarrow projectionIds_eq certificate boxing valueShape
        (by rw [eq_of_isConstType uint8]; exact .uint8) nextReady
    · exact .unboxNarrow projectionIds_eq certificate boxing valueShape
        (by rw [eq_of_isConstType uint16]; exact .uint16) nextReady
  · cases checked

/-- `BodyProfile.checkScalarConstructor` is sound: a `let` of a constructor that passes the
check, followed by a certified body, is certified. -/
theorem BodyProfile.checkScalarConstructor_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkScalarConstructor declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyProfile.checkScalarConstructor at checked
  split at checked
  · rename_i info _ valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq, decide_eq_true_eq]
      at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨boxHeader⟩⟩, _⟩, ⟨⟨literal⟩, _⟩⟩, size⟩, usize⟩, ssize⟩, fit⟩, objectType⟩ :=
      checked
    exact .scalarConstructor boxHeader literal valueShape ⟨size, usize, ssize⟩ fit objectType
      nextReady
  · cases checked

/-- `BodyProfile.checkValueNode` is sound: a `let` of a value that passes the check, followed by a
certified body, is certified. -/
theorem BodyProfile.checkValueNode_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkValueNode declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyProfile.checkValueNode at checked
  rcases Bool.or_eq_true_iff.mp checked with value | scalarConstructor
  · exact BodyProfile.checkValue_sound value nextReady
  · exact BodyProfile.checkScalarConstructor_sound scalarConstructor nextReady

/-- `BodyProfile.checkSetters` is sound: a `let x` of a constructor that passes the check, whose
code after the front chain of scalar setters on `x` is certified, is certified. -/
theorem BodyProfile.checkSetters_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkSetters declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (ScalarSetChain.strip declaration.fvarId next)) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyProfile.checkSetters at checked
  split at checked
  · rename_i info _ valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨includes⟩, _⟩, ⟨⟨⟨setterHeader⟩⟩, _⟩⟩, ⟨⟨setterIncludes⟩, _⟩⟩,
      ⟨setters, _⟩⟩, ⟨⟨littleEndian⟩, _⟩⟩, reference⟩ := checked
    exact .constructorSetters includes setterIncludes setterHeader setters littleEndian
      valueShape (fun both => by rw [both] at reference; cases reference) nextReady
  · cases checked

/-- A checked call has the selected target, argument and result types, and passes
the client's setup test on the very function information used by the emitter. -/
theorem BodyModule.checkCallUsing_elim
    {accept : Direct.FunctionInfo → List (Arg .impure) → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {index : Nat}
    {directContext : Direct.Context} {caller : Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {motive : Prop}
    (checked : module.checkCallUsing accept profile P directContext caller index declaration next = true)
    (ordinary :
      ∀ call : CallLet program directContext caller functions declaration,
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList =
            true →
          accept call.info call.arguments.toList = true →
          CallResultType.checkModule P call.name declaration.type = true → motive)
    (extern :
      ∀ call :
          ExternCallLet program directContext caller functions declaration,
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList =
            true →
          accept call.info call.arguments.toList = true →
          (∀ arguments state finalState result,
            primitives.call call.name arguments state finalState result →
              Source.Model.Prim call.name arguments state finalState result) →
          CallResultType.checkExtern P call.name declaration.type = true → motive) :
    motive := by
  unfold BodyModule.checkCallUsing at checked
  rw [identifierEq_eq] at checked
  rw [EmitC.Utf8.Name.bytesBEq_eq] at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i target _
      split at checked
      · rename_i resultSurfaceType emitted
        split at checked
        · rename_i returnType translated
          split at checked
          · rename_i info required
            simp only [Bool.and_eq_true] at checked
            obtain ⟨⟨⟨⟨⟨⟨⟨named, _⟩, absent⟩, argumentTypes⟩, returnTypes⟩,
              parameterTypes⟩, variables⟩, modeChecked⟩ := checked
            have named : target.name = name := beq_iff_eq.mp named
            have resultEmission : Direct.ofImpureType declaration.type = .ok resultSurfaceType := by
              unfold Direct.ofImpureType
              rw [emitted]
            have resultTranslation :
                ToClight.ofType LP64ClightContext.context resultSurfaceType =
                  .ok target.function.returnType := by
              rw [translated, eq_of_clightTypeBEq _ _ returnTypes]
            have functionLookup : functions name = some target.function := by
              rw [← named]
              exact target.functionLookup
            split at modeChecked
            · rename_i mode
              unfold CallTarget.checkOrdinary at modeChecked
              rw [identifierEq_eq] at modeChecked
              simp only [Bool.and_eq_true, EmitC.Utf8.Expr.bytesIsVoid_eq] at modeChecked
              obtain ⟨⟨⟨⟨⟨⟨referenceMode, present⟩, global⟩, resolution⟩, count⟩, nonempty⟩,
                resultType⟩ := modeChecked
              split at global
              · rename_i cName functionSurfaceType globalEmission
                simp only [Bool.and_eq_true] at global
                obtain ⟨sameName, functionTypes⟩ := global
                split at functionTypes
                · rename_i functionType functionTranslation
                  rw [EmitC.Utf8.decEq_eq] at sameName
                  have sameName : cName = info.cName := of_decide_eq_true sameName
                  subst sameName
                  exact ordinary
                    { name := name
                      arguments := arguments
                      value_eq := valueShape
                      identifier := target.identifier
                      function := target.function
                      functionLookup := functionLookup
                      member := target.member
                      definitionNamesNodup := target.definitionNamesNodup
                      identifierAbsent := of_decide_eq_true absent
                      argumentTypes := CallArgumentTypes.of_check _ _ argumentTypes
                      resultSurfaceType := resultSurfaceType
                      resultEmission := resultEmission
                      resultTranslation := resultTranslation
                      info := info
                      infoRequired := required
                      callMode := mode
                      referenceMode := of_decide_eq_true referenceMode
                      parametersPresent := fun parameter member => by
                        simpa using List.all_eq_true.mp present parameter member
                      functionSurfaceType := functionSurfaceType
                      globalEmission := globalEmission
                      identifierResolution := of_decide_eq_true resolution
                      functionTypeTranslation := by
                        rw [functionTranslation, eq_of_clightTypeBEq _ _ functionTypes]
                      parameterCount := beq_iff_eq.mp count
                      parametersNonempty := by
                        intro empty
                        rw [empty] at nonempty
                        cases nonempty }
                    parameterTypes variables resultType
                · cases functionTypes
              · cases global
            · rename_i cName mode
              unfold CallTarget.checkExtern at modeChecked
              rw [identifierEq_eq] at modeChecked
              simp only [Bool.and_eq_true, Option.isSome_iff_exists] at modeChecked
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨externCalls⟩, _⟩, present⟩, infoResult⟩, resolution⟩, count⟩,
                resultType⟩, emission⟩ := modeChecked
              split at infoResult
              · rename_i surfaceType infoResultType
                have same : surfaceType = resultSurfaceType := of_decide_eq_true infoResult
                subst same
                split at emission
                · rename_i surfaceArguments argumentsEmission
                  split at emission
                  · rename_i functionType functionTranslation
                    exact extern
                      { name := name
                        arguments := arguments
                        value_eq := valueShape
                        identifier := target.identifier
                        function := target.function
                        functionLookup := functionLookup
                        member := target.member
                        definitionNamesNodup := target.definitionNamesNodup
                        identifierAbsent := of_decide_eq_true absent
                        argumentTypes := CallArgumentTypes.of_check _ _ argumentTypes
                        resultSurfaceType := surfaceType
                        resultEmission := resultEmission
                        resultTranslation := resultTranslation
                        info := info
                        infoRequired := required
                        cName := cName
                        callMode := mode
                        parametersPresent := fun parameter member => by
                          simpa [EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq] using
                            List.all_eq_true.mp present parameter member
                        surfaceArguments := surfaceArguments
                        argumentsEmission := argumentsEmission
                        infoResult := infoResultType
                        identifierResolution := of_decide_eq_true resolution
                        functionTypeTranslation := by
                          rw [functionTranslation, eq_of_clightTypeBEq _ _ emission]
                        parameterCount := beq_iff_eq.mp count }
                      parameterTypes variables (externCalls name) resultType
                  · cases emission
                · cases emission
              · cases infoResult
            · cases modeChecked
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- **The facts of a checked call.** A `let` of a call that passes `BodyModule.checkCallAt` in the
function `caller` under the emitter context `directContext` is a
call of a module declaration (`CallLet`) with variable arguments of the parameter types and the
result type of the declarations of `P` with its name, or a call of a modeled extern
(`ExternCallLet`) with variable arguments of those parameter types, extern steps of the
primitives and the result type of the extern: every `motive` that follows from both holds. -/
theorem BodyModule.checkCallAt_elim
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {index : Nat}
    {directContext : Direct.Context} {caller : Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {motive : Prop}
    (checked : module.checkCallAt profile P directContext caller index declaration next = true)
    (ordinary :
      ∀ call : CallLet program directContext caller functions declaration,
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList =
            true →
          (∀ argument ∈ call.arguments.toList, argument ≠ .erased) →
          CallResultType.checkModule P call.name declaration.type = true → motive)
    (extern :
      ∀ call :
          ExternCallLet program directContext caller functions declaration,
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList =
            true →
          (∀ argument ∈ call.arguments.toList, argument ≠ .erased) →
          (∀ arguments state finalState result,
            primitives.call call.name arguments state finalState result →
              Source.Model.Prim call.name arguments state finalState result) →
          CallResultType.checkExtern P call.name declaration.type = true → motive) :
    motive := by
  have vars {args : List (Arg .impure)} (h : args.all isVariableArgument = true) :
      ∀ a ∈ args, a ≠ .erased := by
    intro a member eq
    subst a
    exact Bool.false_ne_true (List.all_eq_true.mp h _ member)
  exact BodyModule.checkCallUsing_elim
    (accept := fun _ args => args.all isVariableArgument) checked
    (fun call types h => ordinary call types (vars h))
    (fun call types h => extern call types (vars h))

/-- `BodyModule.checkCallAt_elim` in the generated function of `callee`. -/
theorem BodyModule.checkCall_elim
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure} {next : Code .impure} {motive : Prop}
    (checked : module.checkCall profile P callee index declaration next = true)
    (ordinary :
      ∀ call : CallLet program callee.directContext callee.lowered.function functions declaration,
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
            true →
          (∀ argument ∈ call.arguments.toList, argument ≠ .erased) →
          CallResultType.checkModule P call.name declaration.type = true → motive)
    (extern :
      ∀ call :
          ExternCallLet program callee.directContext callee.lowered.function functions declaration,
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
            true →
          (∀ argument ∈ call.arguments.toList, argument ≠ .erased) →
          (∀ arguments state finalState result,
            primitives.call call.name arguments state finalState result →
              Source.Model.Prim call.name arguments state finalState result) →
          CallResultType.checkExtern P call.name declaration.type = true → motive) :
    motive :=
  BodyModule.checkCallAt_elim checked ordinary extern

/-- A `let` of a call that passes `BodyModule.checkCall` before `next` is not a self tail call. -/
theorem BodyModule.checkCall_isTailCall_eq_false
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkCall profile P callee index declaration next = true) :
    Direct.isTailCall callee.directContext (.let declaration next) = false := by
  unfold BodyModule.checkCall BodyModule.checkCallAt BodyModule.checkCallUsing at checked
  split at checked
  · split at checked
    · split at checked
      · split at checked
        · split at checked
          · simp only [Bool.and_eq_true] at checked
            simpa using checked.1.1.1.1.1.1.2
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `BodyModule.checkCall` is sound: a `let` of a call that passes the check, followed by a
certified body, is certified. -/
theorem BodyModule.checkCall_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkCall profile P callee index declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) :=
  BodyModule.checkCall_elim checked
    (fun call parameterTypes variables resultType =>
      .call call (BodyModule.checkCall_isTailCall_eq_false checked) parameterTypes variables
        resultType nextReady)
    (fun call parameterTypes variables externCalls resultType =>
      .externCall call (BodyModule.checkCall_isTailCall_eq_false checked) parameterTypes
        variables externCalls resultType nextReady)

/-- `BodyModule.checkMemberCall` is sound: a `let` of a call that passes the check, followed by a
certified body, is certified (`BodyReadyWith.ordinaryMemberCall`, from the facts of
`BodyModule.checkPresentCallAt_elim`). -/
theorem BodyModule.checkMemberCall_sound
    {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkMemberCall P callee index declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyModule.checkMemberCall at checked
  rw [EmitC.Utf8.Name.bytesBEq_eq] at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨present, other⟩, caller⟩ := checked
  have current : callee.directContext.currentFunction = callee.declaration.name := by
    rw [callee.context_eq]
  have caller : ∃ d ∈ P, d.name = callee.declaration.name := by
    obtain ⟨d, member, named⟩ := List.any_eq_true.mp caller
    exact ⟨d, member, (beq_iff_eq.mp named).trans current⟩
  exact BodyModule.checkPresentCallAt_elim present
    fun call _ found internal notTail parameterTypes variables declared mask resultType =>
      .ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
        resultType caller
        (fun same => by
          rw [call.value_eq] at other
          rw [same, ← current] at other
          simp at other)
        nextReady

/-- A checked call of an array, natural, exact quotient or selected runtime operation
followed by a certified body is certified. -/
theorem BodyProfile.checkArrayCall_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkArrayCall callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyProfile.checkArrayCall at checked
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨externCalls⟩, _⟩,
    ((arrayChecked | ⟨⟨⟨nodup⟩, _⟩, natChecked⟩) | ⟨⟨⟨nodup⟩, _⟩, exactChecked⟩) |
      runtimeChecked⟩ := checked
  · split at arrayChecked
    · rename_i callees _
      exact ArrayCallees.checkCall_sound callees externCalls arrayChecked nextReady
    · cases arrayChecked
  · exact Source.Model.NatCallOp.checkCall_sound nodup externCalls natChecked nextReady
  · exact Source.Model.ExactOp.checkCall_sound nodup externCalls exactChecked nextReady
  · exact checkFamilyCall_sound (selection := profile.tableCalls) externCalls runtimeChecked nextReady

/-- The mode-aware extension reuses the table-call theorem or its exact semantic target. -/
theorem BodyProfile.checkArrayCallWithPresented_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkArrayCallWithPresented counted drops callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyProfile.checkArrayCallWithPresented at checked
  rcases Bool.or_eq_true_iff.mp checked with checked | checked
  · exact BodyProfile.checkArrayCall_sound checked nextReady
  · obtain ⟨modes, checked⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨counted_eq, allowed⟩ := Bool.and_eq_true_iff.mp modes
    cases present : profile.presentedPrimitive with
    | none => simp [present] at checked
    | some target =>
        simp only [present, Option.map_some] at checked
        exact target.checkCall_sound allowed counted_eq checked nextReady

/-- `BodyModule.checkRowCall` is sound: a `let` of a call that passes the check, followed by a
certified body, is certified (`BodyReadyWith.rowCall`, with the result types of the
profile's `rowResults`). -/
theorem BodyModule.checkRowCall_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkRowCall profile P callee index declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyModule.checkRowCall at checked
  split at checked
  · rename_i rows name arguments _ valueShape
    rw [EmitC.Utf8.Name.bytesBEq_eq] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨apart, mode⟩, called⟩ := checked
    have outside : ∀ d ∈ P, d.name ≠ name := fun d member same => by
      have entry := List.all_eq_true.mp apart d member
      simp [same] at entry
    refine BodyModule.checkCall_elim called
      (fun call _ variables resultType => ?_) (fun call _ _ _ _ => ?_)
    · have same : call.name = name := (LetValue.fap.inj (call.value_eq.symm.trans valueShape)).1
      exact .rowCall call (BodyModule.checkCall_isTailCall_eq_false called)
        (by rw [same]; exact outside) variables
        (fun _ _ _ result step =>
          CallResultType.of_checkModule resultType result (rows.2.down _ _ _ _ _ step))
        nextReady
    · have same : call.name = name := (LetValue.fap.inj (call.value_eq.symm.trans valueShape)).1
      rw [← same, call.infoRequired] at mode
      simp [call.callMode] at mode
  · cases checked

/-- `localAbsent` is sound: the identifier it checks is not a local of the function. -/
theorem not_mem_of_localAbsent {identifier? : Option Clight.Ident} {function : Clight.Function}
    {identifier : Clight.Ident} (checked : localAbsent identifier? function = true)
    (identifier_eq : identifier? = some identifier) :
    identifier ∉ (function.parameters ++ function.variables).map Prod.fst := by
  subst identifier_eq
  unfold localAbsent at checked
  rw [identifierEq_eq] at checked
  exact of_decide_eq_true checked

/-- `papSourceCheck` is sound: an emitted C function `info` of `functionName` that passes the check,
with an arity below `2 ^ 16`, is the callee of a partial-application let (`PapLetCallee`), at a
code map that is correct at `functionName` only: the constant map that sends every name to the
pointer to the block of the LP64 identifier of `functionName` in the global environment of the
model, or to `Value.undefined` if it has none. It is no shared code map of several targets. -/
theorem PapLetCallee.exists_of_check {directContext : Direct.Context} {functionName : Name}
    {info : Direct.FunctionInfo}
    (require : Direct.requireFunction directContext functionName = .ok info)
    (checked : papSourceCheck info = true) (arityFit : info.signature.params.size < 2 ^ 16) :
    ∃ code : Name → Value,
      Nonempty (PapLetCallee program runtime directContext code functionName info) := by
  unfold papSourceCheck at checked
  split at checked
  · rename_i resultType argumentTypes resultEmission argumentEmission
    simp only [Bool.and_eq_true] at checked
    obtain ⟨identified, translated⟩ := checked
    obtain ⟨identifier, identifierResolution⟩ := Option.isSome_iff_exists.mp identified
    split at translated
    · rename_i functionType translation
      refine ⟨fun _ =>
        match (clightModel program runtime).findSymbol identifier with
        | some block => .pointer block Offset.zero
        | none => .undefined, ⟨{
          source :=
            { requireFunctionEmission := require
              surfaceResultType := resultType
              surfaceArgumentTypes := argumentTypes
              resultTypeEmission := resultEmission
              argumentTypesEmission := argumentEmission
              identifier
              clightFunctionType := functionType
              identifierResolution
              functionTypeTranslation := translation }
          arityFit
          codePointer := fun block found => by simp only [found] }⟩⟩
    · cases translated
  · cases checked

/-- `BodyProfile.checkPap` is sound: in a counted body, a `let` of a partial application that
passes the check, followed by a certified body, is certified (`BodyReadyWith.pap`), at the
code map of `PapLetCallee.exists_of_check`. -/
theorem BodyProfile.checkPap_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (counted_eq : counted = true)
    (checked : profile.checkPap callee declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyProfile.checkPap at checked
  split at checked
  · rename_i functionName arguments valueShape
    simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨⟨closure, objectResult⟩, variables⟩, allocationAbsent⟩, setterAbsent⟩, target⟩ :=
      checked
    obtain ⟨⟨includes, ⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp closure
    have erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader) := fun member => by
      rcases Bool.or_eq_true _ _ ▸ variables with variables | boxed
      · have isVariable := List.all_eq_true.mp variables _ member
        simp [isVariableArgument] at isVariable
      · obtain ⟨⟨boxHeader⟩, _⟩ := Option.isSome_iff_exists.mp boxed
        exact boxHeader
    split at target
    · rename_i info require
      simp only [Bool.and_eq_true, decide_eq_true_eq] at target
      obtain ⟨⟨⟨source, arityFit⟩, _⟩, arities⟩ := target
      split at arities
      · rename_i arity partialApplications _
        have arity_eq : arity functionName = some info.signature.params.size := by
          simpa only [beq_iff_eq] using arities
        obtain ⟨code, ⟨papCallee⟩⟩ :=
          PapLetCallee.exists_of_check (program := program) (runtime := runtime) require source
            arityFit
        exact .pap counted_eq includes header
          (not_mem_of_localAbsent allocationAbsent header.allocationIdentifier_eq)
          (not_mem_of_localAbsent setterAbsent header.setterIdentifier_eq) papCallee
          (fun application => partialApplications.down functionName _ arity_eq application)
          valueShape objectResult erasedBox nextReady
      · cases arities
    · cases target
  · cases checked

/-- `BodyProfile.checkIsShared` is sound: in a counted body, a `let` of `isShared` that passes the
check, followed by a certified body, is certified (`BodyReadyWith.isShared`). -/
theorem BodyProfile.checkIsShared_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (counted_eq : counted = true)
    (checked : profile.checkIsShared declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold BodyProfile.checkIsShared at checked
  split at checked
  · rename_i valueId valueShape
    simp only [Bool.and_eq_true] at checked
    obtain ⟨exclusive, type⟩ := checked
    obtain ⟨⟨ids, ⟨projectionIds_eq, certificate, objectLayout, namesNodup⟩⟩, _⟩ :=
      Option.isSome_iff_exists.mp exclusive
    exact .isShared counted_eq ids projectionIds_eq certificate objectLayout namesNodup valueShape
      (eq_of_isConstType type) nextReady
  · cases checked

/-- `BodyProfile.checkObjectSet` is sound: in a counted body, an `oset x[i] := y` at a profile
that passes the check, followed by a certified body, is certified
(`BodyReadyWith.objectSet`). -/
theorem BodyProfile.checkObjectSet_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {objectId : FVarId} {index : Nat} {value : Arg .impure} {next : Code .impure}
    (counted_eq : counted = true)
    (checked : profile.checkObjectSet = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.oset objectId index value next) := by
  simp only [BodyProfile.checkObjectSet, Bool.and_eq_true] at checked
  obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp checked.1
  obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp checked.2
  exact .objectSet counted_eq includes header nextReady

/-- `BodyProfile.checkSetTag` is sound: in a counted body, a `setTag x c` at a profile that passes
the check, followed by a certified body, is certified (`BodyReadyWith.setTag`). -/
theorem BodyProfile.checkSetTag_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {objectId : FVarId} {tag : Nat} {next : Code .impure}
    (counted_eq : counted = true)
    (checked : profile.checkSetTag = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.setTag objectId tag next) := by
  simp only [BodyProfile.checkSetTag, Bool.and_eq_true] at checked
  obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp checked.1
  obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp checked.2
  exact .setTag counted_eq includes header nextReady

/-- An accepted object-static read has exactly the hypotheses of
`LocatedRecursiveWith.groundReadLet`, independently of a generated-callee witness. -/
theorem BodyModule.checkGroundReadAt_elim {module : BodyModule program functions}
    {context : Direct.Context} {function : Clight.Function} {declaration : LetDecl .impure}
    (checked : module.checkGroundReadAt context function declaration = true) :
    ∃ (name : Name) (info : Direct.FunctionInfo) (identifier : Clight.Ident),
      (name, identifier) ∈ module.statics ∧ declaration.value = .fap name #[] ∧
      Direct.isObjectType declaration.type = true ∧
      (context.currentFunction == name) = false ∧
      Direct.requireFunction context name = .ok info ∧ info.callMode = .ordinary ∧
      info.referenceMode ≠ .closedTerm ∧ info.signature.params = #[] ∧
      Direct.isObjectType info.signature.type = true ∧
      LP64ClightContext.context.identifier info.cName = some identifier ∧
      identifier ∉ (function.parameters ++ function.variables).map Prod.fst := by
  unfold BodyModule.checkGroundReadAt at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i info infoRequired
      split at checked
      · rename_i callMode
        split at checked
        · rename_i identifier identifierResolution
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
            Array.isEmpty_iff] at checked
          obtain ⟨⟨⟨⟨⟨⟨⟨empty, objectType⟩, notCurrent⟩, referenceMode⟩, parameters⟩,
            signatureObject⟩, notLocal⟩, member⟩ := checked
          subst empty
          rw [EmitC.Utf8.Name.bytesBEq_eq] at notCurrent
          exact ⟨name, info, identifier, member, valueShape, objectType, notCurrent,
            infoRequired, callMode, referenceMode, parameters, signatureObject,
            identifierResolution, notLocal⟩
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `BodyModule.checkGroundRead` is sound: a `let` of a ground read that passes the check, followed
by a body certified at the table `module.statics`, is certified at that table
(`BodyReadyWith.groundRead`). -/
theorem BodyModule.checkGroundRead_sound {module : BodyModule program functions}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkGroundRead callee declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted module.statics cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics cells tails drops applies (.let declaration next) := by
  unfold BodyModule.checkGroundRead at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i info infoRequired
      split at checked
      · rename_i callMode
        split at checked
        · rename_i identifier identifierResolution
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
            Array.isEmpty_iff] at checked
          obtain ⟨⟨⟨⟨⟨⟨⟨empty, objectType⟩, notCurrent⟩, referenceMode⟩, parameters⟩,
            signatureObject⟩, notLocal⟩, member⟩ := checked
          subst empty
          rw [EmitC.Utf8.Name.bytesBEq_eq] at notCurrent
          exact .groundRead member valueShape objectType notCurrent infoRequired callMode
            referenceMode parameters signatureObject identifierResolution notLocal nextReady
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `BodyModule.checkScalarGroundReadAt` is sound: a `let` that passes the check is the read of a
closed constant `name` with no argument, other than the current function of `context`, at a
surface type that lowers to a Clight type, whose emitter info `info` is an ordinary declaration
with no parameter at the type of the `let`, and whose C identifier is not a local of `function`
and is the pointer global of `name` in `module.statics`. -/
theorem BodyModule.checkScalarGroundReadAt_elim {module : BodyModule program functions}
    {context : Direct.Context} {function : Clight.Function} {declaration : LetDecl .impure}
    (checked : module.checkScalarGroundReadAt context function declaration = true) :
    ∃ (name : Name) (info : Direct.FunctionInfo) (identifier : Clight.Ident)
      (surface : Surface.CType) (valueType : Clight.CType),
      (name, identifier) ∈ module.statics ∧ declaration.value = .fap name #[] ∧
      Direct.ofImpureType declaration.type = .ok surface ∧
      ToClight.ofType LP64ClightContext.context surface = .ok valueType ∧
      (context.currentFunction == name) = false ∧
      Direct.requireFunction context name = .ok info ∧ info.callMode = .ordinary ∧
      info.referenceMode = .ordinary ∧ info.signature.params = #[] ∧
      info.signature.type = declaration.type ∧
      LP64ClightContext.context.identifier info.cName = some identifier ∧
      identifier ∉ (function.parameters ++ function.variables).map Prod.fst := by
  unfold BodyModule.checkScalarGroundReadAt at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i info infoRequired
      split at checked
      · rename_i callMode
        split at checked
        · rename_i referenceMode
          split at checked
          · rename_i typeName signatureType
            split at checked
            · rename_i identifier identifierResolution
              split at checked
              · rename_i surface surfaceEmission
                split at checked
                · rename_i valueType slotLowering
                  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
                    decide_eq_true_eq, Array.isEmpty_iff] at checked
                  obtain ⟨⟨⟨⟨⟨empty, notCurrent⟩, parameters⟩, constType⟩, notLocal⟩, member⟩ :=
                    checked
                  subst empty
                  rw [EmitC.Utf8.Name.bytesBEq_eq] at notCurrent
                  exact ⟨name, info, identifier, surface, valueType, member, valueShape,
                    surfaceEmission, slotLowering, notCurrent, infoRequired, callMode,
                    referenceMode, parameters,
                    signatureType.trans (eq_of_isConstType constType).symm, identifierResolution,
                    notLocal⟩
                · cases checked
              · cases checked
            · cases checked
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `BodyModule.checkScalarGroundRead` is sound: a `let` of a scalar ground read that passes the
check, followed by a body certified at the table `module.statics`, is certified at that table
(`BodyReadyWith.scalarGroundRead`, from `BodyModule.checkScalarGroundReadAt_elim`). -/
theorem BodyModule.checkScalarGroundRead_sound {module : BodyModule program functions}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkScalarGroundRead callee declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted module.statics cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics cells tails drops applies (.let declaration next) :=
  have ⟨_, _, _, _, _, member, valueShape, surfaceEmission, slotLowering, notCurrent, infoRequired,
      callMode, referenceMode, parameters, signature, identifierResolution, notLocal⟩ :=
    BodyModule.checkScalarGroundReadAt_elim checked
  .scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired callMode
    referenceMode parameters signature identifierResolution notLocal nextReady

/-- `BodyModule.checkStaticRead` is sound: a `let` of a read of a static that passes the check,
followed by a body certified at the table `module.statics`, is certified at that table
(`checkGroundRead_sound`, `checkScalarGroundRead_sound`). -/
theorem BodyModule.checkStaticRead_sound {module : BodyModule program functions}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkStaticRead callee declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted module.statics cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics cells tails drops applies (.let declaration next) := by
  rcases Bool.or_eq_true_iff.mp checked with ground | scalar
  · exact BodyModule.checkGroundRead_sound ground nextReady
  · exact BodyModule.checkScalarGroundRead_sound scalar nextReady

/-- The facts of a `let` that `BodyModule.checkOnceReadAt` accepts at the emitter context
`context`, the function `function` and the once target `index` of `module`: the target is
`target`, the `let` reads its closed term with no argument at its IR type, other than the current
function of `context`, whose emitter info `info` is an ordinary closed-term reference with no
parameter whose C names `c`, `c_once` and `_init_c` resolve to the slot, cell and initializer of
the target, none of which and the once read is a local of `function`. -/
theorem BodyModule.checkOnceReadAt_elim {module : BodyModule program functions}
    {context : Direct.Context} {function : Clight.Function} {index : Nat}
    {declaration : LetDecl .impure}
    (checked : module.checkOnceReadAt context function index declaration = true) :
    ∃ (target : OnceTarget program) (info : Direct.FunctionInfo),
      module.onces[index]? = some target ∧ declaration.value = .fap target.name #[] ∧
      declaration.type = .const target.typeName [] ∧
      (context.currentFunction == target.name) = false ∧
      Direct.requireFunction context target.name = .ok info ∧ info.callMode = .ordinary ∧
      info.referenceMode = .closedTerm ∧ info.signature.params = #[] ∧
      LP64ClightContext.context.identifier info.cName = some target.slot ∧
      LP64ClightContext.context.identifier (info.cName ++ "_once") = some target.cell ∧
      LP64ClightContext.context.identifier info.initName = some target.init ∧
      ∀ identifier ∈ [target.ids.once, target.slot, target.cell, target.init],
        identifier ∉ (function.parameters ++ function.variables).map Prod.fst := by
  unfold BodyModule.checkOnceReadAt at checked
  rw [identifierEq_eq] at checked
  split at checked
  · rename_i target found
    split at checked
    · rename_i name arguments valueShape
      split at checked
      · rename_i info infoRequired
        split at checked
        · rename_i callMode
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
            Array.isEmpty_iff] at checked
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨same, empty⟩, typed⟩, notCurrent⟩, referenceMode⟩, parameters⟩,
            slotResolution⟩, cellResolution⟩, initResolution⟩, notLocal⟩ := checked
          subst same empty
          rw [EmitC.Utf8.Name.bytesBEq_eq] at notCurrent
          exact ⟨target, info, found, valueShape, eq_of_isConstType typed, notCurrent,
            infoRequired, callMode, referenceMode, parameters, slotResolution, cellResolution,
            initResolution, notLocal⟩
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `BodyModule.checkOnceRead` is sound: a `let` of a once read that passes the check against the
once target `index` of `module`, followed by a body certified at the table `module.cells`, is
certified at that table (`BodyReadyWith.onceRead` at the entry of the target, from
`BodyModule.checkOnceReadAt_elim`). -/
theorem BodyModule.checkOnceRead_sound {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkOnceRead callee index declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers module.cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers module.cells tails drops applies (.let declaration next) := by
  obtain ⟨target, _, found, valueShape, type, notCurrent, infoRequired, callMode, referenceMode,
    parameters, slotResolution, cellResolution, initResolution, notLocal⟩ :=
    BodyModule.checkOnceReadAt_elim checked
  have member :
      (target.name, declaration.type, target.slot, target.cell) ∈ module.cells := by
    rw [type]
    exact List.mem_map_of_mem (f := OnceTarget.entry) (List.mem_of_getElem? found)
  exact .onceRead (ids := target.ids) member valueShape
    (by rw [type]; exact target.surfaceEmission) target.slotLowering
    (by rw [type]; exact target.readName) notCurrent infoRequired callMode referenceMode
    parameters target.onceResolution target.cellIdentifiers slotResolution cellResolution
    initResolution notLocal target.onceMember target.separated target.stateOffset
    target.initDefined nextReady

/-- `checkCases` is sound: a `cases` that passes the check, each of whose alternatives has a
certified body, is certified. -/
theorem checkCases_sound {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    (checked : checkCases callee discriminant alternatives = true)
    (armsReady :
      ∀ alternative ∈ alternatives,
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies alternative.getCode) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  unfold checkCases at checked
  split at checked
  · rename_i type lookup
    split at checked
    · rename_i route
      split at checked
      · rename_i uint8
        exact .scalarSwitch route lookup uint8 armsReady
      · cases checked
    · rename_i route
      have uint8 := eq_of_isConstType checked
      subst uint8
      exact .scalarIf lookup route armsReady
  · cases checked

mutual

/-- `BodyModule.checkBody` is sound: a body that passes the check at `counted` against a witness,
whose bodies under the `hole` nodes of the witness are certified at `counted` and the tables
`module.statics` and `module.cells`, is certified at `counted` and those tables. -/
theorem BodyModule.checkBody_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} :
    ∀ (witness : BodyWitness) (code : Code .impure),
      (∀ hole ∈ witness.holes code,
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted module.statics module.cells tails drops applies hole) →
      module.checkBody profile P callee counted drops applies witness code = true →
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted module.statics module.cells tails drops applies code
  | .hole, code, holesReady, _ => holesReady code (by simp [BodyWitness.holes])
  | .leaf, code, _, checked => by
      cases code with
      | «return» fvarId => exact .return fvarId
      | unreach type =>
          simp only [BodyModule.checkBody] at checked
          obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp checked
          exact .unreachable type header
      | _ => simp [BodyModule.checkBody] at checked
  | .value next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          exact BodyProfile.checkValueNode_sound checked.1
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              checked.2)
      | _ => simp [BodyModule.checkBody] at checked
  | .setters next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          exact BodyProfile.checkSetters_sound checked.1
            (BodyModule.checkBody_sound next (ScalarSetChain.strip declaration.fvarId rest)
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              checked.2)
      | _ => simp [BodyModule.checkBody] at checked
  | .call index next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true, Bool.or_eq_true] at checked
          have nextReady :=
            BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              checked.2
          exact checked.1.elim (BodyModule.checkCall_sound · nextReady)
            (BodyModule.checkMemberCall_sound · nextReady)
      | _ => simp [BodyModule.checkBody] at checked
  | .rc next, code, holesReady, checked => by
      cases code with
      | inc objectId count check persistent rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            at checked
          obtain ⟨route, nextChecked⟩ := checked
          have nextReady :=
            BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              nextChecked
          cases persistent with
          | true => exact .persistentInc nextReady
          | false =>
              obtain ⟨⟨counted_eq, counts⟩, small⟩ := route.resolve_left Bool.false_ne_true
              obtain ⟨⟨includes, ⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp counts
              exact .inc counted_eq includes header small nextReady
      | dec objectId count check persistent objects rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true, Bool.or_eq_true] at checked
          obtain ⟨route, nextChecked⟩ := checked
          have nextReady :=
            BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              nextChecked
          rcases route with (⟨persistent_eq, decrement⟩ |
              ⟨⟨⟨⟨⟨⟨⟨allowed, counted_eq⟩, persistent_eq⟩,
              count_eq⟩, check_eq⟩, objects_eq⟩, release⟩, decrement⟩) |
              ⟨⟨⟨⟨⟨⟨⟨allowed, counted_eq⟩, persistent_eq⟩, count_eq⟩, objects_eq⟩, counts⟩,
              header⟩, decrement⟩
          · subst persistent_eq
            obtain ⟨⟨decrementRefinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
            exact .persistentDec decrementRefinement nextReady
          · simp only [Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none]
              at persistent_eq count_eq objects_eq
            subst persistent_eq count_eq check_eq objects_eq
            obtain ⟨⟨decrementRefinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
            rcases release with release | mixed
            · obtain ⟨⟨base, ids, runtime_eq, includes, ⟨certificate⟩, projectionIds_eq,
                objectLayout⟩, _⟩ := Option.isSome_iff_exists.mp release
              exact .checkedDec allowed counted_eq runtime_eq includes certificate projectionIds_eq
                objectLayout decrementRefinement nextReady
            · obtain ⟨⟨ids, scalar, includes, site, helper⟩, _⟩ := Option.isSome_iff_exists.mp mixed
              exact .mixedDec allowed counted_eq (IsScalarRuntimeLayer.extend_eq_of_includes scalar).symm
                includes site helper decrementRefinement nextReady
          · simp only [Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none]
              at persistent_eq count_eq objects_eq
            subst persistent_eq count_eq objects_eq
            obtain ⟨⟨decrementRefinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
            obtain ⟨⟨includes, _⟩, _⟩ := Option.isSome_iff_exists.mp counts
            obtain ⟨⟨⟨certificate⟩⟩, _⟩ := Option.isSome_iff_exists.mp header
            exact .externalDec allowed counted_eq includes certificate decrementRefinement nextReady
      | _ => simp [BodyModule.checkBody] at checked
  | .cases arms, code, holesReady, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          exact checkCases_sound checked.1
            (BodyModule.checkArms_sound arms alternatives
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              checked.2)
      | _ => simp [BodyModule.checkBody] at checked
  | .pap next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          obtain ⟨⟨counted_eq, papChecked⟩, nextChecked⟩ := checked
          exact BodyProfile.checkPap_sound counted_eq papChecked
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              nextChecked)
      | _ => simp [BodyModule.checkBody] at checked
  | .read next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          exact BodyModule.checkStaticRead_sound checked.1
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              checked.2)
      | _ => simp [BodyModule.checkBody] at checked
  | .once index next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          exact BodyModule.checkOnceRead_sound checked.1
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              checked.2)
      | _ => simp [BodyModule.checkBody] at checked
  | .arrayCall next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          exact BodyProfile.checkArrayCallWithPresented_sound checked.1
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              checked.2)
      | _ => simp [BodyModule.checkBody] at checked
  | .rowCall index next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          exact BodyModule.checkRowCall_sound checked.1
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              checked.2)
      | _ => simp [BodyModule.checkBody] at checked
  | .isShared next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          obtain ⟨⟨counted_eq, sharedChecked⟩, nextChecked⟩ := checked
          exact BodyProfile.checkIsShared_sound counted_eq sharedChecked
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              nextChecked)
      | _ => simp [BodyModule.checkBody] at checked
  | .objectSet next, code, holesReady, checked => by
      cases code with
      | oset objectId index value rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          obtain ⟨⟨counted_eq, setChecked⟩, nextChecked⟩ := checked
          exact BodyProfile.checkObjectSet_sound counted_eq setChecked
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              nextChecked)
      | _ => simp [BodyModule.checkBody] at checked
  | .setTag next, code, holesReady, checked => by
      cases code with
      | setTag objectId tag rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          obtain ⟨⟨counted_eq, tagChecked⟩, nextChecked⟩ := checked
          exact BodyProfile.checkSetTag_sound counted_eq tagChecked
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              nextChecked)
      | _ => simp [BodyModule.checkBody] at checked
  | .apply next, code, holesReady, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.checkBody, Bool.and_eq_true] at checked
          obtain ⟨⟨⟨allowed, headers⟩, applyChecked⟩, nextChecked⟩ := checked
          obtain ⟨⟨headers⟩, _⟩ := Option.isSome_iff_exists.mp headers
          exact checkApply_sound allowed headers
            (fun boxed => by
              obtain ⟨⟨boxHeader⟩, _⟩ := Option.isSome_iff_exists.mp boxed
              exact boxHeader)
            applyChecked
            (BodyModule.checkBody_sound next rest
              (fun hole member => holesReady hole (by simpa [BodyWitness.holes] using member))
              nextChecked)
      | _ => simp [BodyModule.checkBody] at checked
  termination_by structural witness => witness

/-- `BodyModule.checkArms` is sound: alternatives that pass the check at `counted` against the
witnesses `arms`, whose bodies under the `hole` nodes are certified at `counted` and the tables
`module.statics` and `module.cells`, have bodies certified at `counted` and those tables. -/
theorem BodyModule.checkArms_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} :
    ∀ (arms : List BodyWitness) (alternatives : List (Alt .impure)),
      (∀ hole ∈ BodyWitness.armHoles arms alternatives,
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted module.statics module.cells tails drops applies hole) →
      module.checkArms profile P callee counted drops applies arms alternatives = true →
      ∀ alternative ∈ alternatives,
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted module.statics module.cells tails drops applies alternative.getCode
  | [], [], _, _ => fun _ member => nomatch member
  | [], _ :: _, _, checked => by simp [BodyModule.checkArms] at checked
  | _ :: _, [], _, checked => by simp [BodyModule.checkArms] at checked
  | arm :: arms, first :: alternatives, holesReady, checked => by
      simp only [BodyModule.checkArms, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact BodyModule.checkBody_sound arm alternative.getCode
          (fun hole member => holesReady hole (by simp [BodyWitness.armHoles, member]))
          checked.1
      · exact BodyModule.checkArms_sound arms alternatives
          (fun hole member => holesReady hole (by simp [BodyWitness.armHoles, member]))
          checked.2 alternative member
  termination_by structural arms => arms

end

/-- `BodyModule.checkAtWith` is sound (`BodyModule.checkBody_sound` at `applies = false`). -/
theorem BodyModule.checkAtWith_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} (witness : BodyWitness) (code : Code .impure)
    (holesReady :
      ∀ hole ∈ witness.holes code,
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted module.statics module.cells tails drops hole)
    (checked : module.checkAtWith profile P callee counted drops witness code = true) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics module.cells tails drops code :=
  BodyModule.checkBody_sound (profile := profile) (module := module) witness code holesReady checked

/-- `BodyModule.checkArmsAtWith` is sound (`BodyModule.checkArms_sound` at `applies = false`). -/
theorem BodyModule.checkArmsAtWith_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} (arms : List BodyWitness)
    (alternatives : List (Alt .impure))
    (holesReady :
      ∀ hole ∈ BodyWitness.armHoles arms alternatives,
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted module.statics module.cells tails drops hole)
    (checked : module.checkArmsAtWith profile P callee counted drops arms alternatives = true) :
    ∀ alternative ∈ alternatives,
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted module.statics module.cells tails drops alternative.getCode :=
  BodyModule.checkArms_sound (profile := profile) (module := module) arms alternatives holesReady
    checked

/-- `BodyModule.checkAt` is sound (`BodyModule.checkAtWith_sound` at `drops = false`). -/
theorem BodyModule.checkAt_sound {callee : GeneratedCallee program runtime}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} (witness : BodyWitness) (code : Code .impure)
    (holesReady :
      ∀ hole ∈ witness.holes code,
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted module.statics module.cells tails false hole)
    (checked : module.checkAt profile P callee counted witness code = true) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics module.cells tails false code :=
  BodyModule.checkAtWith_sound (profile := profile) (module := module) witness code holesReady
    checked

/-- `BodyModule.checkArmsAt` is sound (`BodyModule.checkArmsAtWith_sound` at `drops = false`). -/
theorem BodyModule.checkArmsAt_sound {callee : GeneratedCallee program runtime}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} (arms : List BodyWitness)
    (alternatives : List (Alt .impure))
    (holesReady :
      ∀ hole ∈ BodyWitness.armHoles arms alternatives,
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted module.statics module.cells tails false hole)
    (checked : module.checkArmsAt profile P callee counted arms alternatives = true) :
    ∀ alternative ∈ alternatives,
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted module.statics module.cells tails false alternative.getCode :=
  BodyModule.checkArmsAtWith_sound (profile := profile) (module := module) arms alternatives
    holesReady checked

/-- `BodyModule.check` is sound: a body that passes the check against a witness, whose bodies
under the `hole` nodes of the witness are certified at the tables `module.statics` and
`module.cells`, is certified at those tables (`BodyModule.checkAt_sound` at `counted = false`). -/
theorem BodyModule.check_sound {callee : GeneratedCallee program runtime}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} :
    ∀ (witness : BodyWitness) (code : Code .impure),
      (∀ hole ∈ witness.holes code,
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          false module.statics module.cells tails false hole) →
      module.check profile P callee witness code = true →
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false module.statics module.cells tails false code :=
  BodyModule.checkAt_sound

/-- **The soundness of the body validator at `counted` and `drops`.** For every profile, call
table, module `P`, generated callee `callee`, values of `counted` and `drops` and body `code`, a
witness that passes `BodyModule.validateAtWith` at `counted` and `drops` certifies `code` at the
tables `module.statics` and `module.cells` (`CalleeBodyReadyWith … counted module.statics
module.cells tails drops`). -/
theorem BodyModule.validateAtWith_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {counted drops : Bool} {witness : BodyWitness}
    {code : Code .impure}
    (valid : module.validateAtWith profile P callee counted drops witness code = true) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics module.cells tails drops code := by
  rw [BodyModule.validateAtWith, Bool.and_eq_true, List.isEmpty_iff] at valid
  exact BodyModule.checkAtWith_sound witness code
    (fun hole member => by rw [valid.2] at member; cases member) valid.1

/-- **The soundness of the body validator with closure applications.** For every profile, call
table, module `P`, generated callee `callee` and body `code`, a witness that passes
`BodyModule.validateApplied` certifies `code` with counts and with closure applications between the
other nodes, without join points and nonpersistent releases
(`BodyReadyWith … true module.statics module.cells tails false true`). -/
theorem BodyModule.validateApplied_sound {callee : GeneratedCallee program runtime}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {witness : BodyWitness} {code : Code .impure}
    (valid : module.validateApplied profile P callee witness code = true) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee true
      module.statics module.cells tails false true code := by
  rw [BodyModule.validateApplied, Bool.and_eq_true, List.isEmpty_iff] at valid
  exact BodyModule.checkBody_sound witness code
    (fun hole member => by rw [valid.2] at member; cases member) valid.1

/-- **The soundness of the body validator at `counted`** (`BodyModule.validateAtWith_sound` at
`drops = false`). For every profile, call table, module `P`, generated callee `callee`, value of
`counted` and body `code`, a witness that passes `BodyModule.validateAt` at `counted` certifies
`code` at the tables `module.statics` and `module.cells` (`CalleeBodyReadyWith … counted
module.statics module.cells`). -/
theorem BodyModule.validateAt_sound {callee : GeneratedCallee program runtime}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {counted : Bool} {witness : BodyWitness}
    {code : Code .impure}
    (valid : module.validateAt profile P callee counted witness code = true) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics module.cells tails false code :=
  BodyModule.validateAtWith_sound valid

/-- **The soundness of the body validator.** For every profile, call table, module `P`,
generated callee `callee` and body `code`, a witness that passes `BodyModule.validate` certifies
`code` at the tables `module.statics` and `module.cells` (`CalleeBodyReadyWith … false
module.statics module.cells`, which is `CalleeBodyReady` when `module.statics = []` and
`module.onces = []`; `BodyModule.validateAt_sound` at `counted = false`). -/
theorem BodyModule.validate_sound {callee : GeneratedCallee program runtime}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {witness : BodyWitness} {code : Code .impure}
    (valid : module.validate profile P callee witness code = true) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee false
      module.statics module.cells tails false code :=
  BodyModule.validateAt_sound valid

/-- The body validator with holes: when the bodies under the `hole` nodes of the witness are the
list `holes`, a witness that passes `BodyModule.check` certifies `code` at the tables
`module.statics` and `module.cells` given certificates at those tables of the bodies of
`holes`. -/
theorem BodyModule.check_sound_of_holes {callee : GeneratedCallee program runtime}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {witness : BodyWitness} {code : Code .impure}
    {holes : List (Code .impure)} (holes_eq : witness.holes code = holes)
    (checked : module.check profile P callee witness code = true)
    (holesReady :
      ∀ hole ∈ holes,
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          false module.statics module.cells tails false hole) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee false
      module.statics module.cells tails false code :=
  BodyModule.check_sound witness code (holes_eq ▸ holesReady) checked

end

end CertiLean.CompCert.V318.Concrete.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkValue
