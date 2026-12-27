/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.ReadLet
public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Simulation.Concrete.Jump.Bodies

/-!
# Closed constant reads and once reads in bodies with join points

`FramedLocatedRecursiveUnder.groundReadLet` and its checked form lift the existing object-static
read simulation through an arbitrary extending join environment and Clight tail.
`FramedLocatedRecursiveUnder.scalarGroundReadLet`: a `let` that reads a closed scalar constant
through the pointer global of the statics placed at the root frame has the framed simulation
under every join environment from that of its continuation, the framed form of
`LocatedRecursiveWith.scalarGroundReadLet`.
`FramedLocatedRecursiveUnder.scalarGroundReadLet_of_check` is its form at a `let` that
`BodyModule.checkScalarGroundReadAt` accepts, with the table of the call table placed at the root
and every read of a name of the table returning its value.
`FramedLocatedRecursiveUnder.onceReadLet` is the framed form of `LocatedRecursiveWith.onceReadLet`,
a once read whose cell is filled at the root frame, and
`FramedLocatedRecursiveUnder.onceReadLet_of_check` its form at a `let` that
`BodyModule.checkOnceReadAt` accepts.

Compiler IR → C refinement, for every program, body, join environment and Clight tail.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {env : JoinEnv}

/--
**A closed object constant read in a body with join points (compiler IR → C refinement).** A `let` of the
full application of a closed constant `name` with no argument, other than the current function,
whose emitter info is ordinary with no parameter, a non-closed-term reference and an object
signature, whose C identifier is not a local of the function and is the pointer global of `name` in the statics
`statics`, placed at the root frame (`RootFrame.StaticsPlaced`), and whose calls under
`primitives` leave the state and return `statics.value name`, has the framed simulation under
the join environment `env` from that of its continuation
(`LocatedRecursiveWith.groundReadLet` at the frame of the root and the invariant). For
every program, runtime, primitive set, join environment, Clight tail and lexical root.
-/
theorem FramedLocatedRecursiveUnder.groundReadLet
    {statics : StaticValues} {declaration : LetDecl .impure} {next : Code .impure}
    {name : Name} {info : Direct.FunctionInfo} {identifier : Clight.Ident}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (valueShape : declaration.value = .fap name #[])
    (objectType : Direct.isObjectType declaration.type = true)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode ≠ .closedTerm)
    (parameters : info.signature.params = #[])
    (signatureObject : Direct.isObjectType info.signature.type = true)
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed :
      RootFrame.StaticsPlaced (some ⟨reserved, rootMemory, returnType⟩) directContext
        program.input statics rootAllocation)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = statics.value name)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
      root :=
  fun _ sourceExtends sourceResult =>
    LocatedRecursiveWith.groundReadLet (invariant := some invariant) valueShape
      objectType notCurrent infoRequired callMode referenceMode parameters signatureObject
      identifierResolution notLocal member placed reads preserves
      (nextRecursive sourceExtends sourceResult)

/-- `FramedLocatedRecursiveUnder.groundReadLet` at a `let` that
`BodyModule.checkGroundReadAt` accepts at the emitter context `directContext` and the
function `lowered.function` (`BodyModule.checkGroundReadAt_elim`), for the statics of the
call table `module` with the values `value`, placed at the root frame, whose reads under
`primitives` leave the state and return the value of each name. For every program, call table,
join environment, Clight tail and lexical root. -/
theorem FramedLocatedRecursiveUnder.groundReadLet_of_check
    {functions : Name → Option Clight.Function} {module : BodyModule program functions}
    {value : Name → SourceValue} {declaration : LetDecl .impure} {next : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (checked : module.checkGroundReadAt directContext lowered.function declaration = true)
    (placed :
      RootFrame.StaticsPlaced (some ⟨reserved, rootMemory, returnType⟩) directContext
        program.input ⟨module.statics, value⟩ rootAllocation)
    (reads :
      ∀ entry ∈ module.statics, ∀ {arguments state state' result},
        primitives.call entry.1 arguments state state' result →
          state' = state ∧ result = value entry.1)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
      root :=
  have ⟨_, _, _, member, valueShape, objectType, notCurrent, infoRequired, callMode,
      referenceMode, parameters, signatureObject, identifierResolution, notLocal⟩ :=
    BodyModule.checkGroundReadAt_elim checked
  groundReadLet (statics := ⟨module.statics, value⟩) valueShape objectType notCurrent infoRequired
    callMode referenceMode parameters signatureObject identifierResolution notLocal member placed
    (reads _ member) preserves nextRecursive

/--
**A closed scalar constant read in a body with join points (compiler IR → C refinement).** A `let` of the
full application of a closed constant `name` with no argument, other than the current function,
whose emitter info is an ordinary function with no parameter and the `let`'s type, whose C
identifier is not a local of the function and is the pointer global of `name` in the statics
`statics`, placed at the root frame (`RootFrame.StaticsPlaced`), and whose calls under
`primitives` leave the state and return `statics.value name`, has the framed simulation under
the join environment `env` from that of its continuation
(`LocatedRecursiveWith.scalarGroundReadLet` at the frame of the root and the invariant). For
every program, runtime, primitive set, join environment, Clight tail and lexical root.
-/
theorem FramedLocatedRecursiveUnder.scalarGroundReadLet
    {statics : StaticValues} {declaration : LetDecl .impure} {next : Code .impure}
    {name : Name} {info : Direct.FunctionInfo} {identifier : Clight.Ident}
    {surface : Surface.CType} {valueType : Clight.CType}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .ordinary)
    (parameters : info.signature.params = #[])
    (signature : info.signature.type = declaration.type)
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed :
      RootFrame.StaticsPlaced (some ⟨reserved, rootMemory, returnType⟩) directContext
        program.input statics rootAllocation)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = statics.value name)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
      root :=
  fun _ sourceExtends sourceResult =>
    LocatedRecursiveWith.scalarGroundReadLet (invariant := some invariant) valueShape
      surfaceEmission slotLowering notCurrent infoRequired callMode referenceMode parameters
      signature identifierResolution notLocal member placed reads preserves
      (nextRecursive sourceExtends sourceResult)

/-- `FramedLocatedRecursiveUnder.scalarGroundReadLet` at a `let` that
`BodyModule.checkScalarGroundReadAt` accepts at the emitter context `directContext` and the
function `lowered.function` (`BodyModule.checkScalarGroundReadAt_elim`), for the statics of the
call table `module` with the values `value`, placed at the root frame, whose reads under
`primitives` leave the state and return the value of each name. For every program, call table,
join environment, Clight tail and lexical root. -/
theorem FramedLocatedRecursiveUnder.scalarGroundReadLet_of_check
    {functions : Name → Option Clight.Function} {module : BodyModule program functions}
    {value : Name → SourceValue} {declaration : LetDecl .impure} {next : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (checked : module.checkScalarGroundReadAt directContext lowered.function declaration = true)
    (placed :
      RootFrame.StaticsPlaced (some ⟨reserved, rootMemory, returnType⟩) directContext
        program.input ⟨module.statics, value⟩ rootAllocation)
    (reads :
      ∀ entry ∈ module.statics, ∀ {arguments state state' result},
        primitives.call entry.1 arguments state state' result →
          state' = state ∧ result = value entry.1)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
      root :=
  have ⟨_, _, _, _, _, member, valueShape, surfaceEmission, slotLowering, notCurrent, infoRequired,
      callMode, referenceMode, parameters, signature, identifierResolution, notLocal⟩ :=
    BodyModule.checkScalarGroundReadAt_elim checked
  scalarGroundReadLet (statics := ⟨module.statics, value⟩) valueShape surfaceEmission
    slotLowering notCurrent infoRequired callMode referenceMode parameters signature
    identifierResolution notLocal member placed (reads _ member) preserves nextRecursive

/--
**A once read in a body with join points (compiler IR → C refinement).** A `let` of the closed term `name`
with no argument, other than the current function, read through the once read `onceName` of its
IR type, whose emitter info is an ordinary closed-term reference with no parameter whose C names
`c`, `c_once` and `_init_c` resolve to `slot`, `cell` and `init`, none of which and the once read
is a local of the function, at a program that defines the once read at the slot type, whose once
cell is filled with `value` of the `let`'s type at the root frame (`RootFrame.OnceFilled`), and
whose calls under `primitives` leave the state and return `value`, has the framed simulation under
the join environment `env` from that of its continuation (`LocatedRecursiveWith.onceReadLet` at
the frame of the root and the invariant). For every program, runtime, primitive set, join
environment, Clight tail and lexical root.
-/
theorem FramedLocatedRecursiveUnder.onceReadLet
    {declaration : LetDecl .impure} {next : Code .impure} {name : Name}
    {info : Direct.FunctionInfo} {onceName : String} {surface : Surface.CType}
    {valueType : Clight.CType} {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident} {value : SourceValue}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (valueShape : declaration.value = .fap name #[])
    (valueTyped : GeneratedValueType value declaration.type)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (filled :
      RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
        rootAllocation value slot cell init)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = value)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
      root :=
  fun _ sourceExtends sourceResult =>
    LocatedRecursiveWith.onceReadLet (invariant := some invariant) valueShape valueTyped
      surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
      parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
      notLocal namesNodup onceMember separated stateOffset filled reads preserves
      (nextRecursive sourceExtends sourceResult)

/-- `FramedLocatedRecursiveUnder.onceReadLet` at a `let` that `BodyModule.checkOnceReadAt`
accepts at the emitter context `directContext`, the function `lowered.function` and a once target
of the call table `module` (`BodyModule.checkOnceReadAt_elim`), when the cell of every target is
filled at the root frame with the value `value` of its closed term, of the target's IR type, and
every read of the closed term of a target under `primitives` leaves the state and returns that
value. For every program, call table, join environment, Clight tail and lexical root. -/
theorem FramedLocatedRecursiveUnder.onceReadLet_of_check
    {functions : Name → Option Clight.Function} {module : BodyModule program functions}
    {value : Name → SourceValue} {index : Nat} {declaration : LetDecl .impure}
    {next : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (checked : module.checkOnceReadAt directContext lowered.function index declaration = true)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (valueTyped :
      ∀ target ∈ module.onces, GeneratedValueType (value target.name) (.const target.typeName []))
    (filled :
      ∀ target ∈ module.onces,
        RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
          rootAllocation (value target.name) target.slot target.cell target.init)
    (reads :
      ∀ target ∈ module.onces, ∀ {arguments state state' result},
        primitives.call target.name arguments state state' result →
          state' = state ∧ result = value target.name)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
      root :=
  have ⟨target, _, found, valueShape, type, notCurrent, infoRequired, callMode, referenceMode,
      parameters, slotResolution, cellResolution, initResolution, notLocal⟩ :=
    BodyModule.checkOnceReadAt_elim checked
  have member := List.mem_of_getElem? found
  onceReadLet valueShape (by rw [type]; exact valueTyped _ member)
    (by rw [type]; exact target.surfaceEmission) target.slotLowering
    (by rw [type]; exact target.readName) notCurrent infoRequired callMode referenceMode
    parameters target.onceResolution target.cellIdentifiers slotResolution cellResolution
    initResolution notLocal namesNodup target.onceMember target.separated target.stateOffset
    (filled _ member) (reads _ member) preserves nextRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
