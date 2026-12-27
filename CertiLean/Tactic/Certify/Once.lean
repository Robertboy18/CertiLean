/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.Cold
public import CertiLean.EndToEnd.Closing.Once.Counted
public import CertiLean.EndToEnd.Closing.Once.Initial
public import CertiLean.EndToEnd.Closing.Once.ObjectCold
public import CertiLean.EndToEnd.Closing.Static.Once
public import CertiLean.Tactic.Certify.BoundedHeartbeats
public import CertiLean.Tactic.Certify.Calls
public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Certify.Place
public import CertiLean.Tactic.Certify.Statics

/-!
# The once read of the callee route

What the callee route of `certify` needs to certify a body that reads closed terms through their
once cells, at any `let` of the body and in every arm of its `cases`: `let x := c`, where `c` is
an ordinary declaration of the unit with no parameter and the reference mode `closedTerm`, read
through a once read that the lowering defines (`onceRead?`, `definedReads`: `lean_obj_once` at
the object types, `lean_uint8_once` to `lean_usize_once` at the unsigned integer types,
`lean_float32_once` and `lean_float_once` at the floating types); `codeReads` lists the reads of
a body and `onceReadsWithin` the first read of each closed term.
`bodyReady` certifies the body over the generated callee with no ground static and the call table
whose once targets are the closed terms read (`targetE`, `Closing.Input.onceTarget`), at the table
`f.certified.cells` of their once cells (`CalleeBodyReadyWith`, not counted), with no call target
and no function, or, at a body that calls functions of `lean.h` with header rows, their header
targets at the function map of their links (`Statics.HeaderCalls`), with one kernel evaluation of
`BodyModule.validate`, whose `once` nodes check each read against its target
(`BodyModule.checkOnceRead`); `refinesClaim` states and proves the claim of the body,
`EndToEnd.OnceCallRefines` at the once statics of the cells read, holding every source value of
the IR type of each closed term, by `Closing.Input.CalleeEntryReady.onceCellsCallRefines`, or by
`Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines` at the header links, after the
kernel's check `Closing.Input.onceCellsCheck` of the table. The claim covers every body of this
shape, the family of all bodies whose nodes the validator takes with once reads at any position,
next to calls of the linked functions of `lean.h`, and is compiler IR → C refinement under the premise
`OnceStatics.Warm` of the caller world: the once cell of each closed term read is filled (its
state word is 1) and its slot holds the value.
At a body that also has nonpersistent increments, `bodyReady` certifies it at `counted = true`
(`BodyModule.validateAt`), at the table of its ground statics if it reads any and at the header
links of its header calls if it makes any, and `refinesClaim` states
`EndToEnd.WarmCountedRefines` over the stored values of both tables (`EndToEnd.WarmCountedRefinesAt`
at another runtime), by `Closing.Input.CalleeEntryReady.onceCellsCountedRefines`, after the
kernel's check `Closing.Input.staticTableCheck` of the statics: compiler IR → C refinement under the premises
`StaticValues.PlacedAt`, `OnceStatics.Warm` and `CountsReady 0` of the caller world.
At a body that also reads ground statics (`Statics.staticReads`), `bodyReady` certifies it at the
table of the statics too, and `refinesClaim` states `EndToEnd.WarmCallRefines` over the stored
values of both tables (`StaticValues.storedWithCells`), by
`Closing.Input.CalleeEntryReady.staticOnceCellsCallRefines` or
`Closing.Input.CalleeEntryReady.staticOnceCellsLinkedCallRefines`, after the kernel's check
`Closing.Input.groundTableCheck` of the statics: compiler IR → C refinement under the premises `StaticValues.Placed`
and `OnceStatics.Warm` of the caller world. When a static is at a scalar IR type
(`Statics.scalarValued`), it states the claim under `StaticValues.PlacedAt` at the context of the
declaration instead, by `Closing.Input.CalleeEntryReady.staticOnceCellsCallRefinesAt` or
`staticOnceCellsLinkedCallRefinesAt`, after the kernel's check `Closing.Input.staticTableCheck`.
At a body that starts with scalar once reads of distinct closed terms (`headReads`,
`scalarKind?`: `lean_uint8_once` to `lean_float_once`, not `lean_obj_once`) and reads no once
cell after them, `refinesColdClaim` states and proves the claim from a caller world whose cells
are cold or warm, `EndToEnd.OnceColdCallRefines` at the runtime `EndToEnd.onceColdDispatcher`, by
`Closing.Input.CalleeEntryReady.onceColdReadsCallRefines` with the proofs of the kernel's check
`Closing.Input.onceReadCheck` of each read (`readProofs`), their apartness by `decide`, the header
links of the body and the body after the reads certified under `BodyProfile.onceCold`; it is
compiler IR → C refinement under the premises `EndToEnd.OnceInitRefines` that the initializer of each read refines
its value at a value map `value`, which it quantifies. After it, `addInitialClaim` states the claim
from the initial memory of the program, `EndToEnd.OnceInitialRefines`, with no premise on the
caller world, by `EndToEnd.OnceColdCallRefines.initial_of_reads` with the kernel's check
`OnceStatics.cellsDefinedCheck` of the cells read. `tryCold` runs the attempt and
tells the three outcomes apart (`ColdOutcome`): not applicable, proved, or failed with the error of
the attempt (an elaboration error or a kernel rejection), which `premise` reports in the reason
for no total. `headJoins` takes the join declarations at the head of a body, which the join route
states its claim from cold or warm cells after.
`Tactic.Certify.Verdict` takes the once route when the validator route leaves holes and the
ground route does not apply, for a recording of at most `maxLinkedDeclarations` declarations, with
or without the chains of the closed terms it reads (`onceReadsWithin`; a recording leaves them out
past the limit of `recordDeclaration`), and passes the names of the closed terms read to the G check
of `uncheckedHoleRejection?`.
-/

public meta section

namespace CertiLean.Tactic.Certify.Once

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The once reads that the lowering defines for the once cells of a unit
(`ToClight.onceDefinitions`), each with the cold path its body calls: `lean_obj_once` with
`lean_obj_once_cold`, then `lean_uint8_once` to `lean_float_once` with `lean_uint8_once_cold` to
`lean_float_once_cold` (`OnceHeaderClight.ScalarOnceKind`). -/
def definedReads : List (String × String) :=
  (OnceHeaderClight.onceName, OnceHeaderClight.onceColdName) ::
    OnceHeaderClight.ScalarOnceKind.all.map fun kind => (kind.onceName, kind.onceColdName)

/-- A once read that the once route takes: the closed term `name` of the IR type
`.const typeName []`, the C names `cName` of its global and `initName` of its initializer, the
once read `once` of its IR type (`EmitC.Direct.closedTermReadName`) and its cold path `onceCold`
(`definedReads`), the Surface C type `surface` of that IR type and the Clight type `valueType` of
its slot at the LP64 context. -/
structure Read where
  name : Name
  typeName : Name
  cName : String
  initName : String
  once : String
  onceCold : String
  surface : Surface.CType
  valueType : Clight.CType

/-- The scalar once kind whose once read is `once` (`OnceHeaderClight.ScalarOnceKind.all`), and none
for `lean_obj_once`, whose read from a cold cell `refinesObjectColdClaim` takes instead. -/
def scalarKind? (once : String) : Option OnceHeaderClight.ScalarOnceKind :=
  OnceHeaderClight.ScalarOnceKind.all.find? (·.onceName == once)

deriving instance ToExpr for OnceHeaderClight.ScalarOnceKind

/-- The once read that the body `code` starts with, by the function table `functions`, when the
read has no argument, the IR type of the `let` is a constant whose once read is one of
`definedReads`, that IR type emits and lowers at the LP64 context, and `functions` has the name as
an ordinary declaration with no parameter and the reference mode `closedTerm`, as
`BodyModule.checkOnceRead` and `Closing.Input.onceReadCheck` ask. -/
def onceRead? (functions : Resolve.FunctionTable) (code : Code .impure) : Option Read :=
  match code with
  | .let declaration _ => match declaration.value with
    | .fap name arguments => do
        let info ← functions.lookup name
        let .const typeName [] := declaration.type | none
        let once ← EmitC.Direct.closedTermReadName declaration.type
        guard (arguments.isEmpty && info.signature.params.isEmpty &&
          info.referenceMode == .closedTerm)
        let onceCold ← definedReads.lookup once
        let .ok surface := EmitC.Direct.ofImpureType declaration.type | none
        let .ok valueType := ToClight.ofType LP64ClightContext.context surface | none
        match info.callMode with
        | .ordinary =>
            some { name, typeName, cName := info.cName, initName := info.initName, once,
                   onceCold, surface, valueType }
        | _ => none
    | _ => none
  | _ => none

/-- The once reads (`onceRead?`) at every `let` of the body `code`, in every arm of its `cases`,
in the bodies of its join points and local functions and after its stores and reference-count
nodes, in order, with repetitions. -/
partial def codeReads (functions : Resolve.FunctionTable) : Code .impure → List Read
  | code@(.let _ next) => (onceRead? functions code).toList ++ codeReads functions next
  | .fun declaration next _ | .jp declaration next =>
      codeReads functions declaration.value ++ codeReads functions next
  | .cases cases =>
      cases.alts.toList.flatMap fun alternative => codeReads functions alternative.getCode
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ => codeReads functions next
  | .jmp .. | .return _ | .unreach _ => []

/-- The once reads of the body `code` (`codeReads`), the first read of each closed term, in order,
for a recording `recording` of at most `maxLinkedDeclarations` declarations, and none for a larger
one. -/
def onceReadsWithin (recording : Recording) (functions : Resolve.FunctionTable)
    (code : Code .impure) : List Read :=
  if recording.declarationNames.size ≤ maxLinkedDeclarations then
    (codeReads functions code).foldl
      (fun reads read => if reads.any (·.name == read.name) then reads else reads ++ [read]) []
  else []

/-- The proof `Eq.refl` of `lhs = Except.ok value`, for the kernel to check by evaluating `lhs`,
whose type is `Except ε α` up to reducible definitions. -/
def okRefl (lhs value : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType lhs)
  let rhs := mkAppN (mkConst ``Except.ok type.getAppFn.constLevels!) (type.getAppArgs.push value)
  mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)

/-- The LP64 identifier of the C name `text`. -/
def identifierE (text : String) : Expr :=
  mkApp (mkConst ``LP64ClightContext.sourceIdentifier) (toExpr text)

/-- The proof that the lowered file of the input `inputE` defines the once read `read` as its Clight1
body at the slot type of `read` (`Place.lookupE`). -/
def definedE (inputE : Expr) (read : Read) : MetaM Expr :=
  let idsE := mkApp2 (mkConst ``EndToEnd.lp64OnceIds) (toExpr read.once) (toExpr read.onceCold)
  Place.lookupE inputE read.once (mkApp (mkConst ``OnceHeaderClight.Identifiers.once) idsE)
    (mkApp (mkConst ``Clight.GlobDef.function) (mkApp (mkConst ``Clight.Fundef.internal)
      (mkApp2 (mkConst ``OnceHeaderClight.clight1TypedFunction) idsE (toExpr read.valueType))))

/-- `definedE` for a read through `lean_obj_once`, whose Clight1 body has the pointer type of the
once read itself. -/
def objectDefinedE (inputE : Expr) (read : Read) : MetaM Expr :=
  let idsE := mkApp2 (mkConst ``EndToEnd.lp64OnceIds) (toExpr read.once) (toExpr read.onceCold)
  Place.lookupE inputE read.once (mkApp (mkConst ``OnceHeaderClight.Identifiers.once) idsE)
    (mkApp (mkConst ``Clight.GlobDef.function) (mkApp (mkConst ``Clight.Fundef.internal)
      (mkApp (mkConst ``OnceHeaderClight.clight1Function) idsE)))

/-- The IR type `.const typeName []` of the read `read`. -/
def typeE (read : Read) : Expr :=
  mkApp2 (mkConst ``Lean.Expr.const) (toExpr read.typeName)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Lean.Level))

/-- The once target `Closing.Input.onceTarget` of the read `read` of the input `inputE`, at the
LP64 identifiers of the C names of its global, once cell and initializer, with its facts proved by
`Eq.refl` for the kernel to check, those on the lowered file at the places of the definitions
(`Place`). -/
def targetE (inputE : Expr) (read : Read) : MetaM Expr := do
  let surfaceE := toExpr read.surface
  let valueTypeE := toExpr read.valueType
  let stringOption := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
  let readName := mkApp2 (mkConst ``Eq.refl [Level.one]) stringOption
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``String) (toExpr read.once))
  let initE := identifierE read.initName
  return mkAppN (mkConst ``Closing.Input.onceTarget)
    #[inputE, toExpr read.name, toExpr read.typeName, toExpr read.once, toExpr read.onceCold,
      surfaceE, valueTypeE, identifierE read.cName, identifierE (read.cName ++ "_once"),
      initE, ← okRefl (mkApp (mkConst ``Direct.ofImpureType) (typeE read)) surfaceE,
      ← okRefl (mkApp2 (mkConst ``ToClight.ofType) (mkConst ``LP64ClightContext.context) surfaceE)
        valueTypeE,
      readName, ← definedE inputE read, ← Place.definedE inputE read.initName initE]

/-- The type of an entry of a table of once cells: a name, an IR type and two identifiers. -/
def cellType : Expr :=
  let identifierType := mkConst ``Clight.Ident
  mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Lean.Expr)
      (mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType identifierType))

/-- The table of once cells `[(c, type, slot, cell), ...]` of the reads `reads`
(`OnceTarget.entry` of their targets). -/
def cellsE (reads : List Read) : MetaM Expr := do
  let identifierType := mkConst ``Clight.Ident
  let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType identifierType
  let typedType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Lean.Expr) pairType
  mkListLit cellType <| reads.map fun read =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) typedType (toExpr read.name)
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Lean.Expr) pairType (typeE read)
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) identifierType identifierType
          (identifierE read.cName) (identifierE (read.cName ++ "_once"))))

/--
The body `codeE` certified over the generated callee `calleeE` with no ground static, or with the
ground statics `staticsE?`, at the table `cellsE` of the once cells of the reads `reads` of the
input `inputE` (`CalleeBodyReadyWith`, counted when `counted`), for the certificate `certificateE`,
the program `programE`, the runtime `runtimeE`, the declarations `declarations`, the primitives
`primitivesE` and the profile `profileE` of the callee route: the witness of `Body.search` over the
call table of `Statics.callTable` (the header targets of `headers?` at the function map of their
links, and otherwise no call target and no function), the statics `staticsE?` (none by default) and
the once targets of `reads` (`targetE`), which must have no hole, and one kernel evaluation of
`BodyModule.validate` on it (`BodyModule.validate_sound`); with `counted`, the search and one kernel
evaluation of `BodyModule.validateAt` at `counted = true`, which certifies the nonpersistent
increments too (`BodyModule.validateAt_sound`). It returns the type, the proof and the short form of
the witness, and throws when the witness has a hole. The projection identifiers are `idsE`
(`EndToEnd.dispatcherIds` by default).
-/
def bodyReady (certificateE programE runtimeE declarations primitivesE calleeE profileE inputE
    cellsE codeE : Expr) (reads : List Read) (headers? : Option Statics.HeaderCalls := none)
    (staticsE? : Option Expr := none) (counted : Bool := false)
    (idsE : Expr := mkConst ``EndToEnd.dispatcherIds) :
    MetaM (Expr × Expr × String) := do
  let (functionsE, callTargetsE, targetNames) ← Statics.callTable programE headers?
  let entryType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
    (mkConst ``Clight.Ident)
  let staticsE := staticsE?.getD (mkApp (mkConst ``List.nil [.zero]) entryType)
  let targetsE ← mkListLit (mkApp (mkConst ``OnceTarget) programE)
    (← reads.mapM (targetE inputE))
  let moduleE := mkApp5 (mkConst ``BodyModule.mk) programE functionsE callTargetsE staticsE
    targetsE
  let context : Body.SearchContext :=
    { profile := profileE, module := moduleE, P := declarations, callee := calleeE,
      targetNames, checkNodes := false, onceNames := (reads.map (·.name)).toArray, counted }
  let (witness, holes) ← (Body.search context codeE).run #[]
  unless holes.isEmpty do
    throwError "the witness {Body.witnessFormat witness} of the body at its once reads has holes"
  let witnessE ← Body.witnessExpr witness
  let valid ← if counted then
      mkAppM ``BodyModule.validateAt
        #[profileE, moduleE, declarations, calleeE, toExpr true, witnessE, codeE]
    else mkAppM ``BodyModule.validate #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
  let validEq ← mkEq valid (mkConst ``Bool.true)
  let type ← mkAppM ``CalleeBodyReadyWith
    #[certificateE, programE, runtimeE, idsE, declarations,
      primitivesE, functionsE, ← Body.joinedCallee calleeE, toExpr counted, staticsE, cellsE,
      mkConst ``Bool.false, mkConst ``Bool.false, codeE]
  let goal ← mkFreshExprMVar type
  Body.applyWith goal.mvarId!
    (if counted then ``BodyModule.validateAt_sound else ``BodyModule.validate_sound)
    #[← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) validEq]
  return (type, ← instantiateMVars goal, toString (Body.witnessFormat witness))

/-- The `let` and the rest of the body `codeE` of a once read: the declaration and the body after
it, by kernel reduction, or `none` when the body is no `let`. -/
def letParts? (codeE : Expr) : MetaM (Option (Expr × Expr)) := do
  let head ← Body.kernelWhnf codeE
  match head.getAppFnArgs with
  | (``Code.let, #[_, declaration, next]) => return some (declaration, next)
  | _ => return none

/-- The scalar once reads at the head of the body `code`, whose expression is `codeE`, after the
reads `chain`: one `let` after the other, each a once read (`onceRead?`) of a scalar once kind
(`scalarKind?`) of a closed term that no earlier read of the head reads, with its kind and its
`let` by kernel reduction (`letParts?`), up to the first `let` that is no such read; and the rest
of the body and its expression. -/
partial def headReads (functions : Resolve.FunctionTable) (code : Code .impure) (codeE : Expr)
    (chain : List (Read × OnceHeaderClight.ScalarOnceKind × Expr) := []) :
    MetaM (List (Read × OnceHeaderClight.ScalarOnceKind × Expr) × Code .impure × Expr) := do
  let stop := (chain, code, codeE)
  let some read := onceRead? functions code | return stop
  let some kind := scalarKind? read.once | return stop
  if chain.any (·.1.name == read.name) then return stop
  let .let _ next := code | return stop
  let some (letE, nextE) ← letParts? codeE | return stop
  headReads functions next nextE (chain ++ [(read, kind, letE)])

/-- The join declarations at the head of the body `code`, whose expression is `codeE`, after the
declarations `joins`: one `jp` after the other, each with its declaration by kernel reduction, up
to the first node that is no `jp`; and the rest of the body and its expression. -/
partial def headJoins (code : Code .impure) (codeE : Expr)
    (joins : List (FunDecl .impure × Expr) := []) :
    MetaM (List (FunDecl .impure × Expr) × Code .impure × Expr) := do
  let stop := (joins, code, codeE)
  let .jp declaration next := code | return stop
  let head ← Body.kernelWhnf codeE
  match head.getAppFnArgs with
  | (``Code.jp, #[_, declarationE, nextE]) =>
      headJoins next nextE (joins ++ [(declaration, declarationE)])
  | _ => return stop

/-- The arguments of `Closing.Input.ScalarColdRead.mk` that a once read fixes: the LP64
identifiers `slot`, `cell` and `init` of its global, once cell and initializer, the kernel's check
`checked` (`Closing.Input.onceReadCheck`, by `Eq.refl true` at the place of the initializer in the
lowered file, `Place`), the Surface C type `surfaceEmission` and the slot type `slotLowering` of the
IR type `type` of the `let` (by `Eq.refl`) and the definition `defined` of the once read in the
lowered program (`definedE`); and the equation `shape` of the body (by `Eq.refl`). -/
structure ReadProofs where
  slot : Expr
  cell : Expr
  init : Expr
  shape : Expr
  checked : Expr
  surfaceEmission : Expr
  slotLowering : Expr
  defined : Expr
  type : Expr

/-- The `ReadProofs` of the once read `read` of the `let` `letE` of the input `inputE`, where the
slot, the cell and the initializer are the LP64 identifiers of the C names `cName`,
`cName ++ "_once"` and `initName`. -/
def readProofs (inputE letE : Expr) (read : Read) : MetaM ReadProofs := do
  let slotE := identifierE read.cName
  let cellE := identifierE (read.cName ++ "_once")
  let initE := identifierE read.initName
  let surfaceE := toExpr read.surface
  let valueTypeE := toExpr read.valueType
  let codeType := mkApp (mkConst ``Code) (mkConst ``Purity.impure)
  let shape := mkApp2 (mkConst ``Eq.refl [Level.one]) codeType
    (mkApp (mkConst ``Closing.Input.code) inputE)
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let checked := match ← Place.placeE? inputE read.initName initE with
    | some (placeE, found) => mkAppN (mkConst ``Closing.Input.onceReadCheck_of_getElem?)
        #[inputE, letE, toExpr read.name, toExpr read.once, toExpr read.onceCold, slotE, cellE,
          initE, placeE, found, refl]
    | none => refl
  let typeE ← whnfR (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) letE)
  let surfaceEmission ← okRefl (mkApp (mkConst ``Direct.ofImpureType) typeE) surfaceE
  let slotLowering ← okRefl
    (mkApp2 (mkConst ``ToClight.ofType) (mkConst ``LP64ClightContext.context) surfaceE) valueTypeE
  return { slot := slotE, cell := cellE, init := initE, shape, checked, surfaceEmission,
           slotLowering, defined := ← definedE inputE read, type := typeE }

/--
The claim of the once route and its proof: for every map `value` from names to source values whose
value at the name of each entry of the table `cellsE` of once cells has the IR type of the entry
(`GeneratedValueType`), `OnceCallRefines programE (OnceStatics.mk (cellsE.map ...) value)
functionE declarationE codeE`, from the entry facts `entryReadyE` and body facts `bodyE` of the
input `inputE` and the theorem `bodyReadyE` of its body at `cellsE` and the runtime
`EndToEnd.dispatcher programE` (`Closing.Input.CalleeEntryReady.onceCellsCallRefines`), with the
premises on the names of the table by the kernel's check `Closing.Input.onceCellsCheck`; at a body
with the header calls `headers?`, from the theorem at the function map of their links, with the
links, their proof and the check that no cell is linked (by `Eq.refl true`;
`Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines`). At a body that also reads the ground
statics `staticsE?`, the claim is `EndToEnd.WarmCallRefines` over the stored values of the statics
and the cells (`StaticValues.storedWithCells`), under the premises `StaticValues.Placed` and
`OnceStatics.Warm`, with the kernel's check `Closing.Input.groundTableCheck` of the statics and,
at header calls, the check that no static is linked (by `Eq.refl true`;
`Closing.Input.CalleeEntryReady.staticOnceCellsCallRefines`, `staticOnceCellsLinkedCallRefines`).
With `scalar` (a static at a scalar IR type, `Statics.scalarValued`), the premise on the statics is
`StaticValues.PlacedAt` at `Closing.Input.directContext inputE`, with the kernel's check
`Closing.Input.staticTableCheck` (`staticOnceCellsCallRefinesAt`,
`staticOnceCellsLinkedCallRefinesAt`). With `counted` (a theorem `bodyReadyE` at
`counted = true`), the claim is `WarmCountedRefines` over the stored values of the statics
`staticsE?` (none by default) and the cells, under the premises `StaticValues.PlacedAt` and
`OnceStatics.Warm`, from the callers whose memory is also `CountsReady 0`, with the kernel's check
`Closing.Input.staticTableCheck` of the statics and the checks that no cell and no static is linked
(`Closing.Input.CalleeEntryReady.onceCellsCountedRefines`, at the links of the header calls or at
no link). The counted claim is at the runtime and projection identifiers `countedAt?`
(`EndToEnd.WarmCountedRefinesAt`), and by default at `EndToEnd.dispatcher programE` and
`EndToEnd.dispatcherIds` (`EndToEnd.WarmCountedRefines`).
-/
def refinesClaim (inputE entryReadyE bodyE bodyReadyE cellsE programE functionE declarationE
    codeE : Expr) (headers? : Option Statics.HeaderCalls := none)
    (staticsE? : Option Expr := none) (scalar : Bool := false) (counted : Bool := false)
    (countedAt? : Option (Expr × Expr) := none) :
    MetaM (Expr × Expr) := do
  let (countedRuntimeE, countedIdsE) := countedAt?.getD
    (mkApp (mkConst ``EndToEnd.dispatcher) programE, mkConst ``EndToEnd.dispatcherIds)
  let checkedType ← mkEq (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) inputE cellsE)
    (mkConst ``Bool.true)
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let checked ← mkExpectedTypeHint refl checkedType
  let facts := mkApp3 (mkConst ``Closing.Input.of_onceCellsCheck) inputE cellsE checked
  let notOwn ← mkAppM ``And.left #[facts]
  let externs ← mkAppM ``And.right #[facts]
  let groundChecked? ← staticsE?.mapM fun staticsE => do
    mkExpectedTypeHint refl (← mkEq
      (mkApp2 (mkConst (if scalar || counted then ``Closing.Input.staticTableCheck
        else ``Closing.Input.groundTableCheck)) inputE staticsE) (mkConst ``Bool.true))
  let entryType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
    (mkConst ``Clight.Ident)
  let pointersE := staticsE?.getD (mkApp (mkConst ``List.nil [.zero]) entryType)
  let pointersChecked ← mkExpectedTypeHint refl (← mkEq
    (mkApp2 (mkConst ``Closing.Input.staticTableCheck) inputE pointersE) (mkConst ``Bool.true))
  let (linksE, linkedE) := match headers? with
    | some headers => (headers.links, headers.linked)
    | none => (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  -- `fun _ => rfl` at `true = true → setsGuarded true [] [] code = true`: the setter check of the
  -- body, evaluated once by the kernel (`CertiLean.Runtime.setsGuarded`).
  let setsGuardedE := mkApp4 (mkConst ``CertiLean.Runtime.setsGuarded) (mkConst ``Bool.true)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``CertiLean.Runtime.JoinContract))
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``CertiLean.Runtime.SetGuard)) codeE
  let guardedE := mkLambda `allowed .default (← mkEq (toExpr true) (toExpr true))
    (← mkExpectedTypeHint refl (← mkEq setsGuardedE (mkConst ``Bool.true)))
  let partialE := if counted then
      mkAppN (mkConst ``Closing.Input.CalleeEntryReady.onceCellsCountedRefines)
        #[inputE, entryReadyE, bodyE, linksE, linkedE, pointersE, cellsE, pointersChecked, notOwn,
          externs, refl, refl, toExpr true, countedRuntimeE, countedIdsE, bodyReadyE,
          guardedE]
    else match staticsE?, groundChecked?, headers? with
    | some staticsE, some groundChecked, none =>
        mkAppN (mkConst (if scalar
            then ``Closing.Input.CalleeEntryReady.staticOnceCellsCallRefinesAt
            else ``Closing.Input.CalleeEntryReady.staticOnceCellsCallRefines))
          #[inputE, entryReadyE, bodyE, staticsE, cellsE, groundChecked, notOwn, externs,
            bodyReadyE]
    | some staticsE, some groundChecked, some headers =>
        mkAppN (mkConst (if scalar
            then ``Closing.Input.CalleeEntryReady.staticOnceCellsLinkedCallRefinesAt
            else ``Closing.Input.CalleeEntryReady.staticOnceCellsLinkedCallRefines))
          #[inputE, entryReadyE, bodyE, headers.links, headers.linked, staticsE, cellsE,
            groundChecked, notOwn, externs, refl, refl, bodyReadyE]
    | _, _, none =>
        mkAppN (mkConst ``Closing.Input.CalleeEntryReady.onceCellsCallRefines)
          #[inputE, entryReadyE, bodyE, cellsE, notOwn, externs, bodyReadyE]
    | _, _, some headers =>
        mkAppN (mkConst ``Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines)
          #[inputE, entryReadyE, bodyE, headers.links, headers.linked, cellsE, notOwn, externs,
            refl, bodyReadyE]
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
  withLocalDeclD `value valueType fun value => do
    let typedType := (← whnfR (← Meta.instantiateForall (← inferType partialE) #[value]))
      |>.bindingDomain!
    withLocalDeclD `typed typedType fun typed => do
      let conclusion ← Meta.instantiateForall (← inferType partialE) #[value, typed]
      let arguments := conclusion.getAppArgs
      let type := if counted then match countedAt? with
          | some (runtimeE, idsE) => mkAppN (mkConst ``WarmCountedRefinesAt)
              #[programE, runtimeE, idsE, arguments[3]!, arguments[4]!, functionE, declarationE,
                codeE]
          | none => mkAppN (mkConst ``WarmCountedRefines)
              #[programE, arguments[3]!, arguments[4]!, functionE, declarationE, codeE]
        else if staticsE?.isSome then
          mkAppN (mkConst ``WarmCallRefines)
            #[programE, arguments[1]!, arguments[2]!, functionE, declarationE, codeE]
        else mkAppN (mkConst ``OnceCallRefines)
          #[programE, arguments[1]!, functionE, declarationE, codeE]
      return (← mkForallFVars #[value, typed] type,
        ← mkLambdaFVars #[value, typed] (mkApp2 partialE value typed))

/-- The proof of `∀ x ∈ [a₁, …, aₖ], p x` for the elements `aᵢ` of the type `type`, from the
proofs of `p aᵢ` (`List.forall_mem_cons`, `List.forall_mem_nil`). -/
def forallMemE (type p : Expr) : List (Expr × Expr) → MetaM Expr
  | [] => mkAppM ``List.forall_mem_nil #[p]
  | (element, proof) :: rest => do
      let iff ← mkAppOptM ``List.forall_mem_cons
        #[some type, some p, some element, some (← mkListLit type (rest.map (·.1)))]
      mkAppM ``Iff.mpr #[iff, ← mkAppM ``And.intro #[proof, ← forallMemE type p rest]]

/--
The claim of the once route from cold or warm caller worlds and its proof, at the scalar once reads
`chain` at the head of the body `codeE` (`headReads`: each read with its scalar once kind and its
`let`), before the body `nextE`: for every map `value` from names to source values and, at each
read of a closed term `c`, a proof that `value c` has the IR type of its `let`
(`GeneratedValueType`), every internal function `initFunction` that the lowered program defines
at the initializer of `c` and the premise `EndToEnd.OnceInitRefines programE initFunction
(value c)` (the initializer takes no parameter and every run of it at the runtime of
the claims returns a value related to `value c`, not proved),
`OnceColdCallRefines programE (OnceStatics.mk [(c₁, slot₁, cell₁), …] value) functionE
declarationE codeE`, by `Closing.Input.CalleeEntryReady.onceColdReadsCallRefines` with the
`ReadProofs` of the reads, the proof by `decide` that their cells are apart
(`Closing.Input.ScalarColdRead.Apart`) and the theorem `bodyReadyE` of `nextE` at the runtime
`EndToEnd.onceColdDispatcher programE`; at a body with the header calls `headers?`, with their
links, their proof and the check that no read is linked (by `Eq.refl true`), and otherwise with no
link. The premises are those of the theorem, with `programE` for the program of the input. With
`claim?`, the proof is `claim readsE shape apart value typed initRefines` instead, at the list
`readsE` of the reads, the equation `shape` of the body, the proof `apart`, the map `value` and the
proofs `typed` and `initRefines` of the reads (the join route's claim from cold or warm cells),
and `entryReadyE`, `bodyE` and `bodyReadyE` are not used. With `initial? = some coldE`, at the
theorem `coldE` of that claim, it is the claim from the initial memory of the program instead,
`OnceInitialRefines programE (OnceStatics.mk [(c₁, slot₁, cell₁), …] value) functionE declarationE
codeE` under the same premises, by `OnceColdCallRefines.initial_of_reads` with the kernel's check
`OnceStatics.cellsDefinedCheck` of the cells at the chunks of the kinds of the reads (by
`Eq.refl true`) and `coldE` applied to the premises.
-/
def refinesColdClaim (inputE entryReadyE bodyE nextE bodyReadyE programE functionE declarationE
    codeE : Expr) (chain : List (Read × OnceHeaderClight.ScalarOnceKind × Expr))
    (headers? : Option Statics.HeaderCalls := none)
    (claim? : Option (Expr → Expr → Expr → Expr → Expr → Expr → MetaM Expr) := none)
    (initial? : Option Expr := none) : MetaM (Expr × Expr) := do
  let proofs ← chain.mapM fun (read, _, letE) => readProofs inputE letE read
  let some first := proofs.head? | throwError "no once read at the head of the body"
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let linkType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
    (mkConst ``Clight.Function)
  let (linksE, linkedE) := match headers? with
    | some headers => (headers.links, headers.linked)
    | none => (mkApp (mkConst ``List.nil [.zero]) linkType, Calls.externLinksNil)
  let readType := mkApp (mkConst ``Closing.Input.ScalarColdRead) inputE
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
  let entries := (chain.zip proofs).zipIdx
  let suffix (index : Nat) : String := if chain.length == 1 then "" else toString (index + 1)
  -- `Closing.Input.ScalarColdRead.mk` of a read up to its initializer and its definition.
  let partialRead (read : Read) (kind : OnceHeaderClight.ScalarOnceKind) (letE : Expr)
      (p : ReadProofs) (initFunction : Expr) : Expr :=
    mkAppN (mkConst ``Closing.Input.ScalarColdRead.mk)
      #[inputE, letE, toExpr read.name, toExpr kind, toExpr read.valueType, p.slot, p.cell, p.init,
        initFunction, p.checked, p.surfaceEmission, p.slotLowering, p.defined]
  -- The premises of a read: its typing, its initializer, the definition and the refinement of it.
  let readDeclarations
      (entry : ((Read × OnceHeaderClight.ScalarOnceKind × Expr) × ReadProofs) × Nat) :
      Array (Name × (Array Expr → MetaM Expr)) :=
    let (((read, kind, letE), p), index) := entry
    #[(.mkSimple s!"typed{suffix index}", fun xs =>
        pure (mkApp2 (mkConst ``GeneratedValueType) (mkApp xs[0]! (toExpr read.name)) p.type)),
      (.mkSimple s!"initFunction{suffix index}", fun _ => pure (mkConst ``Clight.Function)),
      (.mkSimple s!"initDefined{suffix index}", fun xs => do
        let partialE := partialRead read kind letE p xs[2 + 4 * index]!
        return (← whnfR (← inferType partialE)).bindingDomain!),
      (.mkSimple s!"initRefines{suffix index}", fun xs =>
        pure (mkApp3 (mkConst ``OnceInitRefines) programE xs[2 + 4 * index]!
          (mkApp xs[0]! (toExpr read.name))))]
  let declarations : Array (Name × (Array Expr → MetaM Expr)) :=
    #[(`value, fun _ => pure valueType)] ++ entries.toArray.flatMap readDeclarations
  withLocalDeclsD declarations fun xs => do
    let value := xs[0]!
    let reads := entries.map fun (((read, kind, letE), p), index) =>
      mkApp (partialRead read kind letE p xs[2 + 4 * index]!) xs[3 + 4 * index]!
    let readsE ← mkListLit readType reads
    let apart ← mkDecideProof (← mkAppM ``List.Pairwise
      #[mkApp (mkConst ``Closing.Input.ScalarColdRead.Apart) inputE, readsE])
    let typedP ← withLocalDeclD `read readType fun read => do
      mkLambdaFVars #[read] (mkApp2 (mkConst ``GeneratedValueType)
        (mkApp value (mkApp2 (mkConst ``Closing.Input.ScalarColdRead.name) inputE read))
        (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure)
          (mkApp2 (mkConst ``Closing.Input.ScalarColdRead.declaration) inputE read)))
    let initP ← withLocalDeclD `read readType fun read => do
      mkLambdaFVars #[read] (mkApp3 (mkConst ``OnceInitRefines)
        (mkApp (mkConst ``Closing.Input.program) inputE)
        (mkApp2 (mkConst ``Closing.Input.ScalarColdRead.initFunction) inputE read)
        (mkApp value (mkApp2 (mkConst ``Closing.Input.ScalarColdRead.name) inputE read)))
    let typed ← forallMemE readType typedP
      (reads.zipIdx.map fun (read, index) => (read, xs[1 + 4 * index]!))
    let initRefines ← forallMemE readType initP
      (reads.zipIdx.map fun (read, index) => (read, xs[4 + 4 * index]!))
    let proof ← match initial?, claim? with
      | some coldE, _ => pure (mkAppN (mkConst ``OnceColdCallRefines.initial_of_reads)
          #[inputE, readsE, value, functionE, declarationE, codeE, typed, refl, mkAppN coldE xs])
      | none, some claim => claim readsE first.shape apart value typed initRefines
      | none, none => pure (mkAppN
          (mkConst ``Closing.Input.CalleeEntryReady.onceColdReadsCallRefines)
          #[inputE, entryReadyE, bodyE, linksE, linkedE, readsE, nextE, first.shape, apart, refl,
            bodyReadyE, value, typed, initRefines])
    let identifierType := mkConst ``Clight.Ident
    let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType identifierType
    let entryType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) pairType
    let cellsE ← mkListLit entryType <| entries.map fun (((read, _, _), p), _) =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) pairType (toExpr read.name)
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) identifierType identifierType p.slot p.cell)
    let head := if initial?.isSome then ``OnceInitialRefines else ``OnceColdCallRefines
    let type := mkAppN (mkConst head)
      #[programE, mkApp2 (mkConst ``OnceStatics.mk) cellsE value, functionE, declarationE, codeE]
    return (← mkForallFVars xs type, ← mkLambdaFVars xs proof)

/-- The object once read at the head of the body `code`, whose expression is `codeE`: a once read
(`onceRead?`) through `lean_obj_once`, with its `let` by kernel reduction (`letParts?`), and the
rest of the body and its expression; none when the body starts with no such read. -/
def headObjectRead? (functions : Resolve.FunctionTable) (code : Code .impure) (codeE : Expr) :
    MetaM (Option (Read × Expr × Code .impure × Expr)) := do
  let some read := onceRead? functions code | return none
  unless read.once == OnceHeaderClight.onceName do return none
  let .let _ next := code | return none
  let some (letE, nextE) ← letParts? codeE | return none
  return some (read, letE, next, nextE)

/--
The claim of the once route from cold or warm caller worlds and its proof, at the object once read
`read` of the `let` `letE` at the head of the body `codeE`, before the body `nextE`: for every map
`value` from names to source values whose value at the closed term `c` of the read has the IR
type `τ` of its `let` (`GeneratedValueType`) and is an object, every internal function
`initFunction` that the lowered program defines at the initializer of `c`, and every source run
`initRun` of that initializer under the premise `EndToEnd.ObjectInitRefines programE initFunction
initRun τ` (not proved), `OnceCellsCallRefines programE (OnceStatics.mk [(c, slot, cell)] value)
(onceInitsAt c initRun) functionE declarationE codeE`, by
`Closing.Input.CalleeEntryReady.onceObjectInitCallRefines` with the read
`Closing.Input.ObjectColdRead.mk` (the `ReadProofs` of the read, with the slot type by `Eq.refl`
and the definition of `lean_obj_once` as its Clight1 body by `objectDefinedE`), the proof by
`Eq.refl` that the header links of `headers?` (none by default) do not link `c`, and the theorem
`bodyReadyE` of `nextE` at the runtime `EndToEnd.onceColdDispatcher programE`.
-/
def refinesObjectColdClaim (inputE entryReadyE bodyE nextE bodyReadyE programE functionE
    declarationE codeE letE : Expr) (read : Read) (headers? : Option Statics.HeaderCalls := none) :
    MetaM (Expr × Expr) := do
  let p ← readProofs inputE letE read
  let idsE := mkApp2 (mkConst ``EndToEnd.lp64OnceIds) (toExpr read.once) (toExpr read.onceCold)
  let defined ← objectDefinedE inputE read
  let slotLowering ← okRefl
    (mkApp2 (mkConst ``ToClight.ofType) (mkConst ``LP64ClightContext.context)
      (toExpr read.surface))
    (mkApp (mkConst ``OnceHeaderClight.objectPointerType) idsE)
  let functionType := mkConst ``Clight.Function
  let linkType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) functionType
  let (linksE, linkedE) := match headers? with
    | some headers => (headers.links, headers.linked)
    | none => (mkApp (mkConst ``List.nil [.zero]) linkType, Calls.externLinksNil)
  let unlinked := mkApp2 (mkConst ``Eq.refl [Level.one])
    (mkApp (mkConst ``Option [.zero]) functionType)
    (mkApp (mkConst ``Option.none [.zero]) functionType)
  let stateType := mkConst ``CertiLean.Runtime.State
  let sourceValue := mkConst ``CertiLean.Runtime.Value
  let runType ← mkArrow stateType (← mkArrow stateType (← mkArrow sourceValue (mkSort .zero)))
  -- `Closing.Input.ObjectColdRead.mk` of the read up to the definition of its initializer.
  let partialRead (initFunction : Expr) : Expr :=
    mkAppN (mkConst ``Closing.Input.ObjectColdRead.mk)
      #[inputE, letE, toExpr read.name, toExpr read.surface, p.slot, p.cell, p.init, initFunction,
        p.checked, p.surfaceEmission, slotLowering, defined]
  let declarations : Array (Name × (Array Expr → MetaM Expr)) :=
    #[(`value, fun _ => mkArrow (mkConst ``Name) sourceValue),
      (`typed, fun xs =>
        pure (mkApp2 (mkConst ``GeneratedValueType) (mkApp xs[0]! (toExpr read.name)) p.type)),
      (`stored, fun xs =>
        pure (mkApp (mkConst ``CertiLean.Runtime.Value.IsObject)
          (mkApp xs[0]! (toExpr read.name)))),
      (`initFunction, fun _ => pure functionType),
      (`initDefined, fun xs => do
        return (← whnfR (← inferType (partialRead xs[3]!))).bindingDomain!),
      (`initRun, fun _ => pure runType),
      (`initRefines, fun xs =>
        pure (mkApp4 (mkConst ``ObjectInitRefines) programE xs[3]! xs[5]! p.type))]
  withLocalDeclsD declarations fun xs => do
    let proof := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.onceObjectInitCallRefines)
      #[inputE, entryReadyE, bodyE, linksE, linkedE, mkApp (partialRead xs[3]!) xs[4]!, nextE,
        p.shape, unlinked, bodyReadyE, xs[0]!, xs[1]!, xs[2]!, xs[5]!, xs[6]!]
    let identifierType := mkConst ``Clight.Ident
    let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType identifierType
    let entryType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) pairType
    let cellsE ← mkListLit entryType
      [mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) pairType (toExpr read.name)
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) identifierType identifierType p.slot p.cell)]
    let type := mkAppN (mkConst ``OnceCellsCallRefines)
      #[programE, mkApp2 (mkConst ``OnceStatics.mk) cellsE xs[0]!,
        mkApp2 (mkConst ``onceInitsAt) (toExpr read.name) xs[5]!, functionE, declarationE, codeE]
    return (← mkForallFVars xs type, ← mkLambdaFVars xs proof)

/-- The names `names` in a sentence: `a`, `a` and `b`, or `a`, `b` and `c`. -/
def namesText (names : List Name) : String :=
  match names.reverse with
  | [] => ""
  | [name] => s!"`{name}`"
  | last :: rest =>
      ", ".intercalate (rest.reverse.map fun name => s!"`{name}`") ++ s!" and `{last}`"

/-- The docstring of the table `f.certified.cells` of the once route, of the closed terms `names`
that the body reads. -/
def cellsDoc (f : Name) (names : List Name) : String :=
  s!"The once cells that the body of `{f}` reads, of the closed terms {namesText names}: for each, \
    its name, its IR type and the LP64 identifiers of its slot `c` and its cell `c_once` \
    (`OnceTarget.entry` of its once target, `Closing.Input.onceTarget`)."

/-- The docstring of the theorem `f.certified.body_ready` of the once route, on the witness with the
short form `witnessText`, at the runtime `runtime` of the program under the profile `profile`:
`EndToEnd.dispatcher` and `BodyProfile.dispatcher` for the warm claim, at the table
`f.certified.cells`, `EndToEnd.onceColdDispatcher` and `BodyProfile.onceCold` for
`f.certified.body_ready_cold` of the cold claim, the body after the once reads at its head
with no once cell; with `linked`, the call table holds the header targets of the links
`f.certified.links` at their function map; with `statics`, the body is certified at the ground
statics `f.certified.statics` too; with `counted`, at `counted = true`
(`BodyModule.validateAt`). -/
def bodyReadyDoc (ns f : Name) (witnessText : String) (runtime : String := "EndToEnd.dispatcher")
    (profile : String := "BodyProfile.dispatcher") (cold : Bool := false) (linked : Bool := false)
    (statics : Bool := false) (counted : Bool := false) : String :=
  let subject := if cold then
      s!"The body after the once reads at the head of the body `{ns ++ `code}`"
    else s!"The body `{ns ++ `code}`"
  let table := if cold then "with no ground static and no once cell"
    else if statics then
      s!"at the ground statics `{ns ++ `statics}` and the once cells `{ns ++ `cells}`"
    else s!"with no ground static at the once cells `{ns ++ `cells}`"
  let functions := if linked then s!"at the function map of the header links `{ns ++ `links}`"
    else "with no function"
  let calls := if linked then s!"the call table with the header targets of `{ns ++ `links}`"
    else "the call table with no call target"
  let (mode, validator, sound) := if counted then
      ("counted", "`BodyModule.validateAt` at `counted = true`", "BodyModule.validateAt_sound")
    else ("not counted", "`BodyModule.validate`", "BodyModule.validate_sound")
  s!"{subject} of `{f}` is certified over the generated callee of its declaration {table} \
    (`CalleeBodyReadyWith`, {mode}, {functions}), for the runtime `{runtime} \
    {ns ++ `program}` and the top-half primitives with the partial applications at the arities \
    of the declaration: one kernel evaluation of {validator} under the profile \
    `{profile}` and {calls} on the witness \
    `{witnessText}` (`{sound}`)."

/-- The docstring of the claim `f.certified.refines` of the once route, of the declaration
`declaration`, whose body reads the closed terms `names`; with `linked`, its calls of the header
links `f.certified.links` run the linked functions; with `statics`, the body also reads the ground
statics `f.certified.statics` and the claim is `EndToEnd.WarmCallRefines` over both tables, under
`StaticValues.PlacedAt` with `scalar`; with `counted`, the claim is `EndToEnd.WarmCountedRefines`
over both tables, under `StaticValues.PlacedAt`, `OnceStatics.Warm` and `CountsReady 0`, and with
`runtime? = some runtime` it is `EndToEnd.WarmCountedRefinesAt` at the runtime `runtime` instead of
`EndToEnd.dispatcher`. -/
def refinesDoc (ns f declaration : Name) (names : List Name) (linked : Bool := false)
    (statics : Bool := false) (scalar : Bool := false) (counted : Bool := false)
    (runtime? : Option String := none) : String :=
  let theoremName := if counted then "onceCellsCountedRefines" else match statics, linked with
    | false, false => "onceCellsCallRefines"
    | false, true => "onceCellsLinkedCallRefines"
    | true, false => "staticOnceCellsCallRefines" ++ (if scalar then "At" else "")
    | true, true => "staticOnceCellsLinkedCallRefines" ++ (if scalar then "At" else "")
  let (tables, claim, premise) := if counted then
      (if statics then s!"over the ground statics `{ns ++ `statics}` and the once statics of the \
          cells `{ns ++ `cells}` of the closed terms {namesText names}"
        else s!"over the once statics of the cells `{ns ++ `cells}` of the closed terms \
          {namesText names}",
        s!"`EndToEnd.WarmCountedRefines{if runtime?.isSome then "At" else ""}` at \
        `StaticValues.storedWithCells`, compiler IR → C refinement under the premises `StaticValues.PlacedAt`, \
        `OnceStatics.Warm` and `CountsReady 0` of the caller world",
        "whose statics hold, at the chunks of their values, values related to them of the IR \
        types of their signatures (`StaticValues.PlacedAt`), whose once cells of these closed \
        terms are filled and whose slots hold target values related to their values \
        (`OnceStatics.Warm`) and whose memory holds the count of each object of the source heap \
        at its `m_rc` field (`CountsReady 0`)")
    else if statics && scalar then
      (s!"over the ground statics `{ns ++ `statics}` and the once statics of the cells \
        `{ns ++ `cells}` of the closed terms {namesText names}",
        "`EndToEnd.WarmCallRefines` at `StaticValues.storedWithCells`, compiler IR → C refinement under the \
        premises `StaticValues.PlacedAt` and `OnceStatics.Warm` of the caller world",
        "whose statics hold, at the chunks of their values, values related to them of the IR \
        types of their signatures (`StaticValues.PlacedAt`) and whose once cells of these closed \
        terms are filled and whose slots hold target values related to their values \
        (`OnceStatics.Warm`)")
    else if statics then
      (s!"over the ground statics `{ns ++ `statics}` and the once statics of the cells \
        `{ns ++ `cells}` of the closed terms {namesText names}",
        "`EndToEnd.WarmCallRefines` at `StaticValues.storedWithCells`, compiler IR → C refinement under the \
        premises `StaticValues.Placed` and `OnceStatics.Warm` of the caller world",
        "whose statics hold words related to their values (`StaticValues.Placed`) and whose once \
        cells of these closed terms are filled and whose slots hold target values related to \
        their values (`OnceStatics.Warm`)")
    else
      (s!"over the once statics of the cells `{ns ++ `cells}` of the closed terms \
        {namesText names}",
        "`EndToEnd.OnceCallRefines`, compiler IR → C refinement under the premise `OnceStatics.Warm` of the caller \
        world",
        "whose once cells of these closed terms are filled and whose slots hold target values \
        related to their values (`OnceStatics.Warm`)")
  let reads := if statics then "each static and each closed term" else "each closed term"
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed, \
    {tables} ({claim}): at every map of names to source values whose value at each of these \
    closed terms has its IR type (`GeneratedValueType`), in the model of the top-half primitives \
    whose calls of {reads} read its value (`Primitives.withWarmCells`) and whose calls of the \
    declaration run its body, every terminating run of the body entered with arguments of the \
    parameter types gives a run of the function in `clightModel {ns ++ `program} \
    ({runtime?.getD "EndToEnd.dispatcher"} {ns ++ `program})`" ++
    (if linked then s!", whose calls of the Lean functions of the header links `{ns ++ `links}` \
      run the linked Clight functions (`Header.ExternLink`)" else "") ++
    s!", from every caller world {premise}, to the related final state and a result of the \
    generated type of the declaration's result type \
    (`Closing.Input.CalleeEntryReady.{theoremName}`)."

/-- The docstring of the claim `f.certified.refines_cold` of the once route, of the declaration
`declaration`, whose body starts with the scalar once reads of the closed terms `names`; with
`linked`, its calls of the header links `f.certified.links` run the linked functions. -/
def refinesColdDoc (ns f declaration : Name) (names : List Name) (linked : Bool := false) :
    String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed, \
    over the once statics of the closed terms {namesText names}, from every caller world whose \
    once cells of these closed terms are cold or warm (`EndToEnd.OnceColdCallRefines`, compiler IR → C refinement \
    under the premises `OnceStatics.ColdOrWarm` of the caller world and \
    `EndToEnd.OnceInitRefines` of each initializer): at every map of names to source \
    values whose value at each of these closed terms has its IR type (`GeneratedValueType`) and \
    every internal function that the lowered program defines at the initializer of each, if that \
    function takes no parameter and every run of it in `clightModel {ns ++ `program} \
    (EndToEnd.dispatcher {ns ++ `program})` returns a value related to the value of its closed \
    term, every terminating run of the body (in the model whose calls of each closed term read \
    its value) entered with arguments of the parameter types gives a run of the function at the \
    runtime `EndToEnd.onceColdDispatcher {ns ++ `program}` (`OnceColdCallReturn`)" ++
    (if linked then s!", whose calls of the Lean functions of the header links `{ns ++ `links}` \
      run the linked Clight functions (`Header.ExternLink`)," else "") ++
    s!" whose final memory keeps the reserved blocks outside the slots and the cells of these \
    closed terms, to a result of the generated type of the declaration's result type \
    (`Closing.Input.CalleeEntryReady.onceColdReadsCallRefines`). It states nothing on the cells \
    after the call."

/-- The docstring of the claim `f.certified.refines_initial` of the once route, of the declaration
`declaration`, whose body starts with the scalar once reads of the closed terms `names`. -/
def refinesInitialDoc (ns f declaration : Name) (names : List Name) : String :=
  s!"The cold claim `{ns ++ `refines_cold}` of the declaration `{declaration}` of `{f}` at the \
    initial memory of the program `{ns ++ `program}`, with no premise on the caller world \
    (`EndToEnd.OnceInitialRefines`, compiler IR → C refinement under the premises `EndToEnd.OnceInitRefines` of \
    each initializer): at every map of names to source values whose value at each of the closed \
    terms {namesText names} has its IR type (`GeneratedValueType`) and every internal function \
    that the lowered program defines at the initializer of each, if that function takes no \
    parameter and every run of it in `clightModel {ns ++ `program} (EndToEnd.dispatcher \
    {ns ++ `program})` returns a value related to the value of its closed term, the program has \
    an initial memory with a world at its frontier and a reserved set of valid blocks, related \
    to a source state, in which the once cells of these closed terms are cold or warm with every \
    source cell empty, and the Clight function `{ns ++ `function}` refines the impure LCNF body \
    `{ns ++ `code}` from every caller world whose once cells of these closed terms are cold or \
    warm (`EndToEnd.OnceColdCallRefines`): one kernel evaluation of \
    `OnceStatics.cellsDefinedCheck` on the lowered definitions at the chunks of the kinds of the \
    reads (`EndToEnd.OnceColdCallRefines.initial_of_reads`)."

/-- The docstring of the claim `f.certified.refines_cold` of the once route, of the declaration
`declaration`, whose body starts with the object once read of the closed term `name`; with
`linked`, its calls of the header links `f.certified.links` run the linked functions. -/
def refinesObjectColdDoc (ns f declaration name : Name) (linked : Bool := false) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed, \
    over the once cells of the source model of the caller world with the initializer of the \
    closed term `{name}`, from every caller world whose once cell of `{name}` is cold or warm \
    (`EndToEnd.OnceCellsCallRefines`, compiler IR → C refinement under the premises `OnceStatics.ColdOrWarm` of \
    the caller world and `EndToEnd.ObjectInitRefines` of the initializer): at every map of \
    names to source values whose value at `{name}` is an object of its IR type \
    (`GeneratedValueType`), every internal function that the lowered program defines at the \
    initializer of `{name}` and every source run of the initializer, if that function takes no \
    parameter and every source run is a run of it in `clightModel {ns ++ `program} \
    (EndToEnd.dispatcher {ns ++ `program})` that keeps the local variables and returns an \
    object of the IR type whose reach is made of constructors, every terminating run of the \
    body in the model whose call of `{name}` reads its source cell, or runs the initializer \
    when the cell is empty (`Primitives.withOnceCells` at `EndToEnd.onceInitsAt`), entered \
    with arguments of the parameter types gives a run of the function at the runtime \
    `EndToEnd.onceColdDispatcher {ns ++ `program}`" ++
    (if linked then s!", whose calls of the Lean functions of the header links `{ns ++ `links}` \
      run the linked Clight functions (`Header.ExternLink`)," else "") ++
    s!" whose final memory keeps the reserved blocks outside the slot and the cell of `{name}`, \
    to a result of the generated type of the declaration's result type \
    (`Closing.Input.CalleeEntryReady.onceObjectInitCallRefines`). It states nothing on the \
    cells after the call."

/-- The outcome of an attempt at the cold claim `f.certified.refines_cold` of the once route:
`notApplicable` (the body has no chain of scalar once reads at its head, or a once read follows
the chain), `proved` with the kernel cost of its theorems (with `f.certified.refines_initial` when
`addInitialClaim` adds it), or `failed` with the message of the error that stopped the attempt (an
elaboration error, a kernel rejection of one of the theorems, or too few heartbeats left for it,
`needHeartbeats`). -/
inductive ColdOutcome where
  | notApplicable
  | proved (cost : KernelCost)
  | failed (error : String)

/-- The error of a `failed` outcome, none otherwise. -/
def ColdOutcome.failure? : ColdOutcome → Option String
  | .failed error => some error
  | _ => none

/-- Runs the attempt `attempt` at the cold claim `claim`: `proved` with its cost when it returns one,
`notApplicable` when it returns none, and `failed` with the message of the error on one line when
it throws, in which case the environment is restored to the one before the attempt (no theorem of
the attempt stays) and a limit is recorded for `claim` (`claimFails`). -/
def tryCold (claim : Name) (attempt : Elab.Term.TermElabM (Option KernelCost)) :
    Elab.Term.TermElabM ColdOutcome := do
  attemptOr (limits := false) (do
    return match ← attempt with
      | some cost => .proved cost
      | none => .notApplicable)
    fun error => do
      claimFails claim error
      let text ← error.toMessageData.toString
      return .failed (" ".intercalate ((text.splitOn "\n").map (·.trimAscii.toString)))

/-- The attempt at the claim `f.certified.refines_initial` of the once route in the namespace `ns`,
after its cold claim `f.certified.refines_cold` of kernel cost `coldKernel`: `claim (some coldE)`
states and proves it at the theorem `coldE` of the cold claim (`refinesColdClaim` at `initial?`),
and `addTheorem` adds it with the docstring `doc`. It returns the kernel cost of the theorem, or
the zero cost when one more kernel time of the cold claim does not fit in the heartbeats left
(`needHeartbeats`) or when the attempt throws (`tryCold`: no theorem of the attempt stays, the cold claim does). -/
def addInitialClaim (ns : Name) (doc : String) (coldKernel : KernelCost)
    (claim : Option Expr → MetaM (Expr × Expr)) : Elab.Term.TermElabM KernelCost := do
  let outcome ← tryCold (ns ++ `refines_initial) do
    needHeartbeats (1000 * coldKernel.heartbeats)
    let (type, value) ← claim (some (mkConst (ns ++ `refines_cold)))
    return some (← addTheorem (ns ++ `refines_initial) type value doc)
  return match outcome with
    | .proved cost => cost
    | _ => {}

/-- Whether the theorem `cold` of `env` is the cold claim of an object once read, a statement whose
head is `OnceCellsCallRefines` (`refinesObjectColdClaim`). -/
def objectCold (env : Environment) (cold : Name) : Bool :=
  (env.find? cold).any (·.type.getForallBody.getAppFn.isConstOf ``OnceCellsCallRefines)

/-- The reason for no `total` of the once route, for the claim `refinesName` of a body that reads
the closed terms `names`, and the cold claim `refinesCold?` when the route states one, from the
cells of all of `names`, or the error `coldFailure?` of the attempt at the cold claim when it
failed (`ColdOutcome.failed`); at a body that also reads the ground statics `statics?`, the claim
has the premise that the caller world places them too (`StaticValues.Placed`, or
`StaticValues.PlacedAt`, at the signatures of their names, with `scalar`, when one of them has a
scalar IR type); with `counted`, the claim also has the premise that the caller's memory holds
the count of each object of the source heap at its `m_rc` field (`CountsReady 0`); with `object`,
the cold claim is the one of an object once read, under the premise `ObjectInitRefines`. -/
def premise (refinesName : Name) (names : List Name) (refinesCold? : Option Name := none)
    (coldFailure? : Option String := none) (statics? : Option Name := none)
    (scalar : Bool := false) (counted : Bool := false) (object : Bool := false) : String :=
  let cells := if names.length == 1 then s!"the once cell of {names.head!} is filled and its slot \
      holds the value"
    else s!"the once cells of {", ".intercalate (names.map toString)} are filled and their slots \
      hold the values"
  let coldCells := if names.length == 1 then s!"whose once cell of {names.head!} is cold or warm \
      (OnceStatics.ColdOrWarm caller) under the premise that the initializer of {names.head!} \
      refines the value"
    else s!"whose once cells of {", ".intercalate (names.map toString)} are cold or warm \
      (OnceStatics.ColdOrWarm caller) under the premise that their initializers refine the values"
  s!"the once route states no total; {refinesName} has the premise that the once cells read are \
    warm (OnceStatics.Warm caller): {cells}" ++ (match statics? with
    | some statics => s!", and the premise that the caller world places the ground statics \
        {statics} ({if scalar then "StaticValues.PlacedAt" else "StaticValues.Placed"})"
    | none => "") ++ (if counted then ", and the premise that the caller's memory holds the \
      count of each object of the source heap at its m_rc field (CountsReady 0)" else "") ++
    match refinesCold? with
    | some cold => if object then
        s!"; {cold} holds from a caller world whose once cell of {names.head!} is cold or warm \
          (OnceStatics.ColdOrWarm caller) under the premise that the initializer of \
          {names.head!} refines its source run (ObjectInitRefines)"
      else s!"; {cold} holds from a caller world {coldCells} (OnceInitRefines)"
    | none => ""
  ++ match coldFailure? with
    | some error => s!"; the attempt at the cold claim refines_cold failed: {error}"
    | none => ""

end CertiLean.Tactic.Certify.Once
