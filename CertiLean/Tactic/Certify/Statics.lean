/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.Ground.Literal
public meta import CertiLean.EndToEnd.Closing.Ground.String

public import CertiLean.EndToEnd.Closing.Ground.Literal
public import CertiLean.EndToEnd.Closing.Joined.Statics

/-!
# The ground statics of the callee route

What the callee route of `certify` needs to certify a body that reads static constants. The ground
statics of a body (`staticReads`) are the declarations with no parameter at an object type that its
`let`s read, with the C names of their globals, from the function table of its unit: the simple
ground declarations, read through their pointer globals, and the ordinary declarations at an object
type, read from the `lean_object *` globals that a module initializer sets: that of the unit itself,
or, for a declaration of another unit, whose global the unit declares `extern`, that of the unit
which defines the global. The global of a simple ground declaration and of an ordinary declaration
at `object` holds a heap pointer; the global of an ordinary declaration at `tobject`, `tagged` or
`erased` holds a heap pointer or a tagged scalar (`lean_box`). The reads that stay outside, with
their own reason (`outsideReason?`), are those of an ordinary constant at a scalar IR type, whose
global is a C scalar. The table of the statics (`staticsExpr`) pairs each name with the LP64
identifier of its global, as `BodyModule.checkGroundRead` takes it. `closeReads` adds the closed
terms that the fields of the constructor statics of a table name, for the claims from the initial
memory of the program.
`bodyReady` searches the body over the call table with these statics and no call target, or, at a
body that calls functions of `lean.h` with header rows, their header targets at the function map of
their links (`HeaderCalls`, `callTable`), and certifies it over the generated callee
(`CalleeBodyReadyAt` at the statics) with one kernel evaluation of `BodyModule.validate`.
`refinesClaim` states and proves the claim of such a body: when every static holds a heap pointer
(`heapValued`), `GroundCallRefines` at every source address of the statics, by
`Closing.Input.CalleeEntryReady.groundCallRefines`, or by
`Closing.Input.CalleeEntryReady.groundLinkedCallRefines` at the header links; otherwise
`StaticCallRefines` at every source value of the statics, a tagged scalar or a heap address, by
`Closing.Input.CalleeEntryReady.staticCallRefines` or `staticLinkedCallRefines`. The claims below
are stated at a body without header calls and heap-valued statics only. `initialClaim` states and proves the claim at
the initial memory of the program, `GroundInitialRefines`, by
`Closing.Input.CalleeEntryReady.groundInitialRefines`, when the kernel checks the pointer
globals of the statics (`Closing.Input.groundReadCheck`). When the recorded declaration of every
static denotes a string (`strings?`), `stringClaim` states and proves the claim with the values of
the statics, `GroundStringInitialRefines`, by
`Closing.Input.CalleeEntryReady.groundStringInitialRefines`, when the kernel also checks their
strings (`Closing.Input.groundStringCheck`); for a body that reads one of them and returns it
(`readReturn?`), `runClaim` states and proves that claim with the run of the body proved,
`GroundStringInitialRuns`, by `Closing.Input.CalleeEntryReady.groundStringInitialRuns`. When the
pointer global of every static points to a flat constructor static
(`ToClight.flatConstructorStatics`), `constructorClaim` states and proves the claim with the
constructor objects of the statics, `GroundConstructorInitialRefines`, by
`Closing.Input.CalleeEntryReady.groundConstructorInitialRefines`, when the kernel also checks those
constructor statics; when the recorded declaration of every static returns a constructor of
literals (`constructorLiterals`, `EndToEnd.constructorLiteral?`), `constructorRunsClaim` states and
proves that claim with the object of each static identified with its constructor literal and the
run of a body that selects an arm by the tag of a parameter and returns a static,
`GroundConstructorInitialRuns`, by `Closing.Input.CalleeEntryReady.groundConstructorInitialRuns`,
when the kernel also checks the literals (`Closing.Input.constructorLiteralCheck`).
`Tactic.Certify.Verdict` takes the ground route when
the validator route leaves holes, and passes the names of the statics and `outsideReason?` to the
G check of `uncheckedHoleRejection?`.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Statics

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether the impure type `type` is `object`, the type whose values are heap pointers: `tobject`,
`tagged` and `erased` values may be tagged scalars (`lean_box`), odd words that point to no object. -/
def isHeapType (type : Expr) : Bool :=
  match Correspondence.SupportedType.ofExpr? type with
  | some .object => true
  | _ => false

/-- Whether every static of `statics` holds a heap pointer by the function table `functions`: a
simple ground declaration, whose global points to its static object, or an ordinary declaration at
the IR type `object` (`isHeapType`). The claims of the ground route at heap values
(`GroundCallRefines` and the claims at the initial memory) are stated for such tables; a table
with an ordinary declaration at `tobject`, `tagged` or `erased` has the claim at source values
(`StaticCallRefines`). -/
def heapValued (functions : Resolve.FunctionTable) (statics : Array (Name × String)) : Bool :=
  statics.all fun (name, _) => match functions.lookup name with
    | some info => info.referenceMode == .simpleGround || isHeapType info.signature.type
    | none => false

/-- Whether some static of `statics` is an ordinary declaration whose IR type by the function table
`functions` is a scalar type, not an object type: its global is a C scalar, and the claim of the
ground route places the statics at the signatures of the context of the declaration
(`StaticCallRefinesAt`, `StaticValues.PlacedAt`) rather than as `lean_object *` words. -/
def scalarValued (functions : Resolve.FunctionTable) (statics : Array (Name × String)) : Bool :=
  statics.any fun (name, _) => match functions.lookup name with
    | some info => !Direct.isObjectType info.signature.type
    | none => false

/-- Why the ground route leaves out the read of `name` with no argument by the function table
`functions`, for an ordinary declaration with no parameter that is not a static (`static?`): an
ordinary constant at a scalar IR type, of the unit or of another unit, whose global is a C scalar
rather than a `lean_object *`, read at a call mode other than `ordinary` or at an IR type other
than its signature's, which the scalar read of the route (`BodyModule.checkScalarGroundRead`) does
not take. `none` for every other name. -/
def outsideReason? (functions : Resolve.FunctionTable) (name : Name) : Option String := do
  let info ← functions.lookup name
  guard (info.signature.params.isEmpty && info.referenceMode == .ordinary)
  if !Direct.isObjectType info.signature.type then
    some "a hole reads an ordinary constant at a scalar IR type, whose global is a C scalar, \
      at a read that the scalar read of the ground route does not take"
  else none

/-- The ground static that a `let` of `name` applied to `arguments` at the IR type `type` reads, by
the function table `functions`: `name` with the C name of its global, when the read has no
argument and `functions` has `name` as an ordinary declaration with no parameter and either `type`
is an object type and the reference mode is `simpleGround` or `ordinary`, as
`BodyModule.checkGroundRead` asks, or the reference mode is `ordinary` and the IR type of its
signature is `type`, a scalar type, as `BodyModule.checkScalarGroundRead` asks. The global of a
simple ground declaration points to its static object, and the global of an ordinary declaration
holds the value that a module initializer stores, a heap pointer or, at `tobject`, `tagged` or
`erased`, a tagged scalar: the word that `StaticValues.Placed` relates to the source value of the
name. An ordinary declaration of another unit (`declarationIsExternal`) is a
static too: its global is an `extern` declaration, which the lowering gives no initializer data
(`ToClight` at `external` linkage). For a hand-built unit of this shape, `extern_initial`
(`tests/CertiLeanTest/Certify/ConstantRead.lean`) proves that no 64-bit word loads from offset 0
of its block in the initial memory of that unit alone. `StaticValues.Placed` holds only in a memory
in which the unit that defines the global has stored its value there, as in the in-place link of the
two programs (`Clight.ProgramInput.linkInPlace?`, which keeps the symbols of the unit). The global
of an ordinary declaration at a scalar type is a C scalar, which `StaticValues.PlacedAt` relates to
the source value at the chunk of the type. The route leaves out the other reads at a scalar type
(`outsideReason?`). -/
def static? (functions : Resolve.FunctionTable) (name : Name) (arguments : Array (Arg .impure))
    (type : Expr) : Option (Name × String) := do
  let info ← functions.lookup name
  guard (arguments.isEmpty && info.signature.params.isEmpty &&
    (Direct.isObjectType type &&
        (info.referenceMode == .simpleGround || info.referenceMode == .ordinary) ||
      !Direct.isObjectType info.signature.type && info.referenceMode == .ordinary &&
        info.signature.type == type))
  match info.callMode with
  | .ordinary => some (name, info.cName)
  | _ => none

/-- The ground statics that the body `code` reads after those of `found`, in the order of their
first read and without repeats: the `static?` of every `let` of an application (`fap`) in the
`let`s, stores, reference-count nodes, join points and `cases` arms of `code`. -/
partial def staticReads (functions : Resolve.FunctionTable) (code : Code .impure)
    (found : Array (Name × String) := #[]) : Array (Name × String) :=
  match code with
  | .let declaration next =>
      let found := match declaration.value with
        | .fap name arguments => match static? functions name arguments declaration.type with
          | some entry => if found.any (·.1 == entry.1) then found else found.push entry
          | none => found
        | _ => found
      staticReads functions next found
  | .jp declaration next =>
      staticReads functions next (staticReads functions declaration.value found)
  | .cases cases =>
      cases.alts.foldl (fun found alternative => staticReads functions alternative.getCode found)
        found
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ => staticReads functions next found
  | _ => found

/-- The ground statics `statics` closed under the fields of their constructor statics: after the
statics from the index `next` on, every closed term that a field of the constructor static
(`constructorStatic?`) of the first declaration of `declarations` with the name of a static names,
when the IR type of its signature by the function table `functions` is an object type and
`static?` takes a read of it with no argument at that type, appended in the order of first
discovery and without repeats, and the statics that it names in turn. The statics of `statics` keep
their order and indices, so a table without a constructor static whose field is a closed term is
its own closure. The claims from the initial
memory of the program take the closure, as their world gives every static of the table an address
and the object of each constructor static is the object with the addresses of the statics its
fields name. -/
partial def closeReads (functions : Resolve.FunctionTable) (declarations : Array (Decl .impure))
    (statics : Array (Name × String)) (next : Nat := 0) : Array (Name × String) :=
  if h : next < statics.size then
    let fields : List StaticField := match declarations.find? (·.name == statics[next].1) with
      | some declaration => match constructorStatic? declaration with
        | some (_, fields) => fields
        | none => []
      | none => []
    let statics := fields.foldl (fun found field => match field with
      | StaticField.static name =>
          if found.any (·.1 == name) then found else
            match (functions.lookup name).bind fun info =>
                if Direct.isObjectType info.signature.type then
                  static? functions name #[] info.signature.type
                else none with
            | some entry => found.push entry
            | none => found
      | StaticField.scalar _ => found) statics
    closeReads functions declarations statics (next + 1)
  else
    statics

/-- The table of the ground statics `statics`: each name with the LP64 identifier of the C name of
its global (`LP64ClightContext.sourceIdentifier`, the identifier that `LP64ClightContext.context`
gives and `BodyModule.checkGroundRead` looks up). -/
def staticsExpr (statics : Array (Name × String)) : MetaM Expr := do
  let identifierType := mkConst ``Clight.Ident
  let entryType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) identifierType
  mkListLit entryType <| statics.toList.map fun (name, cName) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) identifierType (toExpr name)
      (mkApp (mkConst ``LP64ClightContext.sourceIdentifier) (toExpr cName))

/-- The function table of the ground and once routes at a body without header calls: no function,
as the claims `Closing.Input.CalleeEntryReady.groundCallRefines` and `onceCellsCallRefines` close
no call. -/
def functionsExpr : MetaM Expr :=
  withLocalDeclD `name (mkConst ``Name) fun name =>
    mkLambdaFVars #[name] (mkApp (mkConst ``Option.none [.zero]) (mkConst ``Clight.Function))

/-- The function table of the ground and once routes at a body with header calls: the lookup
`fun name => List.lookup name linksE` of the header links `linksE`, the function map of
`Closing.Input.CalleeEntryReady.groundLinkedCallRefines` and `onceCellsLinkedCallRefines`. -/
def linkedFunctionsExpr (linksE : Expr) : MetaM Expr :=
  withLocalDeclD `name (mkConst ``Name) fun name => do
    mkLambdaFVars #[name] (← mkAppM ``List.lookup #[name, linksE])

/-- The header calls of a body of the ground or once route: the header links `links` of the
functions of `lean.h` with header rows that it calls (the constant `f.certified.links`), the proof
`linked` that each is the function of the row of its name or of its narrow conversion
(`Header.ExternLink`), the function map `functions` of their lookup (`linkedFunctionsExpr`), the
call targets `targets` of the header functions over that map (`Calls.HeaderNode.target`) and the
Lean functions `names` of their rows,
the call target names of `Body.search`. -/
structure HeaderCalls where
  links : Expr
  linked : Expr
  functions : Expr
  targets : List Expr
  names : Array (Option Name)

/-- The function table, the call targets and their names of the ground and once routes: those of
the header calls `headers?` (`HeaderCalls`), and no function and no target without them. -/
def callTable (programE : Expr) (headers? : Option HeaderCalls) :
    MetaM (Expr × Expr × Array (Option Name)) := do
  let functionsE ← match headers? with
    | some headers => pure headers.functions
    | none => functionsExpr
  let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
  let targetsE ← mkListLit targetType ((headers?.map (·.targets)).getD [])
  return (functionsE, targetsE, (headers?.map (·.names)).getD #[])

/-- Whether a witness reads a ground static. -/
partial def BodyWitness.reads : BodyWitness → Bool
  | .read _ => true
  | .value next | .setters next | .call _ next | .rc next | .pap next | .once _ next
    | .arrayCall next | .rowCall _ next | .isShared next | .objectSet next
    | .setTag next | .apply next =>
      BodyWitness.reads next
  | .cases arms => arms.any BodyWitness.reads
  | .hole | .leaf => false

/--
The body `codeE` of the declarations `declarations` certified over the generated callee `calleeE`
at the ground statics `staticsE` (`CalleeBodyReadyAt`, not counted), for the certificate
`certificateE`, the program `programE`, the runtime `runtimeE`, the primitives `primitivesE` and
the profile `profileE` of the callee route: the witness of `Body.search` over the call table of
`callTable` (the header targets of `headers?` at the function map of their links, and otherwise no
call target and no function), the statics `staticsE` and no once target
(`BodyModule.mk targets staticsE []`), which must have no hole and read a static, and one kernel
evaluation of `BodyModule.validate` on it (`BodyModule.validate_sound`). It returns the type, the
proof and the short form of the witness, and throws when the witness has a hole or reads no
static.
-/
def bodyReady (certificateE programE runtimeE declarations primitivesE calleeE profileE staticsE
    codeE : Expr) (headers? : Option HeaderCalls := none) : MetaM (Expr × Expr × String) := do
  let (functionsE, targetsE, targetNames) ← callTable programE headers?
  let moduleE := mkApp5 (mkConst ``BodyModule.mk) programE functionsE targetsE staticsE
    (mkApp (mkConst ``List.nil [.zero]) (mkApp (mkConst ``OnceTarget) programE))
  let context : Body.SearchContext :=
    { profile := profileE, module := moduleE, P := declarations, callee := calleeE,
      targetNames, checkNodes := false }
  let (witness, holes) ← (Body.search context codeE).run #[]
  unless holes.isEmpty do
    throwError "the witness {Body.witnessFormat witness} has holes at the ground statics"
  unless BodyWitness.reads witness do
    throwError "the witness {Body.witnessFormat witness} reads no ground static"
  let witnessE ← Body.witnessExpr witness
  let valid ← mkAppM ``BodyModule.validate
    #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
  let validEq ← mkEq valid (mkConst ``Bool.true)
  let type ← mkAppM ``CalleeBodyReadyAt
    #[certificateE, programE, runtimeE, mkConst ``EndToEnd.dispatcherIds, declarations,
      primitivesE, functionsE, calleeE, mkConst ``Bool.false, staticsE, codeE]
  let goal ← mkFreshExprMVar type
  Body.applyWith goal.mvarId! ``BodyModule.validate_sound
    #[← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) validEq]
  return (type, ← instantiateMVars goal, toString (Body.witnessFormat witness))

/--
The claim of the ground route and its proof. When the statics are heap-valued (`heap`, by
`heapValued`): `GroundCallRefines programE ⟨staticsE, address⟩ functionE declarationE codeE` at
every source address `address` of the statics, from the entry facts `entryReadyE` and body facts
`bodyE` of the input `inputE`, the kernel's check `Closing.Input.groundTableCheck` of the statics
(by `Eq.refl true`), and the body's `CalleeBodyReadyAt` theorem `bodyReadyE` at the statics
(`Closing.Input.CalleeEntryReady.groundCallRefines`); at a body with the header calls `headers?`,
from the theorem at the function map of their links, with the links, their proof and the check
that no static is linked (by `Eq.refl true`;
`Closing.Input.CalleeEntryReady.groundLinkedCallRefines`). Otherwise
`StaticCallRefines programE ⟨staticsE, value⟩ functionE declarationE codeE` at every source value
`value` of the statics, from the same arguments
(`Closing.Input.CalleeEntryReady.staticCallRefines`, `staticLinkedCallRefines`). When a static is
at a scalar type (`scalar`, by `scalarValued`):
`StaticCallRefinesAt programE (Closing.Input.directContext inputE) ⟨staticsE, value⟩ functionE
declarationE codeE`, with the kernel's check `Closing.Input.staticTableCheck` of the statics
(`Closing.Input.CalleeEntryReady.staticCallRefinesAt`, `staticLinkedCallRefinesAt`).
-/
def refinesClaim (inputE entryReadyE bodyE staticsE bodyReadyE programE functionE declarationE
    codeE : Expr) (heap : Bool) (headers? : Option HeaderCalls := none) (scalar : Bool := false) :
    MetaM (Expr × Expr) := do
  let (valueType, table, claim, plain, linked) := if heap then
      (mkConst ``SourceAddress, ``GroundStatics.mk, ``GroundCallRefines,
        ``Closing.Input.CalleeEntryReady.groundCallRefines,
        ``Closing.Input.CalleeEntryReady.groundLinkedCallRefines)
    else if scalar then
      (mkConst ``SourceValue, ``StaticValues.mk, ``StaticCallRefinesAt,
        ``Closing.Input.CalleeEntryReady.staticCallRefinesAt,
        ``Closing.Input.CalleeEntryReady.staticLinkedCallRefinesAt)
    else
      (mkConst ``SourceValue, ``StaticValues.mk, ``StaticCallRefines,
        ``Closing.Input.CalleeEntryReady.staticCallRefines,
        ``Closing.Input.CalleeEntryReady.staticLinkedCallRefines)
  withLocalDeclD `value (← mkArrow (mkConst ``Name) valueType) fun value => do
    let statics := mkApp2 (mkConst table) staticsE value
    let type := if !heap && scalar then
        mkAppN (mkConst claim) #[programE, mkApp (mkConst ``Closing.Input.directContext) inputE,
          statics, functionE, declarationE, codeE]
      else mkAppN (mkConst claim) #[programE, statics, functionE, declarationE, codeE]
    let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let proof := match headers? with
      | none => mkAppN (mkConst plain)
          #[inputE, entryReadyE, bodyE, staticsE, checked, bodyReadyE, value]
      | some headers => mkAppN (mkConst linked)
          #[inputE, entryReadyE, bodyE, headers.links, headers.linked, staticsE, checked, checked,
            bodyReadyE, value]
    return (← mkForallFVars #[value] type, ← mkLambdaFVars #[value] proof)

/--
The claim of the ground route at the initial memory of the program and its proof:
`GroundInitialRefines programE staticsE functionE declarationE codeE`, from the entry facts
`entryReadyE` and body facts `bodyE` of the input `inputE`, the kernel's check
`Closing.Input.groundTableCheck` of the statics, the body's `CalleeBodyReadyAt` theorem
`bodyReadyE` at the statics, the equation of the statics with the table of the names and C names
`statics` (by `Eq.refl`), and the kernel's check `Closing.Input.groundReadCheck` of their pointer
globals (`Closing.Input.CalleeEntryReady.groundInitialRefines`). The two checks are by
`Eq.refl true`.
-/
def initialClaim (inputE entryReadyE bodyE staticsE bodyReadyE programE functionE declarationE
    codeE : Expr) (statics : Array (Name × String)) : MetaM (Expr × Expr) := do
  let identifierType := mkConst ``Clight.Ident
  let tableType := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) identifierType)
  let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let type := mkAppN (mkConst ``GroundInitialRefines) #[programE, staticsE, functionE,
    declarationE, codeE]
  let value := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.groundInitialRefines)
    #[inputE, entryReadyE, bodyE, staticsE, checked, bodyReadyE, toExpr statics.toList,
      mkApp2 (mkConst ``Eq.refl [Level.one]) tableType staticsE, checked]
  return (type, value)

/-- The strings of the ground statics `statics` by the recorded declarations `declarations`: each
name with the string that the first declaration of that name denotes (`EndToEnd.stringLiteral?`),
or `none` when a static has no declaration or its declaration denotes no string. -/
def strings? (declarations : Array (Decl .impure)) (statics : Array (Name × String)) :
    Option (List (Name × String)) :=
  statics.toList.mapM fun (name, _) => do
    let declaration ← declarations.find? (·.name == name)
    return (name, ← stringLiteral? declaration)

/--
The claim of the ground route at the initial memory of the program with the values of the
statics, and its proof: `GroundStringInitialRefines programE declarationsE staticsE strings
functionE declarationE codeE`, at the recorded declarations `declarationsE` and the strings
`strings` of the statics, from the arguments of `initialClaim` and the kernel's check
`Closing.Input.groundStringCheck` of the strings, by `Eq.refl true`
(`Closing.Input.CalleeEntryReady.groundStringInitialRefines`).
-/
def stringClaim (inputE entryReadyE bodyE staticsE bodyReadyE programE declarationsE functionE
    declarationE codeE : Expr) (statics : Array (Name × String)) (strings : List (Name × String)) :
    MetaM (Expr × Expr) := do
  let identifierType := mkConst ``Clight.Ident
  let tableType := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) identifierType)
  let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let stringsE := toExpr strings
  let type := mkAppN (mkConst ``GroundStringInitialRefines) #[programE, declarationsE, staticsE,
    stringsE, functionE, declarationE, codeE]
  let value := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.groundStringInitialRefines)
    #[inputE, entryReadyE, bodyE, staticsE, checked, bodyReadyE, toExpr statics.toList,
      mkApp2 (mkConst ``Eq.refl [Level.one]) tableType staticsE, checked, stringsE, checked]
  return (type, value)

/--
The claim of the ground route at the initial memory of the program with the values of the
statics and the run of a read-and-return body of the static `name` (`readReturn?`), and its proof:
`GroundStringInitialRuns programE declarationsE staticsE strings functionE declarationE codeE`,
from the arguments of `stringClaim`, with `readReturn?` of the body and the listing of `name` in
the table by `Eq.refl` (`Closing.Input.CalleeEntryReady.groundStringInitialRuns`).
-/
def runClaim (inputE entryReadyE bodyE staticsE bodyReadyE programE declarationsE functionE
    declarationE codeE : Expr) (statics : Array (Name × String)) (strings : List (Name × String))
    (name : Name) : MetaM (Expr × Expr) := do
  let identifierType := mkConst ``Clight.Ident
  let tableType := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) identifierType)
  let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let stringsE := toExpr strings
  let type := mkAppN (mkConst ``GroundStringInitialRuns) #[programE, declarationsE, staticsE,
    stringsE, functionE, declarationE, codeE]
  let returned := mkApp2 (mkConst ``Eq.refl [Level.one])
    (mkApp (mkConst ``Option [.zero]) (mkConst ``Name)) (← mkAppM ``Option.some #[toExpr name])
  let value := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.groundStringInitialRuns)
    #[inputE, entryReadyE, bodyE, staticsE, checked, bodyReadyE, toExpr statics.toList,
      mkApp2 (mkConst ``Eq.refl [Level.one]) tableType staticsE, checked, stringsE, checked,
      toExpr name, returned, checked]
  return (type, value)

/--
The claim of the ground route at the initial memory of the program with the constructor objects of
the statics, and its proof: `GroundConstructorInitialRefines programE staticsE functionE
declarationE codeE`, from the arguments of `initialClaim` and the kernel's check
`ToClight.flatConstructorStatics` of the constructor statics that the pointer globals of the
statics point to, by `Eq.refl true`
(`Closing.Input.CalleeEntryReady.groundConstructorInitialRefines`).
-/
def constructorClaim (inputE entryReadyE bodyE staticsE bodyReadyE programE functionE declarationE
    codeE : Expr) (statics : Array (Name × String)) : MetaM (Expr × Expr) := do
  let (_, initialValue) ← initialClaim inputE entryReadyE bodyE staticsE bodyReadyE programE
    functionE declarationE codeE statics
  let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let type := mkAppN (mkConst ``GroundConstructorInitialRefines) #[programE, staticsE, functionE,
    declarationE, codeE]
  let value := mkApp (mkAppN
    (mkConst ``Closing.Input.CalleeEntryReady.groundConstructorInitialRefines)
    initialValue.getAppArgs) checked
  return (type, value)

/-- Whether the first recorded declaration among `declarations` of each of the ground statics
`statics` returns a constructor of literals (`EndToEnd.constructorLiteral?`). -/
def constructorLiterals (declarations : Array (Decl .impure)) (statics : Array (Name × String)) :
    Bool :=
  statics.all fun (name, _) =>
    match declarations.find? (·.name == name) with
    | some declaration => (constructorLiteral? declaration).isSome
    | none => false

/--
The claim of the ground route at the initial memory of the program with the constructor literals
of the statics and the run of a body that selects an arm by the tag of a parameter, and its proof:
`GroundConstructorInitialRuns programE declarationsE staticsE functionE declarationE codeE`, at
the recorded declarations `declarationsE`, from the arguments of `constructorClaim` and the
kernel's check `Closing.Input.constructorLiteralCheck` of the constructor literals of the statics,
by `Eq.refl true` (`Closing.Input.CalleeEntryReady.groundConstructorInitialRuns`).
-/
def constructorRunsClaim (inputE entryReadyE bodyE staticsE bodyReadyE programE declarationsE
    functionE declarationE codeE : Expr) (statics : Array (Name × String)) :
    MetaM (Expr × Expr) := do
  let (_, initialValue) ← initialClaim inputE entryReadyE bodyE staticsE bodyReadyE programE
    functionE declarationE codeE statics
  let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let type := mkAppN (mkConst ``GroundConstructorInitialRuns) #[programE, declarationsE, staticsE,
    functionE, declarationE, codeE]
  let value := mkApp2 (mkAppN
    (mkConst ``Closing.Input.CalleeEntryReady.groundConstructorInitialRuns)
    initialValue.getAppArgs) checked checked
  return (type, value)

/-- The same constructor-literal initial-run claim for a joined body. The kernel checks the
linked-call, object-table, static-read, constructor and literal premises of the existing bridges. -/
def joinedConstructorRunsClaim (inputE entryReadyE linksE linkedE profileE moduleE bodyE
    boxesE setterE staticsE programE declarationsE functionE declarationE codeE : Expr)
    (statics : Array (Name × String)) : MetaM (Expr × Expr) := do
  let tableType := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) (mkConst ``Clight.Ident))
  let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let refines := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinGroundRefines_profile)
    #[inputE, entryReadyE, linksE, linkedE, profileE, moduleE, checked, checked,
      bodyE, boxesE, setterE]
  let type := mkAppN (mkConst ``GroundConstructorInitialRuns) #[programE, declarationsE,
    staticsE, functionE, declarationE, codeE]
  let value := mkAppN
    (mkConst ``Closing.Input.CalleeEntryReady.groundConstructorInitialRunsOfRefines)
    #[inputE, entryReadyE, staticsE, checked, refines, toExpr statics.toList,
      mkApp2 (mkConst ``Eq.refl [Level.one]) tableType staticsE, checked, checked, checked]
  return (type, value)

/-- The docstring of the ground statics `f.certified.statics` of `f`. -/
def staticsDoc (f : Name) : String :=
  s!"The ground statics of the unit of `{f}` that its body reads (`Statics.staticReads`): each \
    simple ground declaration or ordinary constant of the unit with the LP64 identifier of the C \
    name of its global."

/-- The docstring of the theorem `f.certified.body_ready` of the ground route, on the witness with the
short form `witnessText`, at the function map of the header links `f.certified.links` when `linked`
and with no function otherwise. -/
def bodyReadyDoc (ns f : Name) (witnessText : String) (linked : Bool := false) : String :=
  let (functions, targets) := if linked then
      (s!"at the function map of the header links `{ns ++ `links}`",
        s!"the call table with the header targets of `{ns ++ `links}`")
    else ("with no function", "the call table with no call target")
  s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of its declaration \
    at the ground statics `{ns ++ `statics}` (`CalleeBodyReadyAt`, not counted, {functions}), \
    for the runtime of the closed theorems `EndToEnd.dispatcher {ns ++ `program}` and the \
    top-half primitives with the partial applications at the arities of the declaration: one \
    kernel evaluation of `BodyModule.validate` under the profile `BodyProfile.dispatcher` and \
    {targets} and these statics on the witness `{witnessText}` (`BodyModule.validate_sound`)."

/-- The docstring of the claim `f.certified.refines` of the ground route, of the declaration
`declaration`: `GroundCallRefines` when the statics are heap-valued (`heap`), and otherwise
`StaticCallRefines`, whose calls of the functions of the header links `f.certified.links` are
header-row steps when `linked`. -/
def refinesDoc (ns f declaration : Name) (heap : Bool) (linked : Bool := false)
    (scalar : Bool := false) : String :=
  let model := if heap then
      s!"(`EndToEnd.GroundCallRefines`, compiler IR → C refinement under the premise `GroundStatics.Placed` of the \
        caller world): at every source address of the statics, in the model of the top-half \
        primitives whose calls of the statics read their static objects \
        (`Primitives.withGroundStatics`)"
    else if scalar then
      s!"(`EndToEnd.StaticCallRefinesAt`, compiler IR → C refinement under the premise `StaticValues.PlacedAt` of \
        the caller world): at every source value of the statics, in the model of the top-half \
        primitives whose calls of the statics return their values (`Primitives.withWarmCells`)"
    else
      s!"(`EndToEnd.StaticCallRefines`, compiler IR → C refinement under the premise `StaticValues.Placed` of the \
        caller world): at every source value of the statics, a tagged scalar or a heap address, \
        in the model of the top-half primitives whose calls of the statics return their values \
        (`Primitives.withWarmCells`)"
  let placed := if heap then "GroundStatics.Placed"
    else if scalar then "StaticValues.PlacedAt: the global of each static holds, at the chunk \
      of its value, the value related to it, of the IR type of its signature"
    else "StaticValues.Placed: the global of each static holds the word related to its value"
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed, \
    over the ground statics `{ns ++ `statics}` {model} and whose calls of the declaration run its \
    body, every terminating run of the body entered with arguments of the parameter types gives a \
    run of the function in `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})`, \
    from every caller world that places the statics at its reserved blocks ({placed}), to the \
    related final state and a result of the generated type of the declaration's result type" ++
    (if linked then s!"; the calls of the functions of `lean.h` of the header links \
      `{ns ++ `links}` are header-row steps \
      (`Closing.Input.CalleeEntryReady.{if heap then "ground" else "static"}LinkedCallRefines\
      {if !heap && scalar then "At" else ""}`)."
      else ".")

/-- The docstring of the claim `f.certified.refines` of the ground route at the initial memory of
the program, of the declaration `declaration`. -/
def initialRefinesDoc (ns f declaration : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed, \
    over the ground statics `{ns ++ `statics}`, at the initial memory of the program \
    (`EndToEnd.GroundInitialRefines`, compiler IR → C refinement): the program has an initial memory in which, for \
    some source address of each static and some world at the frontier of that memory that avoids \
    the pointer globals of the statics, the statics are placed (`GroundStatics.Placed`), their \
    pointer globals are valid blocks, and some source state in `AllocationStateRelation` with that \
    world holds an uncounted object at the address of each static; in the model of the top-half primitives whose calls of the \
    statics read their static objects (`Primitives.withGroundStatics`) and whose calls of the \
    declaration run its body, every terminating run of the body entered with arguments of the \
    parameter types, from every source state in `AllocationStateRelation` with that world, gives \
    a run of the function in `clightModel {ns ++ `program} (EndToEnd.dispatcher \
    {ns ++ `program})` from that memory, to the related final state and a result of the \
    generated type of the declaration's result type."

/-- The docstring of the claim `f.certified.refines` of the ground route at the initial memory of
the program with the values of the statics, of the declaration `declaration`. -/
def stringRefinesDoc (ns f declaration : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed, \
    over the ground statics `{ns ++ `statics}`, at the initial memory of the program, with the \
    value of every static (`EndToEnd.GroundStringInitialRefines`, compiler IR → C refinement): the program has an \
    initial memory in which, for some source address of each static and some world at the \
    frontier of that memory that avoids the pointer globals of the statics, the statics are placed \
    (`GroundStatics.Placed`), their pointer globals are valid blocks, and the source state \
    `GroundStatics.initialSource` of the world is in `AllocationStateRelation` with it; at the \
    address of each static that state holds the ground string object of the string that the \
    declaration of the static in `{ns ++ `record}` denotes (`EndToEnd.stringLiteral?`), and the \
    block of that address holds the bytes `StringObject.bytes` of a ground string object with that \
    string, in that memory and at the end of every Clight run from it over a runtime whose \
    external calls preserve the read-only blocks (`EndToEnd.RunsKeepBytes`); in the model of the top-half primitives whose calls of the statics read their static \
    objects (`Primitives.withGroundStatics`) and whose calls of the declaration run its body, \
    every terminating run of the body entered with arguments of the parameter types, from every \
    source state in `AllocationStateRelation` with that world, gives a run of the function in \
    `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` from that memory, to \
    the related final state and a result of the generated type of the declaration's result type."

/-- The docstring of the claim `f.certified.refines` of the ground route at the initial memory of
the program with the values of the statics and the run of the body proved, of the declaration
`declaration` whose body reads and returns the static `name`. -/
def runRefinesDoc (ns f declaration name : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` returns the value \
    of the static `{name}` that the body `{ns ++ `code}` of the declaration `{declaration}` of \
    `{f}` reads and returns (`EndToEnd.readReturn?`), at the initial memory of the program, with \
    the value of every static and with the run of the body proved \
    (`EndToEnd.GroundStringInitialRuns`, compiler IR → C refinement): the program has an initial memory in which, for \
    some source address of each static and some world at the frontier of that memory that avoids \
    the pointer globals of the statics, the statics are placed (`GroundStatics.Placed`), their \
    pointer globals are valid blocks, and the source state `GroundStatics.initialSource` of the \
    world is in `AllocationStateRelation` with it; at the address of each static that state holds \
    the ground string object of the string that the declaration of the static in \
    `{ns ++ `record}` denotes (`EndToEnd.stringLiteral?`), and the block of that address holds the \
    bytes `StringObject.bytes` of a ground string object with that string, in that memory and at \
    the end of every Clight run from it over a runtime whose external calls preserve the \
    read-only blocks (`EndToEnd.RunsKeepBytes`); for every argument \
    values of the parameter types and every Clight argument values related to them and cast to \
    the parameter types of the function, the function runs in `clightModel {ns ++ `program} \
    (EndToEnd.dispatcher {ns ++ `program})` from that memory and returns a value related to the \
    address of `{name}`, with a final memory related to that source state \
    (`EndToEnd.GroundReadReturnFrom`)."

/-- The docstring of the claim `f.certified.refines` of the ground route at the initial memory of
the program with the constructor objects of the statics, of the declaration `declaration`. -/
def constructorRefinesDoc (ns f declaration : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed, \
    over the ground statics `{ns ++ `statics}`, at the initial memory of the program, with the \
    constructor object of every static (`EndToEnd.GroundConstructorInitialRefines`, compiler IR → C refinement): the \
    program has an initial memory in which, for some source address of each static, some world \
    at the frontier of that memory that avoids the pointer globals of the statics and some object \
    at each source address, the statics are placed (`GroundStatics.Placed`), their pointer \
    globals are valid blocks, and the source state `GroundStatics.initialSourceOf` of these \
    objects is in `AllocationStateRelation` with the world, so the block of the address of each \
    constructor object represents it (`EmbeddedConstructorBlockRelation`); the object at the \
    address of each static is an uncounted constructor object whose object fields are boxed \
    scalars and that has no `size_t` field and no scalar byte; in the model of the top-half \
    primitives whose calls of the statics read their static objects \
    (`Primitives.withGroundStatics`) and whose calls of the declaration run its body, every \
    terminating run of the body entered with arguments of the parameter types, from every source \
    state in `AllocationStateRelation` with that world, gives a run of the function in \
    `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` from that memory, to \
    the related final state and a result of the generated type of the declaration's result type."

/-- The docstring of the claim `f.certified.refines` of the ground route at the initial memory of
the program with the constructor literals of the statics and the run of a body that selects an arm
by the tag of a parameter, of the declaration `declaration`. -/
def constructorRunsDoc (ns f declaration : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed, \
    over the ground statics `{ns ++ `statics}`, at the initial memory of the program, with the \
    constructor literal of every static and the run of a body that selects an arm by the tag of a \
    parameter (`EndToEnd.GroundConstructorInitialRuns`, compiler IR → C refinement): the program has an initial \
    memory in which, for some source address of each static, some world at the frontier of that \
    memory that avoids the pointer globals of the statics and some object at each source address, \
    the statics are placed (`GroundStatics.Placed`), their pointer globals are valid blocks, and \
    the source state `GroundStatics.initialSourceOf` of these objects is in \
    `AllocationStateRelation` with the world, so the block of the address of each constructor \
    object represents it (`EmbeddedConstructorBlockRelation`); the object at the address of each \
    static is the uncounted constructor object (`EndToEnd.constructorLiteralObject`) of the tag \
    and the boxed payloads of the constructor that the declaration of the static in \
    `{ns ++ `record}` returns (`EndToEnd.constructorLiteral?`), and the final memory of every \
    Clight run from that memory over a runtime whose external calls preserve the read-only blocks \
    represents that object at the block of that address (`EndToEnd.RunsKeepConstructor`); in the \
    model of the top-half \
    primitives whose calls of the statics read their static objects \
    (`Primitives.withGroundStatics`) and whose calls of the declaration run its body, every \
    terminating run of the body entered with arguments of the parameter types, from every source \
    state in `AllocationStateRelation` with that world, gives a run of the function in \
    `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` from that memory, to \
    the related final state and a result of the generated type of the declaration's result type; \
    and when the body selects by the tag of a parameter the arm that reads a static and returns \
    it (`EndToEnd.casesReturn?`), the call of the function from that memory on immediate \
    arguments of the parameter types that fit, whose selecting argument has that tag, returns to \
    the caller the pointer to the block of the address of that static, in a final memory that \
    represents the object of that static there (`EndToEnd.RepresentsConstructor`)."

end CertiLean.Tactic.Certify.Statics
