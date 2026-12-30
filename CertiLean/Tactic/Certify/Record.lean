/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Certify.CodeName
public meta import CertiLean.Quote.LCNF
public meta import CertiLean.Quote.Segments

public import CertiLean.Base.Kernel
public import CertiLean.EndToEnd.Certify.CodeName
public import CertiLean.Quote.Segments
public import CertiLean.Tactic.Certify.Bridge

/-!
# `certilean_record`

`certilean_record f g ...` runs Lean's compiler output and the emitter's
preparation for the declarations `f g ...` (closed under the local declarations
they use, as `emitCForDecls` requires) and adds the definition
`f.certified.record : Recording` holding what they computed. The definition is
quoted data the kernel reduces, so statements about the recording are proved by
`kernel_rfl`; `check_bridge f.certified.record` checks it against the real
compiler and emitter.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Command
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Quote

/-- Quote a module import. -/
def quoteImport (i : Import) : Expr :=
  mkApp4 (mkConst ``Import.mk) (toExpr i.module) (toExpr i.importAll) (toExpr i.isExported)
    (toExpr i.isMeta)

/-- A large environment contains a row for each name, in several tables.
Build long lists in segments just as for locals. Short lists keep the
literal constructor form used by the small recording checks. -/
private def entriesOf (type : Expr) (values : Array Expr) : Expr :=
  if values.size > 256 then mkSegmentedList type values 128
  else mkList type values.toList

/-- Flatten the same quotation into an array without repeating the tail. -/
private def arrayOf (type : Expr) (values : Array Expr) : Expr :=
  mkApp2 (mkConst ``List.toArray [Level.zero]) type (entriesOf type values)

/-- Quote a finite table with the given key and value quoters. -/
def quoteTable {κ α : Type} (κT αT : Expr) (key : κ → QuoteM Expr)
    (value : α → QuoteM Expr) (t : Table κ α) : QuoteM Expr := do
  let entries ← t.entries.mapM fun (k, v) => return mkPair κT αT (← key k) (← value v)
  return mkApp4 (mkConst ``Table.mk) κT αT (entriesOf (mkProd κT αT) entries.toArray) (← value t.default)

private def nameT : Expr := mkConst ``Name
private def optT (t : Expr) : Expr := mkApp (mkConst ``Option [Level.zero]) t

/-- Quote an argument of a simple ground value. -/
def quoteSimpleGroundArg : SimpleGroundArg → Expr
  | .tagged value => mkApp (mkConst ``SimpleGroundArg.tagged) (toExpr value)
  | .reference name => mkApp (mkConst ``SimpleGroundArg.reference) (toExpr name)
  | .rawReference name => mkApp (mkConst ``SimpleGroundArg.rawReference) (toExpr name)

/-- Quote a simple ground value. -/
def quoteSimpleGroundExpr : SimpleGroundExpr → Expr
  | .ctor index objects words scalars =>
      mkApp4 (mkConst ``SimpleGroundExpr.ctor) (toExpr index)
        (mkArray (mkConst ``SimpleGroundArg) (objects.map quoteSimpleGroundArg))
        (toExpr words) (toExpr scalars)
  | .string data => mkApp (mkConst ``SimpleGroundExpr.string) (toExpr data)
  | .pap function arguments =>
      mkApp2 (mkConst ``SimpleGroundExpr.pap) (toExpr function)
        (mkArray (mkConst ``SimpleGroundArg) (arguments.map quoteSimpleGroundArg))
  | .nameMkStr components => mkApp (mkConst ``SimpleGroundExpr.nameMkStr) (toExpr components)
  | .reference name => mkApp (mkConst ``SimpleGroundExpr.reference) (toExpr name)
  | .array elements =>
      mkApp (mkConst ``SimpleGroundExpr.array)
        (mkArray (mkConst ``SimpleGroundArg) (elements.map quoteSimpleGroundArg))
  | .byteArray data => mkApp (mkConst ``SimpleGroundExpr.byteArray) (toExpr data)

/-- Quote the recorded environment answers. -/
def quoteEnvironment (r : EnvironmentRecord) : QuoteM Expr := do
  let n (x : Name) : QuoteM Expr := pure (toExpr x)
  let b (x : Bool) : QuoteM Expr := pure (toExpr x)
  let boolT := mkConst ``Bool
  let pkgT := mkConst ``String
  let tb (t : Table Name Bool) := quoteTable nameT boolT n b t
  let on (t : Table Name (Option Name)) :=
    quoteTable nameT (optT nameT) n (fun x => pure (toExpr x)) t
  return mkAppN (mkConst ``EnvironmentRecord.mk) #[
    arrayOf (mkConst ``Import) (r.imports.map quoteImport), toExpr r.isModule,
    toExpr r.package?,
    ← quoteTable nameT (optT (optT pkgT)) n (fun x => pure (toExpr x)) r.importPackage?,
    ← tb r.usesModuleFrom,
    ← quoteTable nameT (optT (mkConst ``Expr)) n
        (fun x => return mkOption (mkConst ``Expr) (← x.mapM quoteExpr)) r.constantType?,
    ← on r.exportName?,
    ← quoteTable nameT pkgT n (fun x => pure (toExpr x)) r.symbolStem,
    ← tb r.isSimpleGroundDecl, ← tb r.isClosedTermName,
    ← quoteTable nameT (optT (mkConst ``ExternAttrData)) n
        (fun x => pure (mkOption (mkConst ``ExternAttrData) (x.map quoteExternAttrData)))
        r.externAttrData?,
    ← quoteTable (mkProd nameT nameT) (optT pkgT)
        (fun (a, c) => pure (mkPair nameT nameT (toExpr a) (toExpr c)))
        (fun x => pure (toExpr x)) r.externNameFor?,
    ← tb r.isExternC, ← tb r.hasInitAttr, ← tb r.isIOUnitInitFn,
    ← tb r.isIOUnitBuiltinInitFn, ← on r.initFnName?, ← on r.builtinInitFnName?,
    ← tb r.isMarkedMeta,
    ← quoteTable nameT (optT (mkConst ``SimpleGroundExpr)) n
        (fun x => pure (mkOption (mkConst ``SimpleGroundExpr) (x.map quoteSimpleGroundExpr)))
        r.simpleGroundExpr?]

/-- Keep the ordinary quotation for small records. The local entries count
the bindings across all bodies, including deeply nested join points.
Beyond a thousand bindings, compile the lists in separate functions. -/
private def splitRecording (t : Resolve.LocalTable) : Bool :=
  t.letDecls.length + t.params.length + t.funDecls.length > 1024

/-- A declaration or a join quotes an entire body. A single group of 32
such quotations can exceed the compiler's recursion limit even after
splitting the other lists of locals. Keep at most four bodies in each
builder. This changes the grouping only, preserving list order and the
recording reduced by the kernel. -/
private def bodiesPerSegment : Nat := 4

/-- Isolate a closed subtree of a quoted impure body. A thunked
builder is definitionally its result when applied to the unit value. -/
private def codePart (body : Expr) : Expr :=
  let unit := mkConst ``Unit
  let builder := Expr.forallE .anonymous unit (atImpure ``Code) .default
  let fn := mkLambda .anonymous .default unit body
  let thunk := mkApp2 (mkConst ``Thunk.mk [Level.zero]) builder
    (mkLambda .anonymous .default unit fn)
  mkApp3 (mkConst ``Thunk.get [Level.zero]) builder thunk (mkConst ``Unit.unit)

/-- Limit how many constructor applications are compiled together.
Only split complete code nodes, never binders or constructor arguments. -/
private partial def partitionCode (e : Expr) : Expr × Nat := Id.run do
  if !e.isApp then return (e, 0)
  let mut args := e.getAppArgs
  let mut size := 1
  for i in [:args.size] do
    let (child, weight) := partitionCode args[i]!
    args := args.set! i child
    size := size + weight
  let value := mkAppN e.getAppFn args
  if size ≥ 2200 && (value.isAppOfArity ``Code.let 3 ||
      value.isAppOfArity ``Code.jp 3 || value.isAppOfArity ``Code.cases 2) then
    return (codePart value, 0)
  return (value, size)

/-- Quote the internalized local context. -/
def quoteLocalTable (t : Resolve.LocalTable) : QuoteM Expr := do
  let fvarT := mkConst ``FVarId
  let split := splitRecording t
  let quoteJoin (d : FunDecl .impure) : QuoteM Expr := do
    let value ← quoteFunDecl d
    return if split then (partitionCode value).1 else value
  let pairs {α : Type} (αT : Expr) (q : α → QuoteM Expr) (xs : List (FVarId × α))
      (width : Nat := 512) :
      QuoteM Expr := do
    let entries ← xs.mapM fun (f, x) => return mkPair fvarT αT (toExpr f) (← q x)
    let type := mkProd fvarT αT
    return if split then mkSegmentedList type entries.toArray width else mkList type entries
  return mkApp3 (mkConst ``Resolve.LocalTable.mk)
    (← pairs (atImpure ``LetDecl) quoteLetDecl t.letDecls)
    (← pairs (atImpure ``Param) quoteParam t.params)
    -- A join contains its whole body, just like a declaration below.
    (← pairs (atImpure ``FunDecl) quoteJoin t.funDecls bodiesPerSegment)

/-- Quote a recording. -/
def quoteRecording (r : Recording) : QuoteM Expr := do
  let declT := atImpure ``Decl
  let split := splitRecording r.internalized.locals
  -- A declaration quotes its entire body, so fewer fit in one segment.
  let declarations (xs : Array (Decl .impure)) : QuoteM Expr := do
    let values ← xs.mapM quoteDecl
    if !split then return mkArray declT values
    return mkApp2 (mkConst ``List.toArray [Level.zero]) declT
      (mkSegmentedList declT (values.map fun v => (partitionCode v).1) bodiesPerSegment)
  return mkAppN (mkConst ``Recording.mk) #[toExpr r.moduleName,
    arrayOf nameT (r.declarationNames.map toExpr),
    ← quoteEnvironment r.environment,
    ← declarations r.localDeclarations,
    mkApp2 (mkConst ``Resolve.InternalizedDeclarations.mk)
      (← declarations r.internalized.declarations)
      (← quoteLocalTable r.internalized.locals),
    arrayOf (atImpure ``Signature) (← r.otherModuleDeclarations.mapM quoteSignature),
    toExpr r.closureMaxArgs]

/-! ## The command -/

/-- The options under which Lean's command line elaborates a module: asynchronously. Lean numbers the auxiliary
definitions, matchers and proofs of a declaration by a counter that every asynchronous branch of the elaboration
advances, so that without the option the name `d._aux_3` of the compiled module can be that of another field. -/
def commandLineOptions : Options := Elab.async.set {} true

/-- Record the compiler and preparation output for `names` in module `moduleName`; with `cut`, of
the preparation that leaves the chains of the closed terms `names` read out (`prepare`). -/
def recordOf (moduleName : Name) (names : Array Name) (cut : Bool := false) :
    CoreM (Except String Recording) := do
  let resolved ← match ← prepare names cut with
    | .ok resolved => pure resolved
    | .error message => return .error message
  let queried := (resolved.localDeclarations.map (·.name) ++
    resolved.otherModuleDeclarations.map (·.name)).toList
  return .ok {
    moduleName
    declarationNames := names
    environment := .ofView (.ofEnvironment (← getEnv)) queried
    localDeclarations := resolved.localDeclarations
    internalized := resolved.internalized
    otherModuleDeclarations := resolved.otherModuleDeclarations
    closureMaxArgs := Lean.closureMaxArgs }

/--
The recording of the declarations `requested` of the current module, closed
under the local declarations they use: what Lean's compiler and the emitter's
preparation compute for `emitCForDecls` on them.
-/
def recordingFor (requested : Array Name) : CoreM Recording := do
  -- The emitter sorts the used local declarations by their index among
  -- the targets, so the targets are closed under local dependencies.
  let (used, _) ← collectUsedDecls requested
  let names := requested ++ (used.map (·.name)).filter (!requested.contains ·)
  match ← recordOf (← getMainModule) names with
  | .ok recording => pure recording
  | .error message => throwError "certilean_record: {message}"

/--
Add the constant `declName : Recording` holding `recording`, by default `f.certified.record`, where
`f` is the first declaration name of `recording`, and return its name.
-/
def addRecordingConstant (recording : Recording)
    (declName : Name := recording.declarationNames[0]! ++ `certified ++ `record) : CoreM Name := do
  let names := recording.declarationNames
  let value ← match quoteRecording recording with
    | .ok value => pure value
    | .error message => throwError "certilean_record: cannot quote {message}"
  -- Every member proof reaches this same recording during its axiom audit.
  -- Share the repeated declarations and locals within this quotation.
  let value := _root_.ShareCommon.shareCommon' value
  addAndCompileSync <| .defnDecl {
    name := declName, levelParams := [], type := mkConst ``Recording, value
    hints := .regular 0, safety := .safe }
  addDocStringCore declName
    s!"What Lean's compiler and the emitter's preparation compute for \
      `emitCForDecls` on {names.toList}."
  return declName

/--
Record the code of the requested declarations and its local dependencies. For a generated
constructor index, record its actual implementation but name the recording after the safe index.
-/
def addRecording (requested : Array Name) : CoreM Name := do
  let env ← getEnv
  let names := requested.map (codeName env)
  let recording ← recordingFor names
  addRecordingConstant recording (certileanNamespace env names[0]! ++ `record)

/--
`certilean_record f g ...` adds `f.certified.record : Recording`, what Lean's
compiler and the emitter's preparation compute for `emitCForDecls` on `f g ...`
in the current module; when `f` is a declaration of an imported module, with
`CertiLean.Tactic.Certify.Imported` imported, what they compute at the end of
that module (`Imported.recordImported`).
-/
syntax (name := recordCertiLean) "certilean_record " ident+ : command

/-- Elaborates `certilean_record f g ...` for declarations of the current module: resolves each name to one constant
and adds their recording with `addRecording`. -/
@[command_elab recordCertiLean] def elabRecordCertiLean : CommandElab := fun stx => do
  match stx with
  | `(certilean_record $ids*) =>
      liftCoreM do
        discard <| addRecording (← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id)
  | _ => throwUnsupportedSyntax

end CertiLean.Tactic.Certify
