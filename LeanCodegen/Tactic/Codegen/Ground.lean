/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Evaluation
import LeanCodegen.Program.Ground.Layout
import LeanCodegen.Tactic.Codegen.Record

/-!
# The ground route

A simple ground declaration `x` of Lean 4.35 has no C function: Lean's `emitGroundDecl` prints
static objects and a pointer global `l_x` to one of them. `certify_ground x y ...` records
`x y ...` together (`x.codegen.record`), runs `certify`'s bridge check on the recording
(`bridgeCheck`, phase B of `certify`: the recorded compiler output, preparation run and
environment answers against the real ones, and the C text of the recording against Lean 4.35's
`EmitC` output for the module) and fails with its reason when they differ, evaluates the pipeline
on the recording under `Config.lp64InlineClosure` with the kernel, and adds, for each of
`x y ...`:

* `x.codegen.groundRead`: the reader `ToClight.pointerGroundValue?` reads the value `V` (a
  `ToClight.GroundValue` literal, computed by the interpreter and checked by the kernel) from the
  pointer global of `x` among the items of the certified translation unit at the indices of the
  global definitions named after it (`groundIndices`), or among all its items when that read
  fails;
* `x.codegen.groundLayout`, when the type of `x` has a `ToClight.GroundLayout` instance:
  `GroundLayout.layout x = V`, by `rfl`, checked by the kernel (see below);
* `x.codegen.ground`: `initialMemory P = some memory`, where `P` is the program of the
  complete-program certificate `x.codegen.groundCertificate` (`Program.assembled` of the prelude
  and the lowering of the evaluation, under `Config.lp64InlineClosure`), and in `memory` the
  block of the pointer global of `x` holds at offset 0 a word that represents
  `GroundLayout.layout x` when `x.codegen.groundLayout` exists, and `V` otherwise
  (`Global.GroundRepresents`), from `Certificate.pointerGroundValue?_represents`.

The shared declarations are `x.codegen.groundEvaluation` (with `groundEvaluation_eq`),
`groundValid`, `groundSections` (with `groundSections_eq`), `groundChecks` and
`groundCertificate`, for the first name `x`.

## Claim level

`x.codegen.ground` is a claim about the initial memory of the RECONSTRUCTED program, not about a
run: there is no Clight function to run. The kernel checks three things: the reader reads `V` from the C of the recording, the text
that the transparent emitter prints from it (`x.codegen.groundRead`); in the initial memory of the
program assembled from that C, the static object graph of `l_x` represents `V`
(`x.codegen.ground`); and, for a type with a `GroundLayout` instance, `V` is the layout of the
value of `x` (`x.codegen.groundLayout`, see "The value of `x`").

What connects this C to the C that Lean emits is the bridge check, which the interpreter runs
before the route adds anything (by `certify_ground`, and by phase B of `certify` before phase S
runs the route): it compares the recorded C text with the output of Lean 4.35's
`emitCForDecls` for the module. No theorem depends on it.

`V` is an input: Lean's compiler computes it. Its closed-term analysis (`detectSimpleGround`,
Lean 4.35 `Compiler/LCNF/SimpleGroundExpr.lean`, with `ctorLayoutExt` for the layout and the
boxing of small scalars) stores a `SimpleGroundExpr` for `x` in the environment; the recording
holds that answer (`environment.simpleGroundExpr?`, which the bridge check compares with
`getSimpleGroundExpr`), and the transparent emitter prints it as the static objects that the
reader reads.

### The value of `x`

When the type `α` of `x` has a `GroundLayout α` instance (`Program.Ground.Layout`), the route
checks, before it adds any declaration, that `GroundLayout.layout x = V` holds by `rfl` in the
kernel (`groundLayoutEquation?`: `Kernel.isDefEq`, which unfolds the definition `x`, the instance
and the literal `V`; no `decide`), fails when it does not, and adds the equation as
`x.codegen.groundLayout`. `x.codegen.ground` then states that the static object graph represents
`GroundLayout.layout x`: the value of the Lean definition `x`, in the layout the instances
specify. The instances are the trusted specification of Lean 4.35's object layout and are not
proved against `ctorLayoutExt`. Since `V` is read from the C that the bridge check compares with
Lean's `EmitC` output, an instance that disagrees with the compiler on `x` makes the check fail;
what stays trusted is that the instance is the encoding of the value (see `Program.Ground.Layout`,
"The trust point"). The instances of the library cover `Nat`, `String`, `Bool`, `Unit`, `UInt8`,
`UInt16`, `UInt64` and `Fin n` (in object positions), `Prod`, `Option` and `List`, and
`GroundScalar` gives the scalar fields `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Bool` and `Char`
of a structure, whose instance a user writes with `ToClight.scalarArea`
(`LeanCodegenTest.Program.GroundLayout` has structures of scalars, an enumeration and the
instances of the library). No simple ground declaration of Lean 4.35 has a `Char`, a `UInt32` or
an `Int` in an object position, so these have no `GroundLayout` instance.

When the type has no instance (a user structure without one, ...) or `x` has universe parameters,
there is no `x.codegen.groundLayout`, and that `V` is the value of `x` is NOT proved. Ground
results are reported in their own column and are not counted at level (3).

A constant whose static graph holds a closure (`lean_closure_object`), an array or a byte array,
or that has an `[init]` attribute, has no ground claim: the reader reads no value for it, and
`certify_ground` fails with that reason.

With the option `codegen.ground` (false by default), phase S of `certifyDeclaration` runs this
route on a simple ground declaration (`groundRejection`), and its rejection names
`x.codegen.ground`; the verdict stays a rejection in phase S, and `certify_codegen` discards the
declarations of a rejected declaration, these included. `certify_ground` keeps them.

## Cost

The kernel time of `certify_ground` goes to `groundEvaluation_eq`, the kernel evaluation of the
pipeline on the recording, which all names of one `certify_ground` share; to `groundChecks`; and
to each `x.codegen.groundRead`. A read decides, in the kernel, the `String` equalities of
`findGlobalDefinition?`, which compares the name it looks for with the names of the global
definitions before it, for the pointer global and for every static the read follows, and it
decodes the initializers. It reads from the items at the indices `groundIndices` computes at
elaboration time, so the comparisons do not grow with the number of globals of the module; only
when that read fails does it read from all items.
Reading from a literal of the items of the unit is not cheaper. A reader whose steps take the
index of the static and whose name equalities are hypotheses closed by `rfl` (equal literals,
no decision) would decide none of them; it needs a new reader and a new proof of
`Certificate.groundValue?_represents`.

## Sharing the evaluation with `certify_codegen`

Phase S rejects a simple ground declaration `x` from the compiled evaluation, before K, so that
the rejection costs no kernel evaluation: when the route runs there, `x.codegen.evaluation`,
`evaluation_eq`, `valid` and `checks` do not exist yet, and the route adds its own
`groundEvaluation`, `groundValid`, `groundSections` and `groundChecks`. Sharing would need the
ground branch of `selectBody` to run after K and the checks of `certifyRecordedCosting` under
`Config.lp64InlineClosure` (its `object` branch), and the route to build `groundCertificate` from
`x.codegen.valid` and `x.codegen.checks` with `Config.lp64InlineClosureFacts` (the literal of
`evaluation_eq` passes through `Quote.quoteSourceIdentifiers`; the reads are about that literal).
`certify_codegen x` records `x` alone (`recordingFor #[x]`), so for one declaration this moves
the evaluation from the route to K and saves none; an evaluation is saved only when one
recording holds several declarations, as in `certify_ground x y ...`.
-/

namespace LeanCodegen.Tactic.Codegen

open Lean Elab Command Term Meta
open LeanCodegen.EndToEnd
open LeanCodegen.EmitC
open LeanCodegen.EmitC.ToClight (GroundLayout GroundValue pointerGroundValue?)
open LeanCodegen.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram)

register_option codegen.ground : Bool := {
  defValue := false
  descr := "run the ground route (`certify_ground`) on simple ground declarations in phase S"
}

/-- The term of the literal `value`. -/
partial def groundValueSyntax : GroundValue → TermElabM Term
  | .boxed value => `(LeanCodegen.EmitC.ToClight.GroundValue.boxed $(quote value))
  | .string data => `(LeanCodegen.EmitC.ToClight.GroundValue.string $(quote data))
  | .constructor tag objects scalarWords => do
      let objects ← objects.toArray.mapM groundValueSyntax
      let scalarWords : Array Term := scalarWords.toArray.map fun word => quote word
      `(LeanCodegen.EmitC.ToClight.GroundValue.constructor $(quote tag) [$objects,*]
          [$scalarWords,*])

/-- Elaborate `type` and `proof` and add the theorem `name`, checked synchronously. -/
def addGroundTheorem (name : Name) (type proof : Term) (doc : String) : TermElabM Unit := do
  let type ← withoutErrToSorry do
    let type ← elabType type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars type
  let value ← withDeclName name <| withOptions (Elab.async.set · false) <| withoutErrToSorry do
    let value ← elabTermEnsuringType proof type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  withOptions (Elab.async.set · false) <|
    addDecl <| .thmDecl { name, levelParams := [], type, value }
  addDocStringCore name doc

/-- The C name of the pointer global of `x` in `evaluation`, or why `x` has no ground claim. -/
def groundCName (evaluation : Evaluation) (x : Name) : Except String String :=
  match evaluation.functions.lookup x with
  | some info =>
      if info.hasInitAttribute then
        .error s!"{x} has an [init] attribute: the module initializer sets its global \
          {info.declarationCName}, which has no static object"
      else if info.declarationMode == .simpleGround then .ok info.cName
      else .error s!"{x} is not a simple ground declaration"
  | none => .error s!"{x} is not in the function table of the evaluation"

/--
The indices of the global definitions among `items` whose names start with `cName`: the pointer
global `cName` and the statics that Lean 4.35 names after it (`cName___closed__k_value`). A read
from the items at these indices searches them, not the whole unit.
-/
def groundIndices (items : List Surface.ExternalItem) (cName : String) : List Nat :=
  items.zipIdx.filterMap fun
    | (.globalDefinition definition, index) =>
        if cName.isPrefixOf definition.name then some index else none
    | _ => none

/-- The fuel of the reader on `evaluation`: one more than the number of items of its unit. -/
def groundFuel (evaluation : Evaluation) : Nat :=
  (evaluation.fileUnit Config.lp64InlineClosure).items.length + 1

/--
The value the reader reads from the pointer global `cName` of `evaluation`, or why it reads none.
-/
def groundValue (evaluation : Evaluation) (x : Name) (cName : String) :
    Except String GroundValue :=
  match pointerGroundValue? (evaluation.fileUnit Config.lp64InlineClosure).items
      (groundFuel evaluation) cName with
  | some value => .ok value
  | none => .error s!"the reader reads no ground value from {cName}, the global of {x}: its \
      static object graph has an object other than a ground string or constructor (a closure, \
      an array or a byte array), or a field that is neither boxed nor an address"

/-- The `GroundValue` term of the literal `value`, elaborated. -/
def groundValueExpr (value : GroundValue) : TermElabM Expr := withoutErrToSorry do
  let value ← elabTerm (← groundValueSyntax value) (some (Lean.mkConst ``GroundValue))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/--
The equation `GroundLayout.layout x = V`, where `V` is the literal `value`, after the kernel has
checked it (`Kernel.isDefEq`, which unfolds `x`, the instance and `V`; no `decide`), or `none`
when `x` has universe parameters or its type has no `GroundLayout` instance. Fails when the kernel
does not check it: the value read from the C of the recording differs from the layout of the
value of `x`, or the kernel does not reduce the two to the same term.
-/
def groundLayoutEquation? (x : Name) (value : GroundValue) : TermElabM (Option Expr) := do
  let info ← getConstInfo x
  unless info.levelParams.isEmpty do return none
  let some layoutInstance ← synthInstance? (mkApp (Lean.mkConst ``GroundLayout) info.type)
    | return none
  let layout := mkApp3 (Lean.mkConst ``GroundLayout.layout) info.type
    (← instantiateMVars layoutInstance) (Lean.mkConst x)
  let valueE ← groundValueExpr value
  match Kernel.isDefEq (← getEnv) {} layout valueE with
  | .ok true => return some (← mkEq layout valueE)
  | .ok false => throwError "certify_ground: the value {repr value} that the reader reads from \
      the C of the recording for {x} is not GroundLayout.layout {x}, the layout of the value of \
      the definition: the kernel does not check their equation by rfl"
  | .error error => throwError "certify_ground: the kernel fails on \
      `GroundLayout.layout {x} = {repr value}`: {error.toMessageData {}}"

/--
The ground route on the recording `recordName` (whose value is `recording`) for its declarations
`targets`: add the shared declarations and `x.codegen.groundRead` and `x.codegen.ground` for each
`x` of `targets` (see the module docstring), and, when the type of `x` has a `GroundLayout`
instance, `x.codegen.groundLayout`; return the names of the `x.codegen.ground`. Fails, before it
adds a declaration, when a target has no ground claim or the kernel does not check
`GroundLayout.layout x = V` (`groundLayoutEquation?`).
-/
def certifyGround (recordName : Name) (recording : Recording) (targets : Array Name) :
    TermElabM (Array Name) := do
  let evaluation ← match evaluate Config.lp64InlineClosure recording with
    | .ok evaluation => pure evaluation
    | .error error => throwError "certify_ground: the evaluation fails: {repr error}"
  let fuel := groundFuel evaluation
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let reads ← targets.mapM fun x => do
    let cName ← match groundCName evaluation x with
      | .ok cName => pure cName
      | .error reason => throwError "certify_ground: {reason}"
    let value ← match groundValue evaluation x cName with
      | .ok value => pure value
      | .error reason => throwError "certify_ground: {reason}"
    let indices := groundIndices items cName
    let indexed := pointerGroundValue? (indices.filterMap (items[·]?)) fuel cName
    let value := indexed.getD value
    pure (x, cName, value, indices, indexed.isSome, ← groundLayoutEquation? x value)
  let ns := recordName.getPrefix
  let evaluationName := ns ++ `groundEvaluation
  let config := Lean.mkConst ``Config.lp64InlineClosure
  discard <| addValueReusing none evaluationName (evaluationName.appendAfter "_eq")
    (Lean.mkConst ``Evaluation)
    (mkApp2 (Lean.mkConst ``evaluate) config (Lean.mkConst recordName))
    (some s!"The evaluation of the pipeline under `Config.lp64InlineClosure` on \
      `{recordName}`, checked by the kernel in `{evaluationName.appendAfter "_eq"}`.") false
  let validName := ns ++ `groundValid
  let evaluationE := Lean.mkConst evaluationName
  let recordE := Lean.mkConst recordName
  withOptions (Elab.async.set · false) <| addDecl <| .thmDecl {
    name := validName, levelParams := []
    type := mkApp3 (Lean.mkConst ``Evaluation.Valid) config recordE evaluationE
    value := mkApp4 (Lean.mkConst ``evaluate_valid) config recordE evaluationE
      (Lean.mkConst (evaluationName.appendAfter "_eq")) }
  addDocStringCore validName s!"The stage facts of `{evaluationName}`."
  let sectionsName := ns ++ `groundSections
  let build ← elabTerm (← `(LeanCodegen.EmitC.Clight.build
    $(mkCIdent recordName).moduleName $(mkCIdent recordName).emitEnvironment
    $(mkCIdent recordName).localDeclarations)) none
  discard <| addValueReusing none sectionsName (sectionsName.appendAfter "_eq")
    (Lean.mkConst ``Clight.GeneratedSections) (← instantiateMVars build)
    (some s!"The typed initialization sections of `{recordName}`.") false
  let checksName := ns ++ `groundChecks
  let validI := mkCIdent validName
  let evaluationI := mkCIdent evaluationName
  let recordI := mkCIdent recordName
  addGroundTheorem checksName
    (← `(LeanCodegen.EndToEnd.Evaluation.Checks
      LeanCodegen.EndToEnd.Config.lp64InlineClosureFacts $recordI $evaluationI))
    (← `({
      render_eq :=
        LeanCodegen.EndToEnd.Evaluation.Valid.render_eq_of_build $validI
          $(mkCIdent (sectionsName.appendAfter "_eq")) <| by
            simp only [$(mkCIdent sectionsName):ident,
              LeanCodegen.EmitC.Clight.GeneratedSections.render,
              LeanCodegen.EmitC.InitializationClight.Program.render,
              LeanCodegen.EmitC.InitializationClight.Section.render,
              LeanCodegen.EmitC.InitializationClight.importedDeclarationText,
              LeanCodegen.EmitC.InitializationClight.renderStatements,
              LeanCodegen.EmitC.InitializationClight.Statement.render,
              LeanCodegen.EmitC.Surface.Expr.render,
              LeanCodegen.EmitC.Surface.IntegerSuffix.render, List.map_cons, List.map_nil]
            decide +kernel
      own := by decide +kernel
      disjoint := by decide +kernel }))
    s!"The checks of `{evaluationName}` that `evaluate` does not compute."
  let certificateName := ns ++ `groundCertificate
  let certificate ← withoutErrToSorry do
    let certificate ← elabTerm (← `(LeanCodegen.EndToEnd.Evaluation.Valid.programCertificate
      $validI LeanCodegen.EndToEnd.Config.lp64InlineClosureFacts $(mkCIdent checksName))) none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars certificate
  addDecl <| .defnDecl {
    name := certificateName, levelParams := [], type := ← inferType certificate
    value := certificate, hints := .regular 0, safety := .safe }
  modifyEnv (addNoncomputable · certificateName)
  addDocStringCore certificateName s!"The complete-program certificate of `{evaluationName}` \
    under `Config.lp64InlineClosure`."
  let certificateI := mkCIdent certificateName
  reads.mapM fun (x, cName, value, indices, indexed, equation?) => do
    let (itemsT, subsetT, itemsDoc) ← if indexed then do
        let indicesT : Array Term := indices.toArray.map fun index => quote index
        pure (← `(([$indicesT,*] : List Nat).filterMap fun index =>
            (LeanCodegen.EmitC.Program.Certificate.surfaceUnit $certificateI).items[index]?),
          ← `(fun _ member => LeanCodegen.EmitC.ToClight.mem_of_mem_filterMap_getElem? member),
          s!"the items at the indices {indices} of")
      else pure (← `((LeanCodegen.EmitC.Program.Certificate.surfaceUnit $certificateI).items),
          ← `(fun _ member => member), "the items of")
    let valueT ← groundValueSyntax value
    let readName := x ++ `codegen ++ `groundRead
    let readType ← withoutErrToSorry do
      let type ← elabType (← `(LeanCodegen.EmitC.ToClight.pointerGroundValue? $itemsT
        $(quote fuel) $(quote cName) = some $valueT))
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    let some (_, lhs, _) := readType.eq? | throwError "certify_ground: not an equation"
    withOptions (Elab.async.set · false) <| addDecl <| .thmDecl {
      name := readName, levelParams := [], type := readType, value := ← mkEqRefl lhs }
    addDocStringCore readName s!"The reader reads `{repr value}` from the pointer global \
      `{cName}` of `{x}` in {itemsDoc} the translation unit of `{certificateName}`, checked by \
      the kernel."
    let layoutName := x ++ `codegen ++ `groundLayout
    let (representedT, rewriteT, valueDoc) ← match equation? with
      | some equation => do
          withOptions (Elab.async.set · false) <| addDecl <| .thmDecl {
            name := layoutName, levelParams := [], type := equation
            value := ← mkEqRefl equation.appFn!.appArg! }
          addDocStringCore layoutName s!"The layout of the value of `{x}` (`GroundLayout.layout`, \
            whose instances specify Lean 4.35's object layout) is `{repr value}`, the value \
            `{readName}` reads from the C of the recording: `rfl`, checked by the kernel, which \
            unfolds `{x}`."
          pure (← `(LeanCodegen.EmitC.ToClight.GroundLayout.layout $(mkCIdent x)),
            ← `(tactic| rw [$(mkCIdent layoutName):ident]),
            s!"`GroundLayout.layout {x}`, the object layout of the value of the Lean definition \
              `{x}`, which is `{repr value}`, the value `{readName}` reads from the C of the \
              recording (`{layoutName}`, by `rfl`). That the instances of `GroundLayout` and \
              `GroundScalar` are the layout of Lean's compiler is not proved: they are the \
              specification (`Program.Ground.Layout`)")
      | none => pure (valueT, ← `(tactic| skip),
          s!"`{repr value}`, the value `{readName}` reads from the C of the recording. Not \
            proved: that `{repr value}` is the value of the Lean definition `{x}`, whose type has \
            no `GroundLayout` instance. It is an input, the closed term Lean's compiler stored \
            for `{x}` (`detectSimpleGround`), which the recording holds; see \
            `Tactic.Codegen.Ground`")
    let groundName := x ++ `codegen ++ `ground
    addGroundTheorem groundName
      (← `(∃ memory,
        initialMemory (LeanCodegen.EmitC.Program.Certificate.program $certificateI) = some memory ∧
          ∃ block word,
            (ofProgram (LeanCodegen.EmitC.Program.Certificate.program $certificateI)).findSymbol
                (LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier $(quote cName)) =
              some block ∧
            memory.load .int64 block 0 = some word ∧
            GroundRepresents memory word $representedT))
      (← `(by
        $rewriteT:tactic
        obtain ⟨memory, initialized⟩ :=
          LeanCodegen.EmitC.Program.Certificate.lp64_initialMemory_exists $certificateI []
            LeanCodegen.EndToEnd.Config.lp64InlineClosureFacts.header_eq
        exact ⟨memory, initialized,
          LeanCodegen.EmitC.Program.Certificate.pointerGroundValue?_represents $certificateI
            initialized $subsetT $(mkCIdent readName)⟩))
      s!"The initial memory of the reconstructed program of `{certificateName}` \
        (`Program.assembled` of the prelude and the lowering of `{evaluationName}`, the evaluation \
        of the recording under `Config.lp64InlineClosure`) exists, and in it the block of the \
        pointer global `{cName}` of `{x}` holds at offset 0 a word that represents {valueDoc} \
        (`GroundRepresents`). The bridge check, run by the interpreter before this theorem was \
        added, compared that C with Lean's `EmitC` output; no theorem depends on it."
    pure groundName

/--
The value the interpreter computes for the `Recording` constant `recordName` (as `certify`'s
`addRecorded` does), after `bridgeCheck` on it: fails with the bridge's reason when the recorded
compiler output, preparation run, environment answers or C text differ from what the real
compiler, environment and Lean 4.35's `EmitC` compute in the current module.
-/
def bridgedRecording (recordName : Name) : CoreM Recording := do
  let recording ← evalRecording recordName
  match ← bridgeCheck recording with
  | .ok () => pure recording
  | .error message => throwError "certify_ground: check_bridge {recordName}: {message}"

/--
The ground route of `certify_ground` on the `Recording` constant `recordName` for its
declarations `targets`: `bridgedRecording recordName`, then `certifyGround` on the recording.
Through `certify_ground` the constant is the recording `recordingFor` computes in the current
module, so the bridge check rejects it only when the transparent emitter's C text differs from
`EmitC`'s; `LeanCodegenTest.Program.GroundBridge` checks the rejection on a tampered recording.
-/
def certifyGroundRecorded (recordName : Name) (targets : Array Name) :
    TermElabM (Array Name) := do
  certifyGround recordName (← bridgedRecording recordName) targets

/--
`certify_ground x y ...` records `x y ...` together as `x.codegen.record`, runs the bridge check
of `certify` on the recording (`bridgedRecording`), and adds `x.codegen.ground`,
`y.codegen.ground`, ...: in the initial memory of the program reconstructed from the recording,
the pointer global of each points to a static object graph that represents the value the reader
reads from the C of the recording. When the type of `x` has a `GroundLayout` instance, the kernel
checks that this value is `GroundLayout.layout x` (`x.codegen.groundLayout`), and
`x.codegen.ground` states it for `GroundLayout.layout x`; otherwise, that the value is the value
of the Lean definition is not proved (see the module docstring of `Tactic.Codegen.Ground`).
-/
syntax (name := certifyGroundCommand) "certify_ground " ident+ : command

@[command_elab certifyGroundCommand] def elabCertifyGround : CommandElab := fun stx => do
  match stx with
  | `(certify_ground $ids*) =>
      liftTermElabM do
        let targets ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
        let recordName ← addRecordingConstant (← recordingFor targets)
        discard <| certifyGroundRecorded recordName targets
  | _ => throwUnsupportedSyntax

/--
The reason of phase S for the simple ground declaration `x`, recorded in `recordName` (whose value
is `recording`, which phase B has checked with `bridgeCheck`): with the option `codegen.ground`,
the ground route runs on the recording (`certifyGround`, unless `x.codegen.ground` exists) and the
reason names `x.codegen.ground`, which the kernel has checked, or says why the route fails;
without it, `reason`.
-/
def groundRejection (x recordName : Name) (recording : Recording) (reason : String) :
    TermElabM String := do
  unless codegen.ground.get (← getOptions) do return reason
  let groundName := x ++ `codegen ++ `ground
  let claim (layout : Bool) : String :=
    if layout then s!"in the initial memory of the program reconstructed from the recording, \
      the global points to a static object graph that represents GroundLayout.layout {x}, the \
      layout of the value of the Lean definition, which the kernel checked is the value read \
      from the C of the recording, which phase B compared with EmitC's (that the GroundLayout \
      instances are Lean's layout is not proved)"
    else s!"in the initial memory of the program reconstructed from the recording, the global \
      points to a static object graph that represents the value read from the C of the \
      recording, which phase B compared with EmitC's (that this value is the value of the Lean \
      definition is not proved: its type has no GroundLayout instance)"
  let layoutName := x ++ `codegen ++ `groundLayout
  if (← getEnv).contains groundName then
    return s!"{reason}; {groundName} exists: {claim ((← getEnv).contains layoutName)}"
  try
    let names ← certifyGround recordName recording #[x]
    return s!"{reason}; the ground route checks {names.toList} with the kernel: \
      {claim ((← getEnv).contains layoutName)} (the rejection discards the declarations; \
      certify_ground keeps them)"
  catch error =>
    return s!"{reason}; the ground route fails: {← error.toMessageData.toString}"

end LeanCodegen.Tactic.Codegen
