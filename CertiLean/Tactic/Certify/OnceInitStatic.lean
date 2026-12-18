/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.WarmReach
import CertiLean.Tactic.Certify.OnceInitObjectNested

/-!
# The initializer of an object once cell that reads ground statics, in certify

At a body whose head reads an object once cell (the cold claim `f.certified.refines_cold`,
`OnceCellsCallRefines` under the premise `EndToEnd.ObjectInitRefines`), when the body of the closed
term `c` of the cell reads ground statics (`Statics.staticReads`, each a 0-ary object declaration
whose global holds an object word, neither heap-valued nor scalar) and is built from constructors
and reads of these statics (`EndToEnd.constructorsCheck` over their names), certify states:

* `Once.staticInitRefines`: under `f.certified.init.<c>.certified`, the input of the call route at the
  C definition of `c` (`input`), the facts of the line route (`ready`), the table of its ground
  statics (`statics`), its body certified at them (`body_ready`, `Statics.bodyReady`) and the
  claim of the ground route at every value of the statics (`refines`, `StaticCallRefines`,
  `Statics.refinesClaim`);
* `Once.addObjectStaticClaim`: `f.certified.refines_static_closed`, the claim of `f` from every caller
  world in which the statics of the initializer are placed (`StaticValues.Placed`), with the once
  cell of `c` cold or warm (`EndToEnd.OnceCellsCallRefinesWarm`), at every value of the statics
  that is a tagged scalar at each static (the premise `tagged`) and every stored object of the cell:
  `Closing.Input.CalleeEntryReady.onceObjectStaticCallRefines` at the read of the cold claim, with
  the initializer's function, `constructorsCheck` by `Eq.refl` and the identifiers of the statics
  apart from the cell's by `decide`.

These hold for every closed term whose body the line route, the ground route's body validation and
`constructorsCheck` take; the pinned test is an example.
-/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The declarations of the initializer of the closed term `c` under `scope.certified`, at the C
definition `index` of `evaluation` (of the record `recordE`, the evaluation `evaluationE`, its
facts `validE` and checks `checksE`, the source identifiers `bits` with their equation `bitsEq`;
`inline` under `Config.lp64InlineClosure`), whose body reads ground statics: `input`, `ready`
(`Closing.Input.LineCalleeReady`), `statics` (`Statics.staticsExpr` of `Statics.staticReads` of
the body), `body_ready` (`CalleeBodyReadyAt` at the statics over the generated callee of the line
route at `EndToEnd.dispatcher`, `Statics.bodyReady`) and `refines` (`StaticCallRefines` at every
value of the statics, `Statics.refinesClaim`). It returns `input`, `statics`, the names of the
statics and the kernel's cost. An error when `c` has parameters, its body reads no ground static,
a static is heap-valued or scalar (`Statics.heapValued`, `Statics.scalarValued`) or no C
definition of the module whose body boxes a `UInt8`, `UInt16` or `UInt32` value
(`taggedBoxCheck`, so that the module initializer stores a tagged scalar there), the body is not
built from constructors and reads of the statics (`constructorsCheck`) or a check fails. -/
def Once.staticInitRefines (c scope : Name) (evaluation : Evaluation) (index : Nat)
    (recordE evaluationE validE checksE bits bitsEq : Expr) (inline : Bool) :
    Elab.Term.TermElabM (Expr × Expr × List Name × KernelCost) := do
  let mut kernel : KernelCost := {}
  let add (total cost : KernelCost) : KernelCost :=
    { heartbeats := total.heartbeats + cost.heartbeats,
      milliseconds := total.milliseconds + cost.milliseconds }
  let some definition := evaluation.definitions[index]? | throwError "no definition {index}"
  unless definition.declaration.params.isEmpty do throwError "{c} has parameters"
  let .code code := definition.declaration.value | throwError "{c} has no body"
  let statics := Statics.staticReads evaluation.functions code
  if statics.isEmpty then throwError "the body of {c} reads no ground static"
  if Statics.heapValued evaluation.functions statics ||
      Statics.scalarValued evaluation.functions statics then
    throwError "the ground statics of {c} are heap-valued or scalar"
  let names := statics.toList.map (·.1)
  for name in names do
    let tagged := evaluation.definitions.any fun static =>
      static.declaration.name == name && match static.declaration.value with
        | .code body => taggedBoxCheck body
        | _ => false
    unless tagged do
      throwError "the static {name} of {c} is no box of a UInt8, UInt16 or UInt32 value \
        (taggedBoxCheck)"
  unless constructorsCheck names [] code do
    throwError "the body of {c} is not built from constructors and reads of its statics \
      (constructorsCheck)"
  let ns := scope ++ `certified
  let inputE := mkConst (ns ++ `input)
  addDefinition (ns ++ `input) (mkConst ``Closing.Input)
    (← callsInputOf recordE evaluationE validE checksE index inline)
    s!"The C definition of the closed term `{c}`, the initializer of its once cell: the input \
      of the call route."
  let programE := mkApp (mkConst ``Closing.Input.program) inputE
  let readyE := mkConst (ns ++ `ready)
  kernel := add kernel <| ← addTheorem (ns ++ `ready)
    (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE)
    (mkAppN (mkConst ``Closing.Input.of_lineCalleeCheck_of_evaluation_eq)
      #[inputE, bits, bitsEq,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
    s!"The facts of the line callee route at `{ns ++ `input}`, by the kernel's check."
  let declarations ← mkListLit
    (mkApp (mkConst ``Lean.Compiler.LCNF.Decl) (mkConst ``Lean.Compiler.LCNF.Purity.impure))
    [mkApp (mkConst ``Closing.Input.declaration) inputE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
  let calleeE ← Module.generatedCalleeE true inputE readyE programE runtimeE
  let profileE ← Once.profileInline inputE (← Module.profileAtInput inputE
    (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE))
  let staticsName := ns ++ `statics
  let staticsE ← Statics.staticsExpr statics
  addDefinition staticsName (← inferType staticsE) staticsE
    s!"The ground statics that the body of `{c}` reads: for each, its name and the LP64 \
      identifier of its global."
  let codeE := mkApp (mkConst ``Closing.Input.code) inputE
  let (type, value, witnessText) ← Statics.bodyReady
    (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE runtimeE declarations
    primitivesE calleeE profileE (mkConst staticsName) codeE
  kernel := add kernel <| ← addTheorem (ns ++ `body_ready) type value
    s!"The body of `{c}` is certified at the ground statics `{staticsName}` over the generated \
      callee of the line route with no call target (witness {witnessText}), one kernel \
      evaluation of `BodyModule.validate`."
  let (refinesType, refinesValue) ← Statics.refinesClaim inputE
    (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) inputE readyE)
    (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE readyE)
    (mkConst staticsName) (mkConst (ns ++ `body_ready)) programE
    (mkApp (mkConst ``Closing.Input.function) inputE)
    (mkApp (mkConst ``Closing.Input.declaration) inputE) codeE false
  kernel := add kernel <| ← addTheorem (ns ++ `refines) refinesType refinesValue
    s!"The Clight function `{ns ++ `input}.function` refines the body of `{c}` at every value \
      of the ground statics `{staticsName}`, from every caller world that places them \
      (`EndToEnd.StaticCallRefines`)."
  return (inputE, mkConst staticsName, names, kernel)

/-- The docstring of the claim `ns.refines_static_closed` of `f` at the object once read of the
closed term `c` whose initializer reads the ground statics `names`. -/
def Once.refinesStaticDoc (ns f c : Name) (names : List Name) : String :=
  s!"The claim of `{f}` from every caller world in which the ground statics {namesText names} \
    that the initializer of the once cell of `{c}` reads are placed (`StaticValues.Placed`), with \
    that cell cold or warm (`EndToEnd.OnceCellsCallRefinesWarm`): at every map of names to source \
    values whose value at `{c}` is an object of its IR type, and every value of the statics that \
    is a tagged scalar at each of them, the source runs of the initializer being those of the body \
    of `{c}` over the stored values of the statics. From the read of `{ns ++ `refines_cold}` and \
    `{ns ++ `init}.*.certified.refines` (`StaticCallRefines`), by \
    `Closing.Input.CalleeEntryReady.onceObjectStaticCallRefines`, with `constructorsCheck` by the \
    kernel and the identifiers of the statics apart from the cell's by `decide`."

/-- The claim `ns.refines_static_closed` of `f`, whose body starts with the object once read of the
closed term `c` (`reads = [c]`) and has the cold claim `ns.refines_cold`
(`Once.refinesObjectColdClaim`), when the body of `c` reads ground statics
(`Once.staticInitRefines`, under `ns.init.<c>.certified.*` at the last component `<c>` of `c`):
`Closing.Input.CalleeEntryReady.onceObjectStaticCallRefines` at the arguments of the cold claim up
to its body's `CalleeBodyReady` theorem, at the initializer's function with its lookup by
`Eq.refl`, the three premises of the cold claim on the stored value of `c`, a binder `staticValue`
for the values of the statics and a binder `tagged` for their premise, the lists of parameters and
the emission of the IR type by `Eq.refl`, `constructorsCheck` by `Eq.refl` and the premise `apart`
by `decide`. The kernel's cost, or the zero cost with the environment of before when
`ns.refines_cold` is no such claim, a step fails or an error stops the attempt (the trace class
`CertiLean.kernel` prints the reason). -/
def Once.addObjectStaticClaim (configName : Name) (evaluation : Evaluation)
    (recordE evaluationE validE checksE : Expr) (ns f : Name) (reads : List Name) :
    Elab.Term.TermElabM KernelCost := do
  let [c] := reads | return {}
  let env ← getEnv
  let cold := ns ++ `refines_cold
  unless Once.objectCold env cold do return {}
  let some (.thmInfo { value := coldValue, .. }) := env.find? cold | return {}
  let attempt : Elab.Term.TermElabM KernelCost := do
    let some index := evaluation.definitions.findIdx? (·.declaration.name == c)
      | throwError "no C definition of {c}"
    let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo (ns ++ `evaluation)).value!
    let scope := ns ++ `init ++ .mkSimple (c.componentsRev.head?.map toString |>.getD "")
    let (initInputE, staticsE, names, kernel) ← Once.staticInitRefines c scope evaluation index
      recordE evaluationE validE checksE bits bitsEq (configName == ``Config.lp64InlineClosure)
    lambdaTelescope coldValue fun xs body => do
      unless xs.size == 7 &&
          body.isAppOfArity ``Closing.Input.CalleeEntryReady.onceObjectInitCallRefines 15 do
        throwError "the proof of {cold} is no onceObjectInitCallRefines"
      let functionE := mkApp (mkConst ``Closing.Input.function) initInputE
      let definedType := (← inferType xs[4]!).replaceFVar xs[3]! functionE
      let defined ← mkEqRefl definedType.appArg!
      let parts := (body.getAppArgs.extract 0 10).map
        (·.replaceFVars #[xs[3]!, xs[4]!] #[functionE, defined])
      if parts.any (·.hasFVar) then
        throwError "the read of {cold} depends on a premise beyond its initializer"
      let head := mkConst ``Closing.Input.CalleeEntryReady.onceObjectStaticCallRefines
      withLocalDeclD `staticValue (← mkArrow (mkConst ``Name) (mkConst ``SourceValue))
          fun staticValue => do
        let declarationE := mkApp (mkConst ``Closing.Input.declaration) initInputE
        let codeE := mkApp (mkConst ``Closing.Input.code) initInputE
        let namesE ← mkListLit (mkConst ``Name) (names.map toExpr)
        let mut arguments := parts ++ #[xs[0]!, xs[1]!, xs[2]!,
          mkApp2 (mkConst ``StaticValues.mk) staticsE staticValue, declarationE, codeE, namesE]
        for _ in [0:2] do
          arguments := arguments.push (← mkEqRefl (← Once.nextBinder head arguments).appArg!)
        arguments := arguments.push
          (mkApp (mkConst (scope ++ `certified ++ `refines)) staticValue)
        arguments := arguments.push (← mkEqRefl (← Once.nextBinder head arguments).appArg!)
        let before := arguments
        withLocalDeclD `tagged (← Once.nextBinder head before) fun tagged => do
          let arguments := before.push tagged |>.push
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          let arguments := arguments.push (← mkDecideProof (← Once.nextBinder head arguments))
          let proof := mkAppN head arguments
          let binders := #[xs[0]!, xs[1]!, xs[2]!, staticValue, tagged]
          let statement ← mkForallFVars binders (← Core.betaReduce (← inferType proof))
          let claimKernel ← addTheorem (ns ++ `refines_static_closed) statement
            (← mkLambdaFVars binders proof) (Once.refinesStaticDoc ns f c names)
          return { heartbeats := kernel.heartbeats + claimKernel.heartbeats,
                   milliseconds := kernel.milliseconds + claimKernel.milliseconds }
  tryCatchRuntimeEx attempt fun e => do
    setEnv env
    trace[CertiLean.kernel] "no {ns ++ `refines_static_closed}: {e.toMessageData}"
    return {}

end CertiLean.Tactic.Certify
