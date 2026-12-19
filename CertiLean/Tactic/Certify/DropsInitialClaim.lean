/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.CountedContractReached
import CertiLean.EndToEnd.Closing.CountedStaticReached
import CertiLean.Tactic.Certify.CountedInitialClaim
import CertiLean.Tactic.Header.DropsInitial

/-!
# The claims of the contract route with drops from the initial memory

The contract route of a module with count steps and drops (`Tactic.Certify.ContractModule`) proves
one of the claims `EndToEnd.CountedDropsModuleCallRefines`,
`HeaderCountedDropsModuleCallRefines`, `Closing.Input.CountedDropsNatArithModuleCallRefines`,
`HeaderCountedDropsNatArithModuleCallRefines`, `Closing.Input.CountedDropsNatCallModuleCallRefines`,
`Closing.Input.CountedDropsNatIntArithModuleCallRefines` and
`Closing.Input.CountedDropsNatCallIntArithModuleCallRefines`, all forms of `CountedDropsModuleCallRefinesAtPrims`, from every caller whose memory is
`CountsReady` and tied to the ghost of the entry, on arguments that are big numbers where the
body needs them. `add` adds, for a function of the route:

* when every parameter has a scalar type (`EndToEnd.scalarParameters`): `f.certified.counted`, the
  claim from every such caller, and `f.certified.refines`, the claim from the initial memory of the
  program and the empty source heap with the fact that the parameters are scalars
  (`EndToEnd.ScalarEntry` of the form of the claim in `initialHeads`, by
  `CountedDropsModuleCallRefinesAtPrims.initialRuns` at the world
  `Closing.Input.emptyInitialWorld` of the input). Every argument of such an entry is a scalar, so
  the empty source heap restricts no argument: a claim at level 1 with no premise;
* otherwise: `f.certified.refines`, the claim from every such caller. At the empty source heap an
  object argument is no big number, so the route has no claim from the initial memory for it.
  When the claim is a counted contract claim (its head is in `reachedHeads`) or a claim of a
  module with checked drops, with projected parameter fields or with reads of the `Array` table
  (its head is in `unfoldedForms`), `addReached` adds `f.certified.refines_reached` beside it:
  `EndToEnd.CountedReachedRuns`, the run from every memory reached from the initial memory by
  emitted closure placements and constructor objects, where the memory invariant is derived under
  that restriction of the construction histories (for the module claims under their premise on
  the arguments, with none when the body drops and passes to a call of the module no parameter,
  `EndToEnd.bigArgumentsFree`, and with `Runtime.SourceReps` at the source types of the
  parameters when it drops or passes parameters of source type `Nat` or `Int` or unboxed scalars
  only, `bigArgumentsTyped`; the source type of a parameter is its type at run time,
  `sourceTypes?`). The single-function contract route of `Tactic.Certify.Verdict`
  adds it the same way. When the claim is one of a module with checked drops and reads of a table of
  statics or once cells, or one of the shaped members of a module with once reads (its head, under
  the binders of the stored values, is in `staticForms`),
  `f.certified.refines_reached` is `EndToEnd.CountedStaticReachedRuns` under the same binders: the
  run from every memory reached from an initial world with statics by emitted closure placements,
  constructor objects and stores into the reserved blocks, under the caller premise of the claim
  and the same premises on the arguments, for a claim of a marking at the locals that a body drops
  or passes at a marked index (`bigArgumentsTypedAt`).
-/

namespace CertiLean.Tactic.Certify.DropsInitialClaim

open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.Runtime (SourceType)
open CertiLean.CompCert.V318.Concrete.Runtime (bigArgumentsTyped bigArgumentsTypedAt)

/-- The claims of the contract route with count steps and drops, each with its form from the
initial memory and the empty source heap (`CountedDropsModuleInitialRunsAtPrims` at the same
arguments). The claims of the Nat and the `Int` arithmetic together are declared in a module this
one does not import. -/
def initialHeads : List (Name × Name) :=
  [(``CountedDropsModuleCallRefines, ``CountedDropsModuleInitialRuns),
    (``HeaderCountedDropsModuleCallRefines, ``HeaderCountedDropsModuleInitialRuns),
    (``Closing.Input.CountedDropsNatArithModuleCallRefines,
      ``CountedDropsNatArithModuleInitialRuns),
    (``HeaderCountedDropsNatArithModuleCallRefines, ``HeaderCountedDropsNatArithModuleInitialRuns),
    (``Closing.Input.CountedDropsNatCallModuleCallRefines, ``CountedDropsNatCallModuleInitialRuns),
    (`CertiLean.EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines,
      `CertiLean.EndToEnd.CountedDropsNatIntArithModuleInitialRuns),
    (`CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines,
      `CertiLean.EndToEnd.CountedDropsNatCallIntArithModuleInitialRuns)]

/-- The counted contract claims, each a `ClightCallRunAt` under
`WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)` for every entry world and entry
heap, so that `CountedReachedRuns.of_contract` takes their proofs. The claims of the Int
arithmetic and of `Nat` absolute values are declared in modules this one does not import. -/
def reachedHeads : List Name :=
  [``CountedContractCallRefines, ``CountedNatArithCallRefines,
    `CertiLean.EndToEnd.CountedIntArithCallRefines,
    `CertiLean.EndToEnd.CountedNatAbsCallRefines, ``CountedContractModuleCallRefines,
    ``CountedContractModuleCallRefinesOver, ``HeaderCountedContractModuleCallRefines,
    ``CountedNatArithModuleCallRefines, ``HeaderCountedNatArithModuleCallRefines]

/-- The claims of the contract route with count steps and drops whose statements unfold to
`CountedDropsModuleCallRefinesAtPrims` (through `CountedDropsContractModuleCallRefinesOver`), so
that `CountedReachedRuns.of_drops` takes their proofs. The claims of the Int arithmetic (alone and
with the Nat arithmetic) are declared in modules this one does not import. -/
def dropsHeads : List Name :=
  [``CountedDropsContractModuleCallRefinesOver, ``CountedDropsModuleCallRefines,
    ``HeaderCountedDropsModuleCallRefines, ``Closing.Input.CountedDropsNatArithModuleCallRefines,
    ``HeaderCountedDropsNatArithModuleCallRefines,
    `CertiLean.EndToEnd.Closing.Input.CountedDropsNatAbsCallRefines,
    ``Closing.Input.CountedDropsNatCallModuleCallRefines,
    `CertiLean.EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines,
    `CertiLean.EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines,
    `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines]

/-- The claims of the contract route with drops and projected parameter fields whose statements
unfold to `ContractModuleCallRefinesOn` (through `DeepSetsContractModuleCallRefinesOver`), so that
`CountedReachedRuns.of_fields` takes their proofs. The claims of the Nat arithmetic are declared in
a module this one does not import. -/
def fieldsHeads : List Name :=
  [``DeepSetsContractModuleCallRefinesOver, ``DeepSetsModuleCallRefines,
    ``HeaderDeepSetsModuleCallRefines, `CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines,
    `CertiLean.EndToEnd.HeaderDeepSetsNatArithModuleCallRefines]

/-- The claims of the contract route with drops and reads of the `Array` table, all forms of
`CountedContractArrayModuleCallRefinesOver`, so that `CountedReachedRuns.of_array` takes their
proofs. -/
def arrayHeads : List Name :=
  [``CountedContractArrayModuleCallRefinesOver, ``CountedContractArrayModuleCallRefines,
    ``HeaderCountedContractArrayModuleCallRefines]

/-- The module claims of `addReached` by the arguments of their unfolded statement: the heads of
the claims, the definition they unfold to with its number of arguments, the theorem that gives
`CountedReachedRuns` from those arguments and the proof of the claim, and the kind of module. -/
def unfoldedForms : List (List Name × Name × Nat × Name × String) :=
  [(dropsHeads, ``CountedDropsModuleCallRefinesAtPrims, 9, ``CountedReachedRuns.of_drops,
      "a module with checked drops"),
    (fieldsHeads, ``ContractModuleCallRefinesOn, 9, ``CountedReachedRuns.of_fields,
      "a module with checked drops and projected parameter fields"),
    (arrayHeads, ``CountedContractArrayModuleCallRefinesOver, 7, ``CountedReachedRuns.of_array,
      "a module with checked drops and reads of the `Array` table")]

/-- The claims of the contract route with checked drops and reads of a table of statics or once
cells whose statements unfold to `CountedDropsWarmModuleCallRefinesAtPrims`, so that
`CountedStaticReachedRuns.of_dropsAt` takes their proofs. The claims of the arithmetic forms are
declared in modules this one does not import. -/
def tablesHeads : List Name :=
  [``CountedDropsTablesModuleCallRefines,
    `CertiLean.EndToEnd.CountedDropsNatArithTablesModuleCallRefines,
    `CertiLean.EndToEnd.CountedDropsIntArithTablesModuleCallRefines,
    `CertiLean.EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines,
    `CertiLean.EndToEnd.CountedDropsNatAbsTablesModuleCallRefines,
    `CertiLean.EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines,
    `CertiLean.EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines]

/-- The claims of the contract route with checked drops at a marking of the call positions and
reads of a table of statics or once cells, whose statements unfold to
`CountedDropsWarmModuleCallRefinesOn` at `countedBigArgumentsAt P marks`, so that
`CountedStaticReachedRuns.of_drops` takes their proofs. They are declared in a module this one
does not import. -/
def markedHeads : List Name :=
  [`CertiLean.EndToEnd.CountedMarkedNatAbsTables,
    `CertiLean.EndToEnd.CountedMarkedIntArithTablesModuleCallRefines,
    `CertiLean.EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines]

/-- The module claims of `addReached` from the memories reached from an initial world with
statics, in the form of `unfoldedForms`: the heads of the claims, the definition they unfold to
with its number of arguments, the theorem that gives `CountedStaticReachedRuns` from those
arguments and the proof of the claim, and the kind of module. -/
def staticForms : List (List Name × Name × Nat × Name × String) :=
  [(tablesHeads, ``CountedDropsWarmModuleCallRefinesAtPrims, 10,
      ``CountedStaticReachedRuns.of_dropsAt,
      "a module with checked drops and reads of a table of statics or once cells"),
    (markedHeads, ``CountedDropsWarmModuleCallRefinesOn, 11, ``CountedStaticReachedRuns.of_drops,
      "a module with checked drops at marked call positions and reads of a table of statics or \
        once cells"),
    ([``HeaderContractOnceShapedModuleCallRefines], ``ContractOnceShapedModuleCallRefinesOver, 9,
      ``ContractOnceShapedModuleCallRefinesOver.staticReachedRuns,
      "a module with once reads at its members with shaped parameters")]

/-- The arguments of the definition `form` of `arity` arguments of the claim `type`: at most two
unfoldings; `none` when `type` does not unfold to it. -/
def unfoldedArguments? (form : Name) (arity : Nat) (type : Expr) : MetaM (Option (Array Expr)) := do
  let mut unfolded := type
  for _ in [0:2] do
    unless unfolded.isAppOf form do
      let some next ← unfoldDefinition? unfolded | return none
      unfolded := next
  return if unfolded.isAppOfArity form arity then some unfolded.getAppArgs else none

/-- The types of the compiled code that it passes unboxed, as scalar values. -/
def scalarTypes : List Name := [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Float, ``Float32]

/-- The source types of the impure parameters `params` of the declaration `f`, position by
position (`Runtime.SourceType`): `scalar` at a parameter whose impure type is one of `scalarTypes`;
elsewhere `Nat`, `Int` or another type, from its declaration of the compiler's mono phase
(`getMonoDecl?`, at the same positions, which `toImpure` keeps) when that has as many parameters,
else from its type in the environment when that has one binder per parameter. The mono phase types
a parameter by its runtime value: a parameter of type `Fin n`, of a subtype of `Nat` or `Int`, or of
a structure whose one field of runtime relevance is a `Nat` or an `Int` has the type of that field
there, so its argument is a number of that type; a declaration that the compiler adds has a mono
declaration and none in the environment. `none` when neither has as many parameters. -/
def sourceTypes? (f : Name) (params : Array (Compiler.LCNF.Param .impure)) :
    MetaM (Option (List SourceType)) := do
  let classify (type : Expr) : SourceType :=
    if type.isConstOf ``Nat then .nat else if type.isConstOf ``Int then .int else .other
  let unboxed (types : List SourceType) : List SourceType :=
    (params.toList.zip types).map fun (param, type) =>
      if scalarTypes.any param.type.isConstOf then .scalar else type
  if let some mono ← Compiler.LCNF.getMonoDecl? f then
    if mono.params.size == params.size then
      return some (unboxed (mono.params.toList.map (classify ·.type)))
  let some info := (← getEnv).find? f | return none
  forallTelescope info.type fun xs _ => do
    if xs.size != params.size then return none
    return some (unboxed (← xs.toList.mapM fun x => return classify (← inferType x)))

/-- The list `types` of source types as text, `[.other, .nat]` style. -/
def sourceTypesText (types : List SourceType) : String :=
  "[" ++ ", ".intercalate (types.map fun
    | .nat => ".nat"
    | .int => ".int"
    | .other => ".other"
    | .scalar => ".scalar") ++ "]"

/-- The term of the list `types` of source types. -/
def sourceTypesExpr (types : List SourceType) : MetaM Expr :=
  mkListLit (mkConst ``SourceType) (types.map fun
    | .nat => mkConst ``SourceType.nat
    | .int => mkConst ``SourceType.int
    | .other => mkConst ``SourceType.other
    | .scalar => mkConst ``SourceType.scalar)

/-- When `reachedType`, the claim that `value` proves, is `CountedReachedRuns` or, under leading
binders, `CountedStaticReachedRuns`, with the premise `countedBigArguments P name` on its arguments
at a `P` and `name` free of those binders: when the kernel evaluates `bigArgumentsFree P name` to
`true` (`Kernel.whnf`), the claim with no premise on the arguments and its proof,
`CountedReachedRuns.of_free` or `CountedStaticReachedRuns.of_free` at `value` and that evaluation,
with `none`; otherwise, when `name` evaluates to (`Expr.name?`, else `reduceEval`) a declaration
whose impure parameters have source types `types` (`sourceTypes?`, at least one not `other`) and
the kernel evaluates `bigArgumentsTyped P name types` to `true`, the claim under the premise
`Runtime.SourceReps types` on the arguments (each argument at a parameter of source type `Nat` or
`Int` represents a number of that type, each at an unboxed scalar parameter is a scalar value) and
its proof, `CountedReachedRuns.of_sourceReps` or
`CountedStaticReachedRuns.of_sourceReps`, with `some types`; otherwise `none`. The same for a
`CountedStaticReachedRuns` with the premise `countedBigArgumentsAt P marks name` of a marking, by
`bigArgumentsTypedAt P marks name` at no source type (`CountedStaticReachedRuns.of_freeAt`) and at
`types` (`CountedStaticReachedRuns.of_sourceRepsAt`); the last component tells this marked case. -/
def argumentPremise? (value reachedType : Expr) :
    MetaM (Option (Expr × Expr × Option (List SourceType) × Bool)) :=
  forallTelescope reachedType fun binders body => do
    let body := body.consumeMData
    let some (ofFree, ofSourceReps) :=
        if body.isAppOfArity ``CountedReachedRuns 9 then
          some (``CountedReachedRuns.of_free, ``CountedReachedRuns.of_sourceReps)
        else if body.isAppOfArity ``CountedStaticReachedRuns 10 then
          some (``CountedStaticReachedRuns.of_free, ``CountedStaticReachedRuns.of_sourceReps)
        else none
      | return none
    let arguments := body.getAppArgs
    let pre := arguments.back!.consumeMData
    let marked := body.isAppOf ``CountedStaticReachedRuns &&
      pre.isAppOfArity ``CertiLean.CompCert.V318.Concrete.Runtime.countedBigArgumentsAt 3
    unless (pre.isAppOfArity ``CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments 2 ||
        marked) && !pre.hasFVar do
      return none
    let (ofFree, ofSourceReps, typedCheck) := if marked then
        (``CountedStaticReachedRuns.of_freeAt, ``CountedStaticReachedRuns.of_sourceRepsAt,
          ``bigArgumentsTypedAt)
      else (ofFree, ofSourceReps, ``bigArgumentsTyped)
    let evaluates (check : Expr) : MetaM Bool := do
      return match Kernel.whnf (← getEnv) {} check with
        | .ok (.const ``Bool.true _) => true
        | _ => false
    let proved (theoremName : Name) (extra : Array Expr) (types? : Option (List SourceType)) := do
      let premiseValue ← mkLambdaFVars binders (mkAppN (mkConst theoremName)
        (arguments.pop ++ pre.getAppArgs ++ extra ++
          #[value.beta binders, ← mkEqRefl (mkConst ``Bool.true)]))
      return some (premiseValue, ← instantiateMVars (← inferType premiseValue), types?, marked)
    let freeCheck ← if marked then
        pure (mkAppN (mkConst typedCheck) (pre.getAppArgs.push (← sourceTypesExpr [])))
      else pure (mkAppN (mkConst ``bigArgumentsFree) pre.getAppArgs)
    if ← evaluates freeCheck then
      return ← proved ofFree #[] none
    let nameE := pre.getAppArgs.back!.consumeMData
    let some f ← match nameE.name? with
        | some f => pure (some f)
        | none => try pure (some (← reduceEval (α := Name) nameE)) catch _ => pure none
      | return none
    let params? ← match ← Compiler.LCNF.getLocalImpureDecl? f with
      | some declaration => pure (some declaration.params)
      | none => pure ((← Compiler.LCNF.getImpureSignature? f).map (·.params))
    let some params := params? | return none
    let some types ← sourceTypes? f params | return none
    unless types.any (· != .other) do return none
    let typesE ← sourceTypesExpr types
    unless ← evaluates (mkAppN (mkConst typedCheck) (pre.getAppArgs.push typesE)) do
      return none
    proved ofSourceReps #[typesE] (some types)

/-- When the head of the claim `type` of the theorem `refinesName` is in `reachedHeads`:
`refinesName_reached` (named after `refinesName`, `Name.appendAfter`), `CountedReachedRuns` at the
runtime map `runtime` that unification finds, by `CountedReachedRuns.of_contract` at `refinesName`;
when it is among the heads of `unfoldedForms`: `refinesName_reached`, `CountedReachedRuns` at the
runtime map of the ghost and the premise of the claim on its arguments, by the theorem of the form
at the arguments of the unfolded claim and `refinesName`, or with no premise on the arguments when
the body drops and passes no parameter, or under the premise that the arguments represent
numbers of the source types `Nat` and `Int` of the parameters, and scalar values at its unboxed
scalar parameters, when the body drops or passes only parameters of those types
(`argumentPremise?`); when the head of the claim under its
leading binders is among the heads of `staticForms`: `refinesName_reached`,
`CountedStaticReachedRuns` under the same binders, by the theorem of the form at the arguments of
the unfolded claim and `refinesName` at the binders. Its name with the kernel's heartbeats;
nothing for any other claim, or when the instantiation fails (then the function keeps its other
claims). The addition itself is not caught: a name collision (a constant of that name, which
`certificateSuffixes` reserves) or a rejection by the kernel fails the certification. -/
def addReached (hooks : Module.Hooks) (refinesName : Name) (type : Expr) :
    TermElabM (Array (Name × Nat)) := do
  let reachedName := refinesName.appendAfter "_reached"
  let head? := type.consumeMData.getForallBody.consumeMData.getAppFn.constName?
  let find (forms : List (List Name × Name × Nat × Name × String)) :=
    forms.find? fun (heads, _) => head?.any heads.contains
  let form? := ((find staticForms).map (true, ·)).orElse fun _ =>
    if type.consumeMData.isForall then none else (find unfoldedForms).map (false, ·)
  -- The corollary and its statement, or `none` when the claim has no form here or the
  -- instantiation fails.
  let elaborated? : Option (Expr × Expr × String) ← do
    if let some (static, _, form, arity, reached, kind) := form? then
      tryCatchRuntimeEx
        (do
          let some value ← forallTelescope type fun binders body => do
              let some arguments ← unfoldedArguments? form arity body | return none
              return some (← mkLambdaFVars binders (mkAppN (mkConst reached)
                (arguments.push (mkAppN (mkConst refinesName) binders))))
            | return none
          let reachedType ← instantiateMVars (← inferType value)
          let short := reached.replacePrefix `CertiLean .anonymous
          let premise? ← argumentPremise? value reachedType
          let form := if static then "CountedStaticReachedRuns" else "CountedReachedRuns"
          let premise := match premise? with
            | some (_, _, none, false) =>
                s!"no premise on its arguments: the body drops and passes to a call of the \
                  module no parameter (`EndToEnd.bigArgumentsFree` evaluated by the kernel, \
                  `EndToEnd.{form}.of_free`)"
            | some (_, _, none, true) =>
                "no premise on its arguments: the body drops and passes at a marked index of a \
                  call of the module no parameter (`bigArgumentsTypedAt` at no source type \
                  evaluated by the kernel, `EndToEnd.CountedStaticReachedRuns.of_freeAt`)"
            | some (_, _, some types, true) =>
                s!"the premise `Runtime.SourceReps {sourceTypesText types}` on its arguments: \
                  each argument at a parameter of source type `Nat` or `Int` represents a number \
                  of that type and each at an unboxed scalar parameter is a scalar value, and the \
                  body drops and passes at a marked index of a call of the module parameters of \
                  those types only (`bigArgumentsTypedAt` evaluated by the kernel, \
                  `EndToEnd.CountedStaticReachedRuns.of_sourceRepsAt`)"
            | some (_, _, some types, false) =>
                s!"the premise `Runtime.SourceReps {sourceTypesText types}` on its arguments: \
                  each argument at a parameter of source type `Nat` or `Int` represents a number \
                  of that type and each at an unboxed scalar parameter is a scalar value, and the \
                  body drops and passes to a call of the module parameters \
                  of those types only (`bigArgumentsTyped` evaluated by the kernel, \
                  `EndToEnd.{form}.of_sourceReps`)"
            | none => "the premise of the claim on its arguments"
          -- the premises of the claim at any other memory: the read tie of the `Array` claims
          -- too, which `CountedReachedRuns.of_array` derives at the reached memories only
          let others := if reached == ``CountedReachedRuns.of_array then
              "`CountsReady 0` and the read tie `ArrayCall.ReadTie` (with the string and thunk \
                ties when `ArrayCall.StringsDefined program`) at the entry"
            else "`CountsReady 0` at the entry"
          let (value, reachedType) :=
            (premise?.map fun (value, reachedType, _, _) => (value, reachedType)).getD
              (value, reachedType)
          if static then
            return some (value, reachedType,
              s!"The claim `{refinesName}` of {kind} holds from every memory reached from an \
                initial world with statics by emitted closure placements, constructor objects \
                and stores into the reserved blocks, at reserved blocks that are pointer blocks \
                of the statics or valid blocks of no object of the world \
                (`EndToEnd.CountedStaticReachedRuns`, by `{short}`): every such memory is \
                related to its source state at those blocks and has the counts \
                (`EndToEnd.ClosureStaticReached.ready`), and its source heap holds ground \
                strings, closures and constructor objects only, so the tie of the claim holds \
                there (`EndToEnd.ClosureStaticReached.mpzTied`): this run keeps only the caller \
                premise of the claim on the memory, and {premise}. From any other memory the \
                claim is `{refinesName}`, under {others}.")
          return some (value, reachedType,
            s!"The claim `{refinesName}` of {kind} holds from every memory reached from the \
              initial memory of the program by emitted closure placements and constructor \
              objects (`EndToEnd.CountedReachedRuns`, by \
              `{reached.replacePrefix `CertiLean .anonymous}`): every such memory is related to \
              its source state and has the counts (`EndToEnd.ClosureEntryReached.ready`), and \
              its source heap holds closures and constructor objects only, so the tie of the \
              claim holds there (`EndToEnd.ClosureEntryReached.mpzTied`, \
              `EndToEnd.ClosureEntryReached.routeTieAt`): the memory invariant is derived under \
              the restriction of the construction histories to those placements and objects, \
              with {premise}. The initial memory of the program is reached \
              (`EndToEnd.ClosureEntryReached.initial`). From any other memory the claim is \
              `{refinesName}`, under {others}."))
        fun _ => return none
    else if type.getAppFn.constName?.any reachedHeads.contains then
      tryCatchRuntimeEx
        (do
          let value ← mkAppM ``CountedReachedRuns.of_contract #[mkConst refinesName]
          let reachedType ← instantiateMVars (← inferType value)
          return some (value, reachedType,
            s!"The counted contract claim `{refinesName}` holds from every memory reached from \
              the initial memory of the program by emitted closure placements and constructor \
              objects (`EndToEnd.CountedReachedRuns`, by \
              `EndToEnd.CountedReachedRuns.of_contract`): every such memory is related to its \
              source state and has the counts (`EndToEnd.ClosureEntryReached.ready`), and the \
              ghost of the caller's world and heap is tied to it (`MpzGhost.withWord_mpzTied`): \
              the memory invariant is derived under the restriction of the construction \
              histories to those placements and objects, with no other premise at those \
              memories. The initial memory of the program is reached \
              (`EndToEnd.ClosureEntryReached.initial`). From any other memory the claim is \
              `{refinesName}`, under `CountsReady 0` at the entry."))
        fun _ => return none
    else pure none
  let some (value, reachedType, doc) := elaborated? | return #[]
  if (← getEnv).contains reachedName then
    throwError "{reachedName} exists already; certify adds it as the claim {refinesName} from the \
      reached memories"
  let heartbeats ← hooks.addTheorem reachedName reachedType value doc
  let claims := #[(reachedName, heartbeats)]
  unless type.getAppFn.constName?.any reachedHeads.contains do return claims
  let inputE := mkConst (refinesName.getPrefix ++ `input)
  let foundE := mkApp (mkConst ``Closing.Input.emptyInitialWorld) inputE
  return claims ++ (← Counted.addTrees hooks reachedName foundE ``CountedReachedRuns.allTreeRuns)

/-- The claims of the function whose refinement theorem is `refinesName` (`f.certified.refines`),
from the claim `type` of the contract route and its proof `proof`, documented by `doc`; `inputE`
is the input of the function, `declarationE` its declaration and `scalar` whether every parameter
has a scalar type (`scalarParameters`). When `scalar` holds and the head of `type` is in
`initialHeads`: `f.certified.counted` is the claim `type`, and `refines` is `ScalarEntry
declarationE` of the form of `type` from the initial memory and the empty source heap, by
`CountedDropsModuleCallRefinesAtPrims.initialRuns` at the arguments of the unfolded claim, the
kernel's evaluation of `scalarParameters`, `Closing.Input.emptyInitialWorld inputE` and
`counted`. Otherwise `refines` is the claim `type`, beside `addReached`'s claim. The names of
the theorems with the kernel's heartbeats of each. -/
def add (hooks : Module.Hooks) (refinesName : Name) (scalar : Bool)
    (inputE declarationE type proof : Expr) (doc : String) : TermElabM (Array (Name × Nat)) := do
  let initialHead? :=
    if scalar then type.getAppFn.constName?.bind (List.lookup · initialHeads) else none
  let some initialHead := initialHead?
    | do
        let refines ← hooks.addTheorem refinesName type proof doc
        return #[(refinesName, refines)] ++ (← addReached hooks refinesName type)
  let some atPrims ← unfoldedArguments? ``CountedDropsModuleCallRefinesAtPrims 9 type
    | throwError "drops: unexpected claim {type}"
  let countedName := refinesName.getPrefix ++ `counted
  let counted ← hooks.addTheorem countedName type proof doc
  let initialType := mkAppN (mkConst initialHead) type.getAppArgs
  let initialValue := mkAppN (mkConst ``CountedDropsModuleCallRefinesAtPrims.initialRuns)
    (atPrims ++ #[← mkEqRefl (mkConst ``Bool.true),
      mkApp (mkConst ``Closing.Input.emptyInitialWorld) inputE, mkConst countedName])
  let refines ← Counted.addScalarEntry hooks refinesName declarationE initialType initialValue
    s!"Every parameter of the declaration has a scalar type (`EndToEnd.ScalarEntry`, \
      `EndToEnd.scalarParameters` evaluated by the kernel), and the claim `{countedName}` holds \
      from the initial memory of the program and the empty source heap (`{initialHead}`, by \
      `CountedDropsModuleCallRefinesAtPrims.initialRuns` at the initial world with no statics of \
      the input). Every argument of the parameter types is then a scalar, so the empty source \
      heap restricts no argument: claim level 1 with no premise."
  return #[(countedName, counted), (refinesName, refines)]

end CertiLean.Tactic.Certify.DropsInitialClaim
