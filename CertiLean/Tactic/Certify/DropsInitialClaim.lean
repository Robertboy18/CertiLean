/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.SourceBig
public meta import CertiLean.Contract.SourceBig

public import CertiLean.EndToEnd.Closing.Counted.ContractReached
public import CertiLean.EndToEnd.Closing.Counted.StaticReached
public import CertiLean.EndToEnd.Rows.DropsInitial
public import CertiLean.Tactic.Certify.Counted.InitialClaim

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
  the empty source heap restricts no argument: a claim by compiler IR → C refinement with no premise;
* otherwise: `f.certified.refines`, the claim from every such caller. At the empty source heap an
  object argument is no big number, so the route has no claim from the initial memory for it.
  When the claim is a counted contract claim (its head is in `reachedHeads`) or a claim of a
  module with checked drops, with projected parameter fields or with reads of the `Array` table
  (its head is in `unfoldedForms`), `addReached` adds `f.certified.refines_reached` beside it:
  `EndToEnd.CountedReachedRuns`, the run from every memory reached from the initial memory by
  emitted closure placements and constructor objects, where the memory invariant is derived under
  that restriction of the construction histories (for the module claims under their premise on
  the arguments, with none when the claim is one of the releases of owned objects of any kind
  (`releasedHeads`) or the body drops and passes to a call of the module no parameter,
  and with `Runtime.SourceReps` at the source types of the parameters when it drops or passes
  parameters of source type `Nat` or `Int` or unboxed scalars only (`premiseForms`); the source
  type of a parameter is its type at run time,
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

public meta section

namespace CertiLean.Tactic.Certify.DropsInitialClaim

open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.Runtime (SourceType)
open CertiLean.CompCert.V318.Concrete.Runtime (bigArgumentsTyped bigArgumentsTypedAt)

/-- The objects of a heap under `ReleasedObjects`, in the words of the documentation of the claims
and of the reports: those whose count is a number (`RefCount.count?`), so none with a stuck count.
The heap may hold objects of every kind and count, so the text also says of which runs a claim with
this premise says nothing. -/
def releasedKindsText : String :=
  "every object array, thunk and reference whose count is a number has its header and its children at \
    its block, an object array of fewer than 2^64 elements in a block of the size computed from its \
    capacity, and every closure whose count is a number has fewer than 2^16 fixed arguments; the \
    source model has no last release of a task, a promise or an event-loop handle, so the claim says \
    nothing about a run that makes one; the steps are those of the calling thread, and docs/TRUST.md \
    (Other threads) says why other threads can change a shared count between them"

/-- The strings, scalar arrays, files and locks of a heap under `PayloadHeaders`, in the same words: at
its block each has the header that its release reads (`SpecialHeader`), with the capacity word from
which the C computes the size that it frees, or the class whose finalizer the C calls. They are
those that are not persistent, also with a stuck count. The class is some plain class, not necessarily
the one of the source object (`RefCountRuntimeLayer.SizedBlock`). -/
def scalarHeadersText : String :=
  "every string and scalar array that is not persistent has its header at its block, its capacity can \
    be read, and the block has the size computed from it; every file or lock that is not persistent has \
    its header and the word of a plain class at its block"

/-- A heap under `ReleasedTie`, in the same words. -/
def releasedTieText : String :=
  s!"{scalarHeadersText}; {releasedKindsText}"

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

/-- The claims of the contract route with releases of owned objects of any kind, all forms of
`ReleasedModuleCallRefinesOver`, so that `CountedReachedRuns.of_released` takes their proofs. -/
def releasedHeads : List Name :=
  [``ReleasedModuleCallRefinesOver, ``ReleasedModuleCallRefines, ``HeaderReleasedModuleCallRefines]

/-- The module claims of `addReached` by the arguments of their unfolded statement: the heads of
the claims, the definition they unfold to with its number of arguments, the theorem that gives
`CountedReachedRuns` from those arguments and the proof of the claim, and the kind of module. -/
def unfoldedForms : List (List Name × Name × Nat × Name × String) :=
  [(dropsHeads, ``CountedDropsModuleCallRefinesAtPrims, 9, ``CountedReachedRuns.of_drops,
      "a module with checked drops"),
    (fieldsHeads, ``ContractModuleCallRefinesOn, 9, ``CountedReachedRuns.of_fields,
      "a module with checked drops and projected parameter fields"),
    (arrayHeads, ``CountedContractArrayModuleCallRefinesOver, 8, ``CountedReachedRuns.of_array,
      "a module with checked drops and reads of the `Array` table"),
    (releasedHeads, ``ReleasedModuleCallRefinesOver, 8, ``CountedReachedRuns.of_released,
      "a module with releases of owned objects of any kind")]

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

/-- The premises on the arguments that values of the source types of the parameters meet: the head
of the premise with its number of arguments (the last one the name of the function), the test of the
source types that the kernel evaluates, at the arguments of the premise and the types, the theorem
that gives the premise from the test, and what the body does with the parameters that the test
reads. -/
private def premiseForms : List (Name × Nat × Name × Name × String) :=
  open CertiLean.CompCert.V318.Concrete.Runtime in
  [(``countedBigArguments, 2, ``bigArgumentsTyped, ``countedBigArguments_of_sourceReps,
      "drops and passes to a call of the module"),
    (``countedBigArgumentsAt, 3, ``bigArgumentsTypedAt, ``countedBigArgumentsAt_of_sourceReps,
      "drops and passes at a marked index of a call of the module"),
    (``deepSetsArguments, 3, ``deepArgumentsTyped, ``deepSetsArguments_of_sourceReps,
      "drops, projects or passes in its lists of locals and depths")]

/-- When `reachedType`, the claim that `value` proves, is `CountedReachedRuns` or, under leading
binders, `CountedStaticReachedRuns`, with a premise of `premiseForms` on its arguments that is free
of those binders: the claim with a weaker premise, its proof, the source types of that premise
(`none` for no premise) and the form. The kernel evaluates (`Kernel.whnf`) the test of the form
first at no source type: when it is `true`, the claim has no premise on the arguments (`of_reps` and
`of_repsNil` of the claim). Otherwise, when the name of the premise evaluates to (`Expr.name?`, else
`reduceEval`) a declaration whose impure parameters have source types `types` (`sourceTypes?`, at
least one not `other`) at which the test is `true`, the premise is `Runtime.SourceReps types` (each
argument at a parameter of source type `Nat` or `Int` represents a number of that type, each at an
unboxed scalar parameter is a scalar value), by `of_reps`. Otherwise `none`. -/
def argumentPremise? (value reachedType : Expr) :
    MetaM (Option (Expr × Expr × Option (List SourceType) × Name × String)) :=
  forallTelescope reachedType fun binders body => do
    let body := body.consumeMData
    let some (ofReps, ofNil) :=
        if body.isAppOfArity ``CountedReachedRuns 9 then
          some (``CountedReachedRuns.of_reps, ``CountedReachedRuns.of_repsNil)
        else if body.isAppOfArity ``CountedStaticReachedRuns 10 then
          some (``CountedStaticReachedRuns.of_reps, ``CountedStaticReachedRuns.of_repsNil)
        else none
      | return none
    let pre := body.appArg!.consumeMData
    let some (_, _, test, implies, uses) :=
        premiseForms.find? fun (head, arity, _) => pre.isAppOfArity head arity
      | return none
    if pre.hasFVar then return none
    let holds (typesE : Expr) : MetaM Bool := do
      let check := mkAppN (mkConst test) (pre.getAppArgs.push typesE)
      return match Kernel.whnf (← getEnv) {} check with
        | .ok (.const ``Bool.true _) => true
        | _ => false
    -- The claim at the source types `typesE`, at which the test holds.
    let proved (typesE : Expr) (types? : Option (List SourceType)) := do
      let implication ← withLocalDeclD `values (mkApp (mkConst ``List [.zero])
          (mkConst ``CertiLean.Runtime.Value)) fun values =>
        withLocalDeclD `state (mkConst ``CertiLean.Runtime.State) fun state => do
          mkLambdaFVars #[values, state] (← mkAppOptM implies
            (pre.getAppArgs.map some ++ #[some typesE, some (← mkEqRefl (mkConst ``Bool.true)),
              some values, some state]))
      let atTypes ← mkAppM ofReps #[value.beta binders, implication]
      let result ← mkLambdaFVars binders
        (← if types?.isNone then mkAppM ofNil #[atTypes] else pure atTypes)
      return some (result, ← instantiateMVars (← inferType result), types?, implies, uses)
    let noTypes ← sourceTypesExpr []
    if ← holds noTypes then return ← proved noTypes none
    let nameE := pre.appArg!.consumeMData
    let some f ← match nameE.name? with
        | some f => pure (some f)
        -- No record: the error says that the expression is no literal name.
        | none => try pure (some (← reduceEval (α := Name) nameE)) catch _ => pure none
      | return none
    let params? ← match ← Compiler.LCNF.getLocalImpureDecl? f with
      | some declaration => pure (some declaration.params)
      | none => pure ((← Compiler.LCNF.getImpureSignature? f).map (·.params))
    let some params := params? | return none
    let some types ← sourceTypes? f params | return none
    unless types.any (· != .other) do return none
    let typesE ← sourceTypesExpr types
    unless ← holds typesE do return none
    proved typesE (some types)

/-- When the head of the claim `type` of the theorem `refinesName` is in `reachedHeads`:
`reachedName` (`f.certified.refines_reached`), `CountedReachedRuns` at the
runtime map `runtime` that unification finds, by `CountedReachedRuns.of_contract` at `refinesName`;
when it is among the heads of `unfoldedForms`: `reachedName`, `CountedReachedRuns` at the
runtime map of the ghost and the premise of the claim on its arguments, by the theorem of the form
at the arguments of the unfolded claim and `refinesName`, or with no premise on the arguments when
the body drops and passes no parameter, or under the premise that the arguments represent
numbers of the source types `Nat` and `Int` of the parameters, and scalar values at its unboxed
scalar parameters, when the body drops or passes only parameters of those types
(`argumentPremise?`); when the head of the claim under its
leading binders is among the heads of `staticForms`: `reachedName`,
`CountedStaticReachedRuns` under the same binders, by the theorem of the form at the arguments of
the unfolded claim and `refinesName` at the binders. Its name with the kernel's heartbeats;
nothing for any other claim, for one of these heads that does not unfold to its form
(`noteOtherForm`), or when the instantiation fails (then the function keeps its other claims). The addition itself is not caught: a name collision (a constant of that name, which
`certificateSuffixes` reserves) or a rejection by the kernel fails the certification. -/
def addReached (hooks : Module.Hooks) (refinesName reachedName : Name) (type : Expr) :
    TermElabM (Array (Name × Nat)) := do
  let head? := type.consumeMData.getForallBody.consumeMData.getAppFn.constName?
  let find (forms : List (List Name × Name × Nat × Name × String)) :=
    forms.find? fun (heads, _) => head?.any heads.contains
  let form? := ((find staticForms).map (true, ·)).orElse fun _ =>
    if type.consumeMData.isForall then none else (find unfoldedForms).map (false, ·)
  -- The corollary and its statement, or `none` when the claim has no form here or the
  -- instantiation fails.
  let elaborated? : Option (Expr × Expr × String) ← do
    if let some (static, _, form, arity, reached, kind) := form? then
      attemptOr
        (do
          let some value ← forallTelescope type fun binders body => do
              let some arguments ← unfoldedArguments? form arity body
                | noteOtherForm reachedName (toString refinesName) body
                  return none
              return some (← mkLambdaFVars binders (mkAppN (mkConst reached)
                (arguments.push (mkAppN (mkConst refinesName) binders))))
            | return none
          let reachedType ← instantiateMVars (← inferType value)
          let short := reached.replacePrefix `CertiLean .anonymous
          let premise? ← argumentPremise? value reachedType
          let premise := match premise? with
            | some (_, _, none, implies, uses) =>
                s!"no premise on its arguments: the body {uses} no parameter \
                  (`{implies.replacePrefix `CertiLean.CompCert.V318.Concrete.Runtime .anonymous}` \
                  at no source type, its test evaluated by the kernel)"
            | some (_, _, some types, implies, uses) =>
                s!"the premise `Runtime.SourceReps {sourceTypesText types}` on its arguments: \
                  each argument at a parameter of source type `Nat` or `Int` represents a number \
                  of that type and each at an unboxed scalar parameter is a scalar value, and the \
                  parameters that the body {uses} have those types only \
                  (`{implies.replacePrefix `CertiLean.CompCert.V318.Concrete.Runtime .anonymous}`, \
                  its test evaluated by the kernel)"
            | none => if reached == ``CountedReachedRuns.of_released then
                "no premise on its arguments (the reached heaps hold only constructor objects and \
                  closures)" else "the premise of the claim on its arguments"
          -- the premises of the claim at any other memory: the read tie of the `Array` claims
          -- too, which `CountedReachedRuns.of_array` derives at the reached memories only
          let others := if reached == ``CountedReachedRuns.of_array then
              "`CountsReady 0` and the read tie `ArrayCall.ReadTie` (with the string and thunk \
                ties when `ArrayCall.StringsDefined program`) at the entry"
            else if reached == ``CountedReachedRuns.of_released then
              s!"`CountsReady 0`, the tie `ReleasedTie` at the entry ({releasedTieText}) and, at \
                `arrays = true`, the read tie `ArrayCall.ReadTie`"
            else "`CountsReady 0` at the entry"
          let (value, reachedType) :=
            (premise?.map fun (value, reachedType, _) => (value, reachedType)).getD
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
        fun error => do
          claimFails reachedName error
          return none
    else if type.getAppFn.constName?.any reachedHeads.contains then
      -- A contract head alone gives no arguments for the reached claim.
      unless type.isApp do
        noteOtherForm reachedName (toString refinesName) type
        return #[]
      attemptOr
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
        fun error => do
          claimFails reachedName error
          return none
    else pure none
  let some (value, reachedType, doc) := elaborated? | return #[]
  if (← getEnv).contains reachedName then
    throwError "{reachedName} exists already; certify adds it as the claim {refinesName} from the \
      reached memories"
  let heartbeats ← hooks.addTheorem reachedName reachedType value doc
  let claims := #[(reachedName, heartbeats)]
  unless type.getAppFn.constName?.any reachedHeads.contains do return claims
  let inputE := mkConst (refinesName.modifyBase Name.getPrefix ++ `input)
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
`counted`. Otherwise `refines` is the claim `type`, beside `addReached`'s claim `reachedName?` when
it is given: with none another claim of `f` gives the claim at the reached memories. The names of
the theorems with the kernel's heartbeats of each. -/
def add (hooks : Module.Hooks) (refinesName : Name) (reachedName? : Option Name) (scalar : Bool)
    (inputE declarationE type proof : Expr) (doc : String) : TermElabM (Array (Name × Nat)) := do
  let initialHead? :=
    if scalar then type.getAppFn.constName?.bind (List.lookup · initialHeads) else none
  let some initialHead := initialHead?
    | do
        let refines ← hooks.addTheorem refinesName type proof doc
        let some reachedName := reachedName? | return #[(refinesName, refines)]
        return #[(refinesName, refines)] ++ (← addReached hooks refinesName reachedName type)
  let some atPrims ← unfoldedArguments? ``CountedDropsModuleCallRefinesAtPrims 9 type
    | throwError "drops: unexpected claim {type}"
  let countedName := refinesName.modifyBase Name.getPrefix ++ `counted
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
      heap restricts no argument: compiler IR → C refinement with no premise."
  return #[(countedName, counted), (refinesName, refines)]

end CertiLean.Tactic.Certify.DropsInitialClaim
