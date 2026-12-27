/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel
public import CertiLean.EndToEnd.Closing.Covered.LeafModule
public import CertiLean.Tactic.Certify.Bridge
public import CertiLean.Tactic.Certify.Covered.Route

/-!
# The claim of the leaf route of a recorded input, by a command

A body whose `let`s in front are projections (`oproj`) and full applications of the Nat operations
of `Calls.natArithNames` (`leafPrefix`), followed by a body without calls, is a body of the leaf
route: `Closing.Input.leafEntryRefines_selected` at `checkLeafBodyAt true` gives it the claim of
the covered route `CoveredEntryRefines` at the runtime `Closing.Input.headerLeafRuntime`, for all
programs. `leaf_refines% f` adds, for a function `f` whose input `f.certified.input` was recorded at
the inline-closure header with a line readiness `f.certified.ready`, the theorem
`f.certified.leaf_refines` (`claim`): at every entry heap the module of that one input has a counted
signature of `f` with its declaration, its Clight function and its cost at which
`CoveredEntryRefines` holds. Everything the proof needs is computed from the evaluation of the
recording `f.certified.record` under `Config.lp64InlineClosure`:

* the selection: the kinds of the Nat operations in front, in their order (`leafPrefix`), with the
  slice of each in the program (`Calls.natArithNode?`, `Calls.natArithSelection`; the kernel checks
  the lookups), in the theorem `f.certified.leaf_sliced`;
* the extern call table over `selectedFunctions selected`: one `CallTarget.ofLookup` per name
  called in front, at the LP64 identifier of its kind with the function `lp64Function kind`;
* the number of `let`s in front, the fuel `CoveredRoute.fuel` of the body and the budget and cost,
  the `CoveredRoute.budget` of the body after the `let`s and at least 1 (each extern `let` needs a
  positive budget), and the one kernel evaluation of `checkLeafBodyAt true` (`validate_rfl`).

When the kernel rejects a step the command adds nothing and fails with one error.
-/

public meta section

open Lean Meta Elab Command
open Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd CertiLean.EmitC
open CertiLean.Tactic.Header.NatArithRun

namespace CertiLean.Tactic.Certify.CoveredLeafRoute

/-- The `let`s in front of a body that `checkLeafBodyAt true` may take: the kinds of the Nat
operations of `Calls.natArithNames` that its full applications in front call, in the order of
their first call, with the name each kind is called by first, the number of the `let`s in front
(projections and those applications) and the body after them. -/
partial def leafPrefix : Code .impure → List (NatArithClight.Kind × Name) × Nat × Code .impure
  | code@(.let declaration next) =>
      let front : Option (Option (NatArithClight.Kind × Name)) := match declaration.value with
        | .oproj .. => some none
        | .fap _ arguments =>
            if arguments.isEmpty then none else (Calls.natArithCall? code).map some
        | _ => none
      match front with
      | some called =>
          let (kinds, steps, tail) := leafPrefix next
          let kinds := match called with
            | some (kind, name) => (kind, name) :: kinds.filter (·.1 != kind)
            | none => kinds
          (kinds, steps + 1, tail)
      | none => ([], 0, code)
  | code => ([], 0, code)

/-- Whether a body is one of the leaf route: at least one Nat operation in front (`leafPrefix`),
none of them `.mod`, and a body after them with only nodes of `checkCoveredBody` without calls
(`CoveredRoute.nodesTaken`). -/
def takes (code : Code .impure) : Bool :=
  let (kinds, _, tail) := leafPrefix code
  !kinds.isEmpty && kinds.all (·.1 != .mod) && CoveredRoute.nodesTaken (fun _ => false) tail

/-- The kind `kind` as a term. -/
def kindTerm : NatArithClight.Kind → MacroM Term
  | .add => `(NatArithClight.Kind.add)
  | .sub => `(NatArithClight.Kind.sub)
  | .div => `(NatArithClight.Kind.div)
  | .mod => `(NatArithClight.Kind.mod)
  | .mul => `(NatArithClight.Kind.mul)
  | .land => `(NatArithClight.Kind.land)
  | .lor => `(NatArithClight.Kind.lor)
  | .xor => `(NatArithClight.Kind.xor)
  | .shiftRight => `(NatArithClight.Kind.shiftRight)

/-- The statement and the proof, as terms, of the claim of the leaf route of the input `input`
recorded at the inline-closure header `inline` with the line readiness `ready`: at every table of
digits and every entry heap, `Closing.Input.leafEntryRefines_selected` at `checkLeafBodyAt true`, the selection of
`kinds` with the slices `sliced`, the extern table with one target per kind at its name, cost and
budget `budget`, `steps` `let`s in front and fuel `fuel`. -/
def claimTerms (input inline ready sliced : Ident) (kinds : List (NatArithClight.Kind × Name))
    (fuel budget steps : Nat) : MacroM (Term × Term) := do
  let selected ← `([$(← kinds.toArray.mapM (kindTerm ·.1)),*])
  let targets ← kinds.toArray.mapM fun (kind, name) => do
    let kind ← kindTerm kind
    `(CallTarget.ofLookup $(quote name) (LP64ClightContext.sourceIdentifier ($kind).symbol)
        (lp64Function $kind) (by kernel_rfl) (by kernel_rfl)
        (Program.Certificate.definitionNamesNodup ($input).programCertificate))
  let declarations ← `([($input).declaration])
  let type ← `(∀ (digits : CertiLean.CompCert.V318.Concrete.Runtime.DigitTable)
      (entryHeap : CertiLean.Runtime.Heap),
    ∃ signature : CountedSignature ($input).programCertificate (($input).headerProgram $inline)
        (($input).headerLeafRuntime $inline digits entryHeap),
      signature.callee.declaration = ($input).declaration ∧
        signature.callee.lowered.function = ($input).function ∧
        signature.cost = $(quote budget) ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls $declarations))
          $declarations ($input).declaration.name signature)
  let value ← `(fun digits entryHeap => by
    have nodup : ([$input].map (·.declaration.name)).Nodup := by decide +kernel
    exact Closing.Input.leafEntryRefines_selected $input $inline true
      (members := [$input]) (selected := $selected) (by decide) $sliced digits entryHeap
      (BodyProfile.headerContractAt $input $inline (GlobalInfo.ofDecls $declarations) rfl
        (contractLayer_extend_includes
          (DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase _ _) _).1)
      {} ({ targets := [$targets,*] } : BodyModule _ (selectedFunctions $selected))
      (fun _ => $(quote budget)) (by decide +kernel)
      (List.forall_mem_cons.mpr ⟨⟨($ready).callee _ _, rfl, rfl,
        (Closing.moduleFunctions_of_mem nodup (List.Mem.head _)).trans rfl, $(quote fuel),
        $(quote budget), $(quote steps), Nat.le_refl _, by validate_rfl⟩, List.forall_mem_nil _⟩)
      (by decide +kernel) nodup (by decide +kernel) $input (List.Mem.head _))
  return (type, value)

/-- Add the theorem `name : type := value` and its documentation `doc`, after the kernel checks
it (`addDeclSync`). -/
def addTheorem (name : Name) (type value : Expr) (doc : String) : TermElabM Unit := do
  addDeclSync (.thmDecl { name, levelParams := [], type, value })
  addDocStringCore name doc

/-- `leaf_refines% f`: the theorem `f.certified.leaf_refines` (see the module documentation). -/
syntax (name := leafRefines) "leaf_refines% " ident : command

/-- Check the requested leaf refinement and publish the theorem on success. -/
@[command_elab leafRefines]
def elabLeafRefines : CommandElab := fun stx => do
  let full ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[1])
  let ns := full ++ `certified
  let name := ns ++ `leaf_refines
  let env ← getEnv
  if env.contains name then throwError "leaf_refines%: {name} is already declared"
  let messages := (← get).messages
  let failed (reason : MessageData) : CommandElabM Unit := do
    setEnv env
    modify fun state => { state with messages }
    throwError "leaf_refines%: {reason}"
  try
    liftTermElabM do
      let recording ← evalRecording (ns ++ `record)
      let .ok evaluation := evaluate Config.lp64InlineClosure recording
        | throwError "the recording of {full} is not evaluated at the inline-closure header"
      let some definition := evaluation.definitions.find? (·.declaration.name == full)
        | throwError "the evaluation has no definition of {full}"
      let .code code := definition.declaration.value
        | throwError "the definition of {full} has no body"
      unless takes code do throwError "the body of {full} is not one of the leaf route"
      let (kinds, steps, tail) := leafPrefix code
      let fuel := CoveredRoute.fuel code
      let budget := max 1 (CoveredRoute.budget (fun _ => 0) tail)
      let inputE := mkConst (ns ++ `input)
      let inlineName := ns ++ `inline_closure
      unless (← getEnv).contains inlineName do
        addTheorem inlineName
          (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          s!"The input `{ns ++ `input}` of `{full}` is evaluated with the inline-closure header \
            (`Config.lp64InlineClosure`)."
      let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
        #[none, none, none, none, none, none, none, none,
          mkApp (mkConst ``Closing.Input.programCertificate) inputE]
      let mut nodes := #[]
      for (kind, _) in kinds do
        let some node ← Calls.natArithNode? evaluation inputE namesNodupE true kind
          | throwError "the lowered file of {full} has no slice of {repr kind}"
        nodes := nodes.push node
      let (_, slicedE) ← Calls.natArithSelection inputE nodes.toList
      let slicedName := ns ++ `leaf_sliced
      addTheorem slicedName (← instantiateMVars (← inferType slicedE)) slicedE
        s!"The program of the input `{ns ++ `input}` of `{full}` has the slice of each Nat \
          operation that its body calls in front (`NatArithRun.Slice.ofInput`)."
      let ident (name : Name) : Ident := mkIdent (`_root_ ++ name)
      let (typeStx, valueStx) ← liftMacroM <| claimTerms (ident (ns ++ `input))
        (ident inlineName) (ident (ns ++ `ready)) (ident slicedName) kinds fuel budget steps
      let (type, value) ← Term.withoutErrToSorry do
        let type ← Term.elabType typeStx
        let value ← Term.elabTermEnsuringType valueStx type
        Term.synthesizeSyntheticMVarsNoPostponing
        return (← instantiateMVars type, ← instantiateMVars value)
      if type.hasMVar || value.hasMVar || value.hasSorry then
        throwError "the claim of {full} has holes"
      addTheorem name type value
        s!"The Clight function `{ns ++ `function}` of the program of the C file of `{full}` \
          checked against the inline-closure header refines the impure LCNF body of `{full}`, \
          whose {steps} `let`s in front are projections and calls of Nat operations, in the \
          module of its one declaration: at every table of digits and every entry heap, a counted \
          signature with the \
          declaration, the Clight function and cost {budget} at which `CoveredEntryRefines` \
          holds at the runtime `Closing.Input.headerLeafRuntime` (from \
          `Closing.Input.leafEntryRefines_selected`, one kernel evaluation of \
          `checkLeafBodyAt true`)."
  catch error => failed error.toMessageData

end CertiLean.Tactic.Certify.CoveredLeafRoute
