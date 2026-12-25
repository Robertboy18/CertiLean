/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Counted.Header
import CertiLean.Tactic.Certify.Counted.Numbers
import CertiLean.Tactic.Certify.Route.LayoutPaths
import CertiLean.Tactic.Certify.Route.TagEntry
import CertiLean.Tactic.Certify.Counted.TreeFields
import CertiLean.Tactic.Certify.Route.ForwardTags
import CertiLean.Tactic.Certify.Restart
import CertiLean.EndToEnd.Closing.Wrapper
import CertiLean.EndToEnd.Closing.ForwardArguments
import CertiLean.EndToEnd.Closing.Closure.Execution
import CertiLean.Tactic.Certify.Built.ArraySteps
import CertiLean.Tactic.Certify.Decision
import CertiLean.EndToEnd.Closing.Shaped.Linked
import CertiLean.EndToEnd.Body.Search
import CertiLean.Base.Attempt

/-! # Entry proofs from successful switches and allocated arguments -/

namespace CertiLean.Tactic.Certify
open Lean Meta Elab Lean.Compiler.LCNF
open CertiLean.EndToEnd CertiLean.Simulation.Concrete.Heap
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Check a switch at an arbitrary layout. The tag and object payload will
be supplied by the source step and the ordinary call relation. -/
private def switchProof (i : ConstantInfo) (value : Expr) (needsTag := false) : TermElabM Expr := do
  let t := i.type.getAppArgs
  let (head, args) := value.getAppFnArgs
  let counted := head == ``Closing.Input.countedShapedCallRefines_of_validateCountedShaped
  unless (needsTag && counted) || head == ``Closing.Input.shapedCallRefines_of_validateShaped ||
    head == ``Closing.Input.shapedCallRefines_of_validateShaped_linked do
    throwError "unexpected check {head}"
  let (``Code.cases, #[_, cs]) := (← Body.kernelWhnf t[7]!).getAppFnArgs
    | throwError "no entry switch"
  let x ← mkAppM ``Cases.discr #[cs]
  if needsTag then
    -- TagRuns.shaped must apply to the original switch argument.
    let shape ← Body.kernelWhnf (mkApp t[4]! x)
    unless shape.isAppOf ``Option.some &&
        (← Body.kernelWhnf shape.appArg!).isAppOf ``ObjectShape.constructor do
      throwError "expected a constructor shape on the discriminant"
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let uniform ← withLocalDeclD `ls (mkApp (mkConst ``List [0]) (mkConst ``ConstructorLayout)) fun ls =>
    mkLambdaFVars #[ls] <| mkAppN (mkConst head)
      ((args.set! 2 (mkApp2 (mkConst ``EntrySwitch.shape) x ls)).set! (args.size - 1) yes)
  let common := t.extract 0 3 ++ t.extract 5 8 ++ #[x]
  let part := if needsTag then mkAppN (mkConst ``EntrySwitch.TagRuns.checked)
      (common ++ #[toExpr counted, uniform])
    else mkAppN (mkConst ``EntrySwitch.refines) (common ++ #[uniform, yes])
  let .forallE _ nd _ _ ← inferType part | throwError "expected the parameters"
  let checked := mkApp part (← mkDecideProof nd)
  return if needsTag then checked else mkApp checked yes

/-- Recheck a direct wrapper using the proof for an unrestricted member. -/
private def wrapperProof (value : Expr) : TermElabM Expr := do
  let (``Closing.Input.wrapperCallRefines, xs) := value.getAppFnArgs
    | return ← replayTails value
  let some name := xs[5]!.constName? | throwError "missing member"
  let i ← getConstInfo name
  let some member := i.value? true | throwError "no member proof"
  let checked ← switchProof i member
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let proof ← mkAppM ``EntrySwitch.member #[checked, yes]
  let empty := (← inferType proof).getAppArgs[4]!
  let args := ((xs.set! 3 empty).set! 4 empty).set! 5 proof
  let runs := mkAppN (mkConst ``Closing.Input.wrapperCallRefines) args
  mkAppM ``EntrySwitch.wrapper #[runs, yes]

/-- Add a supplemental entry proof without changing the original claims
if elaboration, the kernel check or the axiom audit fails. -/
private def checkedEntry? (name : Name) (doc : String) (make : TermElabM Expr) :
    TermElabM (Option (KernelCost × Array Name × Nat)) := do
  attemptOr (keep := Option.isSome) (do
    let proof ← make
    let cost ← addTheorem name (← inferType proof) proof doc
    let .ok axioms ← (auditedAxioms [name]).run | return none
    return some (cost, axioms, ← declarationSize [name]))
    fun error => do
      trace[CertiLean.kernel] "no entry claim {name}: {error.toMessageData}"
      return none

/-- Use the root proof before the argument table conversion. -/
private def spineProof (original assumed : Expr) : MetaM Expr :=
  lambdaTelescope assumed fun xs body => do
    let (``ClosureWrapperRootsRefines.assumed, a) := body.getAppFnArgs | throwError "expected roots"
    unless a.size == 18 do throwError "unexpected argument table"
    let (``Closing.Input.LineCalleeReady.closureWrapper, v) :=
        (mkAppN original xs).headBeta.getAppFnArgs | throwError "expected direct forwarding"
    unless v.size == 28 do throwError "unexpected wrapper"
    let member := v[1]!
    let code := mkApp (mkConst ``Closing.Input.code) member
    let (``Code.cases, #[_, cs]) := (← CertiLean.Tactic.Body.kernelWhnf code).getAppFnArgs
      | throwError "expected a switch"
    let suffix := mkApp2 (mkConst ``Code.return) (mkConst ``Purity.impure) v[23]!
    let ready := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) v[0]! v[2]!
    let nd := mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.parametersNodup) v[0]! ready
    let yes ← mkEqRefl (mkConst ``Bool.true)
    let proof ← mkAppM ``ClosureWrapperRootsRefines.firstTag
      #[a[13]!, v[3]!, v[21]!, suffix, cs, v[24]!, v[25]!, nd, yes,
        ← mkEqRefl code, yes]
    let all ← mkAppM ``LaterSpines.all #[proof]
    let .forallE _ test _ _ ← inferType all | throwError "expected a spine test"
    unless ← Body.kernelTrue test.appFn!.appArg! do return ← mkLambdaFVars xs proof
    mkLambdaFVars xs (← mkAppM ``ForwardedRuns.execution
      #[mkApp all yes, v[21]!, suffix, v[24]!, v[25]!])

/-- An explicit first switch can discharge its own tag even if a later
default arm prevented the path checker from recovering every tag. -/
def laterSpines? (ns : Name) : TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let env ← getEnv
  let some original := (env.find? (ns ++ `refines)).bind (·.value? true) | return none
  unless original.getLambdaBody.isAppOf ``Closing.Input.LineCalleeReady.closureWrapper do return none
  let some assumed := (env.find? (ns ++ `refines_reached_assumed)).bind (·.value? true) | return none
  checkedEntry? (ns ++ `refines_later)
    "Recover the first discriminant from the call and check only the remaining spines."
    (spineProof original assumed)

/-- Use the original arithmetic proof to recover the release invariant
at the same reached entry, independently of the counted retry. -/
def numberReplay? (ns : Name) : TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let env ← getEnv
  let some old := env.find? (ns ++ `refines_reached_assumed) | return none
  unless old.type.isAppOfArity ``CountedReachedRuns 9 do return none
  let some value := (env.find? (ns ++ `refines)).bind (·.value? true) | return none
  checkedEntry? (ns ++ `refines_numbers)
    "The reached heap supplies release facts for every dropped argument on the original runtime."
    (numberReplay old.type value)

/-- Recheck an inline comparison for arbitrary argument layouts. Retain
the original reached runtime and every argument index. -/
private def comparisonTags? (ns : Name) (original : Expr) :
    TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let env ← getEnv
  let some proof := (env.find? (ns ++ `refines)).bind (·.value? true) | return none
  let (rule, a) := proof.getAppFnArgs
  unless a.size == 17 && (rule == ``Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_linked ||
      rule == ``Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member) do return none
  let some shapes := (env.find? (ns ++ `shapes)).bind (·.value? true) | return none
  let some body := (env.find? (ns ++ `body_ready)).bind (·.value? true) | return none
  if (shapes.find? fun e => e.isAppOfArity ``ObjectShape.treeAt 2 ||
      (e.isAppOfArity ``ObjectShape.tree 2 && !e.appArg!.isAppOf ``List.nil)).isSome then
    return ← checkedEntry? (ns ++ `refines_fields)
      "Recursive fields retain the checked positions with constructor sizes from the caller's heap."
      (treeProof ns original proof shapes body)
  let t := original.getAppArgs
  let all ← try Body.kernelTrue (mkApp2 (mkConst ``EntrySwitch.treeParams)
      (mkConst (ns ++ `shapes)) t[6]!)
    catch _ => return none
  let name := if all then `refines_tags else `refines_header
  let doc := if all then "The first switch supplies its tag. Other arguments need readable tags."
    else "The entry switch supplies the only required tag on the original header runtime."
  checkedEntry? (ns ++ name) doc do
    let (``Code.cases, #[_, cs]) := (← Body.kernelWhnf t[7]!).getAppFnArgs
      | throwError "no entry switch"
    let x ← mkAppM ``Cases.discr #[cs]
    let yes ← mkEqRefl (mkConst ``Bool.true)
    let uniform ← withLocalDeclD `ls (mkApp (mkConst ``List [0]) (mkConst ``ConstructorLayout))
      fun ls => do
        let shape := if all then mkApp2 (mkConst ``EntrySwitch.allShapes) t[6]! ls
          else mkApp2 (mkConst ``EntrySwitch.shape) x ls
        let sig := a[9]!.replace fun e => if e.isConstOf (ns ++ `shapes) then some shape else none
        let fields := ((a.set! 9 sig).set! 10 yes).set! 16 body
        mkLambdaFVars #[ls] (mkAppN proof.getAppFn fields)
    let rule := if all then ``EntrySwitch.headerTags else ``EntrySwitch.headerFirst
    let part := mkAppN (mkConst rule)
      #[t[0]!, t[5]!, t[6]!, t[7]!, x, uniform, yes]
    let .forallE _ nd _ _ ← inferType part | throwError "expected the parameters"
    let runs := mkApp part (← mkDecideProof nd)
    let pre := (← inferType runs).getAppArgs[8]!
    mkExpectedTypeHint runs (mkAppN original.getAppFn (t.set! 8 pre))

/-- Replay a typed reached claim only when the original program used the
inline data runtime and the counted retry supplied a module certificate. -/
def headerReplay? (ns : Name) : TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let env ← getEnv
  let some old := env.find? (ns ++ `typed_reached_assumed) | return none
  unless old.type.isAppOfArity ``CountedReachedRuns 9 do return none
  if !env.contains (ns ++ `refines_counted) then return ← comparisonTags? ns old.type
  let runtime := old.type.getAppArgs[1]!.getLambdaBody
  unless runtime.isAppOf ``Closing.Input.headerRuntime || runtime.isAppOf ``ContractLayer.extend do
    return none
  let some value := (env.find? (ns ++ `refines_counted)).bind (·.value? true) | return none
  checkedEntry? (ns ++ `refines_header)
    "Every typed terminating source call on the original header runtime at reached memories."
    (headerReplay env old.type value)

/-- Check the same member and code map as the pointed closure proof. Retain
all its binders and its entire conclusion as the first part of the claim. -/
private def layoutProof (original : Name) (value : Expr) : MetaM Expr :=
  lambdaTelescope value fun xs proof => do
    let (``ModuleEntryClosureSpinesReachedRefines.rootsRefines, outer) := proof.getAppFnArgs
      | throwError "expected a closure roots proof"
    let (``ModuleEntryClosureSpinesInitialRefines.reachedRefines, middle) :=
        outer[16]!.getAppFnArgs | throwError "expected reached heaps"
    let (``And.intro, #[_, _, _, body]) := middle[16]!.getAppFnArgs
      | throwError "expected initial memory and a call"
    let (``Closing.Input.CalleeEntryReady.headerEntryClosureSpinesPapRefinesTo, a) :=
        body.getAppFnArgs | throwError "expected a pointed closure proof"
    unless a.size == 30 do throwError "unexpected header arguments"
    let yes ← mkEqRefl (mkConst ``Bool.true)
    -- Reuse the input, checked header, global symbols, keep and tag selectors,
    -- partial applications, spines, matched calls, pointers and body certificate.
    let runs := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.headerStraight)
      (a.extract 0 4 ++ a.extract 7 10 ++ a.extract 14 16 ++ a.extract 18 23 ++
        a.extract 27 29 ++ #[yes])
    mkLambdaFVars xs (← mkAppM ``LayoutPaths.checked
      #[mkAppN (mkConst original) xs, runs, a[26]!, yes, yes])

/-- Add a reached path claim to a direct closure entry when all tests pass. -/
def layoutPaths? (original name : Name) :
    TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let some i := (← getEnv).find? original | return none
  unless i.type.getForallBody.isAppOf ``ModuleEntryClosureSpinesRootsRefines do return none
  let some value := i.value? true | return none
  checkedEntry? name
    "Every fitting initial layout supplies the paths read by the checked switches."
    (layoutProof original value)

/-- Keep the original runtime, declaration and C function. Only the
parameter shapes change. The kernel checks the validator at the new shapes. -/
def selectedSwitch? (original name : Name) :
    TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let some i := (← getEnv).find? original | return none
  let wrapper := i.type.isAppOfArity ``ShapedModuleCallRefines 9
  let counted := i.type.isAppOfArity ``CountedShapedCallRefines 8
  unless counted || wrapper || i.type.isAppOfArity ``ShapedCallRefines 8 do return none
  let some value := i.value? true | return none
  unless counted do
    let selected ← checkedEntry? name
      "The source switch supplies the discriminant layout for this call on typed arguments."
      (if wrapper then wrapperProof value else switchProof i value)
    if selected.isSome || wrapper then return selected
  let old := if counted then `typed_reached_assumed else `typed_assumed
  unless (← getEnv).contains (original.getPrefix ++ old) do return none
  -- A default arm can accept a wide boxed word. Keep the actual tag
  -- condition while checking independence of every constructor layout.
  checkedEntry? (original.getPrefix ++ `refines_tag)
    "The discriminant may be any constructor or a boxed word below 2^32."
    (switchProof i value true)

/-- Reuse the underlying proof with constant objects, before the
representation corollary. Keep the original runtime and all call indices. -/
private def arraySteps (i : ConstantInfo) : MetaM Expr := do
  let some proof := i.value? true | throwError "no array proof"
  let (rule, args) := proof.getAppFnArgs
  let counted := rule == ``CountedArrayModuleCallRefinesAt.assumed
  unless counted || rule == ``ArrayModuleCallRefinesAt.assumed do
    throwError "expected an array module"
  let some runs := args.back? | throwError "no constant object proof"
  return mkAppN (mkConst ``ArraySteps.checked)
    (i.type.getAppArgs.extract 1 8 ++ #[toExpr counted, runs])

/-- Construct the caller memory and supply its representation to the
existing array claim. The new type contains no representation premise. -/
def arrayImage? (original name : Name) :
    TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let some i := (← getEnv).find? original | return none
  unless i.type.isAppOfArity ``ArgumentsArrayRuns 8 do return none
  let some (cost, used, size) ← checkedEntry? name
    "Calls from finite argument graphs placed in any caller memory by the allocation rules."
    (mkAppM ``ArgumentsArrayRuns.graph #[mkConst original]) | return none
  let some (extra, axioms, nodes) ← checkedEntry? (name.getPrefix ++ `refines_array_steps)
    "The returned heap supports the next call without a fresh representation hypothesis."
    (arraySteps i) | return some (cost, used, size)
  return some (⟨cost.heartbeats + extra.heartbeats, cost.milliseconds + extra.milliseconds⟩,
    (used ++ axioms).toList.eraseDups.toArray, size + nodes)

end CertiLean.Tactic.Certify
