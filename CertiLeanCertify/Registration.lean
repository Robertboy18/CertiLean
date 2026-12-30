/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Closure.Forward
public import CertiLean.Tactic.Certify.OpenCalls.Generate
public import CertiLean.Tactic.Certify.Publication.Assemble
public import CertiLean.Tactic.Certify.Publication.Entry
public import CertiLean.Tactic.Certify.Report.Claim.Form

/-! # The registered initializer of a global

The proof is shared by a global's own verdict and the checked installation
required by a reader from another module. Both paths certify the body
chosen by the emitter and its registered slot in one recorded file.
-/

public meta section

namespace CertiLeanCertify.Registration

open Lean Lean.Meta Lean.Elab Lean.Compiler.LCNF
open CertiLean.EndToEnd CertiLean.Tactic.Certify

/-- Discover candidate moduli at the arguments of division and
remainder. The symbolic replay must justify the resulting formulas. -/
private def moduli? (d : Decl .impure) : Option (Nat × Nat) := do
  let .code (.let a (.let q (.let r (.let b (.let t _))))) := d.value | none
  let .lit (.nat first) := a.value | none
  let .lit (.nat second) := b.value | none
  let .fap fn #[.fvar input, .fvar left] := q.value | none
  let .fap rem #[.fvar n, .fvar right] := r.value | none
  let .fap rem' #[.fvar quotient, .fvar last] := t.value | none
  guard (fn == ``Nat.div && rem == ``Nat.mod && rem' == ``Nat.mod &&
    left == a.fvarId && right == left && input == n && quotient == q.fvarId && last == b.fvarId)
  return (first, second)

/-- Locate the actual byte operation in the source table. Its parameter,
result and concurrency properties are checked separately by the kernel. -/
private def row? (d : Decl .impure) : Option Nat := do
  let .code (.let a (.let b _)) := d.value | none
  let .lit (.usize 8) := a.value | none
  let .fap name #[.fvar size, .erased] := b.value | none
  guard (size == a.fvarId)
  CertiLean.Source.Model.foreignCalls.findIdx? (·.name == name)

/-- In a module, built-in actions belong only to the runtime section. -/
private def supplier? (env : CertiLean.EmitC.Resolve.EmitEnvironment) (global : Name) : Option Name :=
  (if IOPublication.primary env global then env.builtinInitFnName? global else none) <|>
    env.initFnName? global

/-- Reconstruct the emitter's choice before recording. The placement
theorem checks the same choice again in the recorded environment. -/
def selected? (env : Environment) (global : Name) : Option Name :=
  supplier? (.ofEnvironment env) global

/-- Require the actual initializer body in the local compilation unit. -/
def action? (global : Name) : CoreM (Option Name) := do
  let some init := selected? (← getEnv) global | return none
  let some _ ← getLocalImpureDecl? init | return none
  return some init

/-- Check the action that supplies an object global. The placement
theorem locates its call, the error test, the assignment, the mark and
the release in the actual initialization section. The refinement theorem
checks the action itself, including all dependencies of its body. It
keeps dependencies on the runtime, memory, and external calls explicit. -/
private def action (global init : Name) (recorded : Recording) : DecisionM Certified := do
  let phase := "registered action"
  let ns := global ++ `certified ++ `registered
  let .ok evaluated := evaluate Config.lp64InlineClosure recorded
    | reject phase "supplier evaluation failed"
  let .ok members := CountedRoute.selectedMembers init evaluated [] []
    | reject phase s!"no body of registered action {init}"
  let some slot := recorded.localDeclarations.findIdx? (·.name == global)
    | reject phase "no global in the registered supplier's module"
  let key := toExpr (global, recorded.emitEnvironment.symbolStem global)
  let imports := TableRoute.importsOf evaluated members
  let bodies := CertiLean.bodiesOf (CountedRoute.declarationsOf evaluated members)
  let total ← IO.mkRef (.error "no total correctness request" : Except String TotalScope)
  let (axioms, kernelHeartbeats, costs) ← Forward.checkMembers init ns phase evaluated members
    (fun hooks optional ctx input => do
      let known ← Publication.registration input key slot true
      discard <| hooks.addTheorem (ns ++ `assignment) (← inferType known) known
        "The recorded file binds this global to the result of its registered action on success."
      if imports.isEmpty then
        CountedRoute.certify hooks optional ctx recorded input total
      else
        discard <| TableRoute.checkOpen imports hooks ctx ns recorded input)
    (words := CountedRoute.callsWords bodies || bodies.any NumberInit.Literal.accepts)
  return {
    fragment := "registeredAction", refines := ns ++ `refines, returns? := none, axioms,
    totalReason? := some s!"The global is assigned by the IO initializer {init}.",
    kernelHeartbeats, costs, nodes := CountedRoute.rootNodes evaluated members }

/-- An initializer publication retry must have a subset of the local
premises (`compareLinked`). Replacing one import by an unproved call to
a *different* name changes the entire agreement hypothesis. Stop before
quoting that graph. Keep the attempt if the old table cannot be read. -/
def comparable (accepted : Environment) (name : Name) (before : Certified) :
    Name → Recording → Bool := Id.run do
  let always := fun (_ : Name) (_ : Recording) => true
  unless before.fragment == "registeredAction" do return always
  let table := name ++ `certified.registered.imports
  let some info := accepted.find? table | return always
  let some value := info.value? | return always
  unless value.isAppOfArity ``CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls.checked 2 do
    return always
  let some (_, items) := (value.getArg! 0).listLit? | return always
  let known := items.filterMap fun item => (item.getArg! 0).name?
  if known.length != items.length then return always
  return fun _ recording => Id.run do
    let env := recording.emitEnvironment
    let some init := supplier? env name | return true
    let .ok evaluation := evaluate Config.lp64InlineClosure recording | return true
    let .ok members := CountedRoute.selectedMembers init evaluation [] [] | return true
    let calls := TableRoute.importsOf evaluation members
    return calls.all fun item => known.contains item.name

/-- Reconstruct the initializer order, run the counted proof on the
actual supplier, and check both its byte reply and its error reply. -/
def establish (ns global init : Name) (key : Expr) (recorded : Recording) :
    DecisionM (Name × KernelCost) := do
  let phase := "registered initializer"
  if recorded.isCut then reject phase "cut supplier recording"
  let .ok evaluated := evaluate Config.lp64InlineClosure recorded
    | reject phase "supplier evaluation failed"
  let some index := evaluated.definitions.findIdx? (·.declaration.name == init)
    | reject phase "no body of the registered supplier"
  let some slot := recorded.localDeclarations.findIdx? (·.name == global)
    | reject phase "no global in the registered supplier's module"
  let members := CountedRoute.membersOf evaluated index
  let decls := members.filterMap fun i => (evaluated.definitions[i]?).map (·.declaration)
  let some row := decls.head?.bind row? | reject phase "no leading eight-byte request"
  let some (first, second) := decls.findSome? moduli? | reject phase "no pair of moduli"
  let total ← IO.mkRef (.error "no total correctness request" : Except String TotalScope)
  let bodies := CertiLean.bodiesOf (evaluated.definitions.map (·.declaration))
  let (_, _, costs) ← Forward.checkMembers init ns phase evaluated members
    (fun hooks optional context input =>
      CountedRoute.certify (Publication.supplierHooks hooks ns) optional context recorded input total)
    (words := CountedRoute.callsWords bodies || bodies.any NumberInit.Literal.accepts)
  let cost ← IO.mkRef (StepCost.total costs).kernel
  let hooks : Module.Hooks := { Verdict.hooks with
    addTheorem := fun n t v d => do
      let step ← addTheorem n t v d
      cost.modify fun c => ⟨c.heartbeats + step.heartbeats, c.milliseconds + step.milliseconds⟩
      return step.heartbeats }
  let proof ← inPhase phase <| Publication.addSupplier hooks ns key slot row first second
  return (proof.constName!, ← cost.get)

/-- State the result about the actual initialization call, retaining
the global name for which the checked registration emits that call. -/
def certify (global : Name) (recorded : Recording) : DecisionM Certified := do
  let before ← getEnv
  let mark ← Mark.now
  let ns := global ++ `certified
  let emit := recorded.emitEnvironment
  let some init := supplier? emit global
    | reject "registered initializer" "the recording has no initialization attribute"
  unless IOPublication.primary emit global && (emit.builtinInitFnName? global).isNone &&
      recorded.localDeclarations.any (fun d => d.name == init && (row? d).isSome) do
    return ← action global init recorded
  let key := toExpr (global, emit.symbolStem global)
  let (proof, checked) ← establish (ns ++ `registered) global init key recorded
  let refines := ns ++ `refines
  let extra ← inPhase "registered initializer" do
    let claim ← mkAppM ``IOPublication.Supplier.Checked.initializes #[mkConst proof]
    addTheorem refines (← inferType claim) claim
      "The registered IO action starts after its dependencies and supplies the global on success."
  let names := (addedTheorems before (← getEnv)).toList
  let axioms ← auditedAxioms names
  let cost : KernelCost :=
    ⟨checked.heartbeats + extra.heartbeats, checked.milliseconds + extra.milliseconds⟩
  let step ← StepCost.since mark "registered" names cost
  return {
    fragment := "registeredGlobal", refines, returns? := none, axioms,
    kernelHeartbeats := #[("registered", cost.heartbeats)], costs := #[step] }

end CertiLeanCertify.Registration
