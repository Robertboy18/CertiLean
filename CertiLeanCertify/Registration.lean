/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Closure.Forward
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

/-- Only try the byte-reply proof for a local action with the right
leading operation. This check only chooses a route. Registration and
the full action are both checked again in the kernel. -/
def action? (global : Name) : CoreM (Option Name) := do
  let some init := getInitFnNameFor? (← getEnv) global | return none
  let some d ← getLocalImpureDecl? init | return none
  return if (row? d).isSome then some init else none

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
  let some init := emit.initFnName? global
    | reject "registered initializer" "the recording has no initialization attribute"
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
