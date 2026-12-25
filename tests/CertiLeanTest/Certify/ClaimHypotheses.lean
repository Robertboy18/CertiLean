/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.SpineApply
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.ClosureSelfTail
import CertiLeanTest.Certify.IntArith
import CertiLeanTest.Certify.LineModule
import CertiLeanTest.Certify.MatchSplitter
import CertiLeanTest.Certify.OnceInitStatic

/-!
# Hypotheses of a claim that the report has no text for

A claim behind a hypothesis that cannot be met holds of every function and says nothing, so the report has
to name each binder that it does not account for (`unlistedPremises`). The report leaves out the hypotheses
that certify states with every claim of a kind, each compared as a whole with a template.

* `satisfiable`: every template can be met, so leaving it out hides nothing.
* Real claims behind a hypothesis that nobody can meet, or with one of their own hypotheses changed a little: the
  report names it.
* Real claims as they are: the report names nothing.
-/

namespace CertiLeanTest.Certify.ClaimHypotheses

open Lean Meta CertiLeanCertify
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-! ## Each template can be met -/

/-- Some runtime has the contracts of the layer and that of `lean_is_scalar`. -/
example (ghost : MpzGhost) : ∃ runtime, Range.Contracts ghost runtime ∧ Range.ScalarTest runtime :=
  ⟨_, (ContractLayer.includes_extend .empty ghost).lift _, IsScalarRuntimeLayer.includes_extend _⟩

example : ∃ runtime, Range.NoScalarTest runtime := ⟨.empty, id⟩

/-- Every program and function table has a code map, in both forms of the hypothesis. -/
example (program : CheckedProgram) (runtime : Interface) (context : CertiLean.EmitC.Direct.Context) :
    ∃ code, Range.Code program context code ∧ Range.Symbols program runtime context code :=
  have pointers := codePointers_codePointerMap program context fun _ => .undefined
  ⟨_, pointers, fun source block found => pointers source block found⟩

/-- A table whose names each have one type, one with values. -/
example : Range.Table [(`x, Lean.Compiler.LCNF.ImpureType.object, .one, .one)] fun _ => .tagged 0 := by
  intro entry member
  cases List.mem_singleton.mp member
  exact .tagged 0 _ rfl

/-- A once cell whose type is that of objects. -/
example {program : CheckedProgram} (target : OnceTarget program) (type : target.typeName = `tobj) :
    Range.Cells [target] [] fun _ => .tagged 0 := by
  intro other member
  cases List.mem_singleton.mp member
  rw [type]
  exact .tagged 0 _ rfl

/-- A local name for each number, all of them different. -/
def localName : Nat → Clight.Ident
  | 0 => .one
  | n + 1 => .bit0 (localName n)

/-- Any number of local names can all be different. -/
theorem localName_distinct : ∀ i j, i ≠ j → Range.Distinct (localName i) (localName j)
  | 0, 0, other => absurd rfl other
  | 0, _ + 1, _ | _ + 1, 0, _ => nofun
  | i + 1, j + 1, other => fun same =>
      absurd (Clight.Positive.bit0.inj same) (localName_distinct i j fun equal => other (congrArg _ equal))

/-- The empty program (`variableTypes`). -/
example : Nonempty CheckedProgram := ⟨⟨⟨[], [], [], .one⟩, .empty, rfl⟩⟩

/-- The calls of no closure meet every condition on calls. -/
example : ∃ call : SourceCalls, CallCondition.ReturnsObject call ∧ CallCondition.KeepsLocals call ∧
    CallCondition.KeepsReady call ∧ CallCondition.KeepsReadyBig call ∧ CallCondition.KeepsUnreached call ∧
      CallCondition.KeepsFrameShapes call :=
  ⟨fun _ _ _ _ _ => False, fun called => called.elim, fun _ _ _ _ _ called => called.elim,
    MatchedApplyClosure.keepsReady fun _ _ _ _ _ called => called.elim,
    MatchedApplyClosure.keepsReadyBig fun _ _ _ _ _ called => called.elim,
    MatchedApplyClosure.keepsUnreached fun _ _ _ _ _ called => called.elim,
    MatchedApplyClosure.keepsFrameShapes fun _ _ _ _ _ called => called.elim⟩

/-- Every type has an encoding (`variableTypes`): no Clight value holds a tagged number past the small ones. -/
example (α : Type) : Nonempty (CertiLean.Source.Claim.Encoding α) := by
  refine ⟨⟨fun _ => .tagged (2 ^ 63), fun _ _ _ _ _ _ _ holds _ => ?_⟩⟩
  obtain ⟨_, rfl⟩ := holds.pos
  exact absurd holds.1 (by decide)

/-! ## Impossible hypotheses in front of a real claim -/

/-- `C` behind an alias that does not show what it says. -/
def Hidden : Prop := False

/-- A tagged value has no scalar type. -/
theorem not_tagged : ¬ GeneratedValueType (.tagged 0) Lean.Compiler.LCNF.ImpureType.uint8 := by
  intro typed
  have scalar : CertiLean.EmitC.Direct.ofImpureType Lean.Compiler.LCNF.ImpureType.uint8 =
      .ok CertiLean.EmitC.Surface.CType.uint8 := by rfl
  cases typed with
  | tagged _ _ emission => cases scalar.symm.trans emission

/-- A small change of a claim `C` that leaves it a theorem, with the heads of the hypotheses that the report has to
name. -/
structure Change where
  /-- The changed statement as a function of the old one. -/
  statement : Prop → Prop
  /-- It follows from the old one. -/
  weaker : ∀ C, C → statement C

namespace Changes

def false : Change := ⟨fun C => False → C, fun _ c _ => c⟩
def hidden : Change := ⟨fun C => Hidden → C, fun _ c _ => c⟩
def all : Change := ⟨fun C => (∀ n : Nat, n = 0) → C, fun _ c _ => c⟩
def lifted : Change := ⟨fun C => PLift False → C, fun _ c _ => c⟩
def behindLet : Change := ⟨fun C => let H := False; H → C, fun _ c _ => c⟩
def taggedValue : Change :=
  ⟨fun C => GeneratedValueType (.tagged 0) Lean.Compiler.LCNF.ImpureType.uint8 → C, fun _ c _ => c⟩

/-- One value of every type. -/
def everyType : Change :=
  ⟨fun C => ∀ value : Name → CertiLean.Runtime.Value, (∀ T : Expr, GeneratedValueType (value `x) T) → C,
    fun _ c _ _ => c⟩

/-- The values of every table. -/
def everyTable : Change :=
  ⟨fun C => ∀ (value : Name → CertiLean.Runtime.Value) (table : List (Name × Expr × Clight.Ident × Clight.Ident)),
    (∀ entry ∈ table, GeneratedValueType (value entry.1) entry.2.1) → C, fun _ c _ _ _ => c⟩

/-- The type of the tables of constants, closed terms and once cells. -/
abbrev Rows := List (Name × Expr × Clight.Ident × Clight.Ident)

/-- One function with the values of two tables. The first is a template, the second one restricts it again. -/
def twoTables : Change :=
  ⟨fun C => ∀ value : Name → CertiLean.Runtime.Value,
    (∀ entry ∈ ([(`x, Lean.Compiler.LCNF.ImpureType.uint8, .one, .one)] : Rows),
      GeneratedValueType (value entry.1) entry.2.1) →
    (∀ entry ∈ ([(`x, Lean.Compiler.LCNF.ImpureType.uint16, .one, .one)] : Rows),
      GeneratedValueType (value entry.1) entry.2.1) → C, fun _ c _ _ _ => c⟩

/-- A runtime that has the contract of `lean_is_scalar` and does not define it. -/
def twoRuntimes : Change :=
  ⟨fun C => ∀ runtime : Interface, IsScalarRuntimeLayer.Includes runtime →
    (∀ {arguments memory trace result finalMemory}, ¬ runtime.externalCall
      CertiLean.EmitC.AdaptedHeader.isScalar arguments memory trace result finalMemory) → C, fun _ c _ _ _ => c⟩

/-- The contracts of a fixed runtime that has none. -/
def fixedRuntime : Change :=
  ⟨fun C => ∀ ghost : MpzGhost, ContractLayer.Includes Interface.empty ghost → C, fun _ c _ _ => c⟩

/-- Parameters bound to an argument too many, an equation that has the form of a source run. -/
def otherRun : Change :=
  ⟨fun C => ∀ entry : CertiLean.Runtime.State,
    CertiLean.bindParams (CertiLean.Runtime.model CertiLean.Source.Model.prims) [] [.tagged 0]
      CertiLean.Runtime.State.empty = some entry → C, fun _ c _ _ => c⟩

/-- Arguments of the types of no parameters, a premise of the form of one that the report names for the trees. -/
def otherTypes : Change := ⟨fun C => ParametersTyped [] [.tagged 0] → C, fun _ c _ => c⟩

/-- The calls of every runtime are runs. -/
def everyRuntime : Change :=
  ⟨fun C => ∀ (projection : CertiLean.EmitC.ProjectionHeaderClight.Identifiers) (program : CheckedProgram)
    (code : Name → Concrete.Value) (call : SourceCalls),
    (∀ runtime, CalleesRun program runtime projection code call) → C, fun _ c _ _ _ _ _ => c⟩

/-- A local name that differs from itself. -/
def ownName : Change := ⟨fun C => ∀ name : Clight.Ident, name ≠ name → C, fun _ c _ _ => c⟩

/-- A fixed runtime, not one that the claim is over. -/
def fixedBase : Change := ⟨fun C => GeneratedRuntime.ExcludesOn .empty → C, fun _ c _ => c⟩

/-- Local names that differ from each other. -/
def localNames : Change :=
  ⟨fun C => ∀ first second third : Clight.Ident, first ≠ second → first ≠ third → second ≠ third → C,
    fun _ c _ _ _ _ _ _ => c⟩

/-- The premise on the platform, which the report states for a header function only. -/
def platform : Change := ⟨fun C => System.Platform.numBits = 64 → C, fun _ c _ => c⟩

/-- Nothing that anybody has to meet. -/
def variables : Change :=
  ⟨fun C => ∀ (α : Type) (_ : CertiLean.Source.Claim.Encoding α) (_ : { n : Nat // n < 9223372036854775808 } × UInt8)
    (_ : Nat → α → Prop) (runtime : Interface) (ghost : MpzGhost), IsScalarRuntimeLayer.Includes runtime →
    ContractLayer.Includes runtime ghost → C, fun _ c _ _ _ _ _ _ _ _ => c⟩

/-- A pair with a component that has no value. -/
def emptyPair : Change := ⟨fun C => ∀ _ : { n : Nat // n < 0 } × UInt8, C, fun _ c _ => c⟩

end Changes

/-- The claim `claim` with `change`, as a theorem beside it, and what the report reads of both. -/
def changed (claim change : Name) :
    MetaM ((Option (Array String) × String) × (Option (Array String) × String)) := withoutModifyingEnv do
  let info ← getConstInfo claim
  let value ← whnf (mkConst change)
  let statement := (value.getArg! 0).beta #[info.type]
  let name := claim.appendAfter "_changed"
  addDecl <| .thmDecl
    { name, levelParams := [], type := statement
      value := mkApp2 (mkApp (mkConst ``Change.weaker) (mkConst change)) info.type (mkConst claim) }
  return (claimReport (← getEnv) claim, claimReport (← getEnv) name)

/-- The report of `claim` with `change` is that of the claim itself with the further hypotheses `heads` as premises. -/
def check (claim change : Name) (heads : Array String) : MetaM Unit := do
  let ((some premises, scope), found, foundScope) ← changed claim change | throwError "{claim} is not classified"
  let some found := found | throwError "{change}: the report does not classify the changed claim"
  let more := heads.map fun head =>
    if (head.splitOn ".").length > 1 || head == "False" || head == "Eq" || head == "PLift" || head == "Prod" ||
      head == "Not" || head == "Ne" then unlistedPremise ++ head else head
  unless found.size == premises.size + more.size && premises.all found.contains && more.all found.contains &&
      scope == foundScope do
    throwError "{claim} with {change} is reported with {found} at {foundScope}"

/-- A number of the module of `IntArith`, with no premise at all. -/
def plain : Name := ``CertiLeanTest.Certify.IntArith.addOf.certified.refines

/-- A claim from argument trees. -/
def trees : Name := ``CertiLean.Tactic.ClosureSelfTailTests.AL.containsR.certified.refines_trees

run_meta do
  unless (claimReport (← getEnv) plain).1 == some #[] do throwError "the claim {plain} has a premise"
  unless (treesClaim? (← getEnv) (← getConstInfo trees).type).isSome do throwError "{trees} is no claim from trees"
  unless (claimReport (← getEnv) trees).1 == some #["ArgumentTree.Spine on the trees at the forwarded spines",
      "ParametersTyped on the arguments laid out from the trees"] do
    throwError "the claim {trees} has the premises {(claimReport (← getEnv) trees).1}"
  let typed := (``GeneratedValueType).toString
  let changes : List (Name × Array String) := [
    (``Changes.false, #["False"]), (``Changes.hidden, #[(``Hidden).toString]), (``Changes.all, #["Eq"]),
    (``Changes.lifted, #["PLift"]), (``Changes.taggedValue, #[typed]),
    (``Changes.everyType, #[typed]), (``Changes.everyTable, #[typed]), (``Changes.twoTables, #[typed]),
    (``Changes.twoRuntimes, #["Not"]), (``Changes.fixedRuntime, #[(``ContractLayer.Includes).toString]),
    (``Changes.otherRun, #["Eq"]), (``Changes.otherTypes, #[(``ParametersTyped).toString]),
    (``Changes.everyRuntime, #[(``CertiLean.EmitC.ProjectionHeaderClight.Identifiers).toString,
      (``CalleesRun).toString]),
    (``Changes.ownName, #["Ne"]), (``Changes.fixedBase, #[(``GeneratedRuntime.ExcludesOn).toString]), (``Changes.localNames, #[]), (``Changes.platform, #["Eq"]),
    (``Changes.variables, #[]), (``Changes.emptyPair, #["Prod"])]
  for claim in [plain, trees] do
    for (change, heads) in changes do check claim change heads

/-- A premise that the report names by a text of its own. -/
def Constructors : Change :=
  ⟨fun C => let H := ApplicationsReturnConstructors fun _ _ _ _ _ => True; H → C, fun _ c _ => c⟩

run_meta do
  check trees ``Changes.behindLet #["False"]
  check trees ``Constructors #["ApplicationsReturnConstructors"]
  -- Every other claim behind a `let` is one that certify does not classify, so it is not without premises either.
  for change in [``Changes.behindLet, ``Constructors] do
    if (← changed plain change).2.1.isSome then throwError "{plain} with {change} is classified"

/-! ## The conditions of a real claim on closure calls -/

/-- Every value is an object as soon as there is a call. -/
def AnyObject (call : SourceCalls) : Prop :=
  ∀ {name arguments state later result} (x : CertiLean.Runtime.Value),
    call name arguments state later result → x.IsObject

/-- Every call has the same value for all local variables. -/
def AnyLocals (call : SourceCalls) : Prop :=
  ∀ name arguments state later result, call name arguments state later result →
    ∀ x y : FVarId, later.read x = CertiLean.Runtime.State.read state y

/-- The state before a call is the one after it. -/
def SwappedLocals (call : SourceCalls) : Prop :=
  ∀ name arguments state later result, call name arguments later state result →
    ∀ x : FVarId, later.read x = CertiLean.Runtime.State.read state x

def OtherReady (_ : SourceCalls) : Prop :=
  ∀ other : SourceCalls, CertiLean.Runtime.ApplicationsKeepReady (MatchedApplyClosure other)
def OtherReadyBig (_ : SourceCalls) : Prop :=
  ∀ other : SourceCalls, CertiLean.Runtime.ApplicationsKeepReadyBig (MatchedApplyClosure other)
def OtherUnreached (_ : SourceCalls) : Prop :=
  ∀ other : SourceCalls, ApplicationsKeepUnreached (MatchedApplyClosure other)
def OtherShapes (_ : SourceCalls) : Prop :=
  ∀ other : SourceCalls, ApplicationsKeepFrameShapes (MatchedApplyClosure other)

/-- Every call returns with no room left. -/
def NoCall (call : SourceCalls) : Prop :=
  ∀ {name arguments state later result}, call name arguments state later result → state.next = 0

/-- `type` with the first leading hypothesis that is an instance of `template`, at one argument, replaced by
`other` at that argument, and the position of the hypothesis. -/
partial def exchange (template : Template) (other : Expr) (type : Expr) (position : Nat := 0) : Option (Expr × Nat) :=
  match type.consumeMData with
  | .forallE name domain body info =>
      match template.instance? domain with
      | some #[call] => some (.forallE name (other.beta #[call]) body info, position)
      | _ => (exchange template other body (position + 1)).map fun (body, position) =>
          (.forallE name domain body info, position)
  | _ => none

/-- The conditions of the claim `claim` on closure calls are `conditions`. For each of `exchanges`, a condition of the
claim, another one and its head, the claim with the other one in its place has one condition less, and the report
names the other one. -/
def checkConditions (claim : Name) (conditions : Array String) (exchanges : List (Template × Name × Name)) :
    MetaM Unit := do
  let env ← getEnv
  let info ← getConstInfo claim
  unless (unlistedPremises env claim info.type).isEmpty do
    throwError "the report names {unlistedPremises env claim info.type} for {claim}"
  let some runs ← closureRuns? info.type | throwError "{claim} has no hypothesis on closure calls"
  unless runs.conditions.qsort (· < ·) == conditions.qsort (· < ·) do
    throwError "the conditions of {claim} are {runs.conditions}"
  for (template, other, head) in exchanges do
    let some value := (← getConstInfo other).value? | throwError "no definition"
    let some (type, _) := exchange template value info.type | throwError "{claim} has no such condition"
    let some runs ← closureRuns? type | throwError "no hypothesis on closure calls with {other}"
    unless unlistedPremises env claim type == #[unlistedPremise ++ head.toString] &&
        runs.conditions.size + 1 == conditions.size do
      throwError "with {other} the report names {unlistedPremises env claim type}, conditions {runs.conditions}"

/-- The texts of the conditions `templates`. -/
def texts (templates : List Template) : Array String :=
  (callConditions.filterMap fun (template, text) =>
    if templates.any (·.pattern == template.pattern) then some text else none).toArray

/-- The splitter of `match n with | 0 => _ | k + 1 => _`: it subtracts before it applies an alternative. -/
def splitter : Name := ``CertiLean.Tactic.MatchSplitterTests.casesNat.certified.refines

run_meta do
  let shared : List (Template × Name × Name) := [
    (template% CallCondition.ReturnsObject, ``AnyObject, ``CertiLean.Runtime.Value.IsObject),
    (template% CallCondition.ReturnsObject, ``NoCall, ``Eq),
    (template% CallCondition.KeepsLocals, ``AnyLocals, ``Eq),
    (template% CallCondition.KeepsLocals, ``SwappedLocals, ``Eq)]
  let ready := (template% CallCondition.KeepsReady, ``OtherReady, ``CertiLean.Runtime.ApplicationsKeepReady)
  let big := (template% CallCondition.KeepsReadyBig, ``OtherReadyBig, ``CertiLean.Runtime.ApplicationsKeepReadyBig)
  let unreached := (template% CallCondition.KeepsUnreached, ``OtherUnreached, ``ApplicationsKeepUnreached)
  let shapes := (template% CallCondition.KeepsFrameShapes, ``OtherShapes, ``ApplicationsKeepFrameShapes)
  let first := shared ++ [ready, unreached, shapes]
  let second := shared ++ [big]
  -- The two claims have every condition of the report.
  unless callConditions.all fun (template, _) => (first ++ second).any (·.1.pattern == template.pattern) do
    throwError "a condition of the report has no claim here"
  checkConditions ``CertiLean.Tactic.ClosureSelfTailTests.AL.containsR.certified.refines (texts (first.map (·.1))) first
  checkConditions splitter ((texts (second.map (·.1))).push everyEntry) second

/-! ## The runs of closures in the runtime of every entry -/

/-- `type` with the first leading hypothesis `∀ entry entryHeap, CalleesRun …` (`entryRuns?`) changed by `change`, which
gets the body. -/
partial def exchangeEntry (change : Expr → Expr) (type : Expr) : Option Expr :=
  match type.consumeMData with
  | .forallE name domain body info =>
      match entryRuns? domain, domain.consumeMData with
      | some _, .forallE _ world (.forallE _ heap runs _) _ =>
          some (.forallE name (.forallE `entry world (.forallE `entryHeap heap (change runs) .default) .default) body info)
      | _, _ => (exchangeEntry change body).map (.forallE name domain · info)
  | _ => none

run_meta do
  let env ← getEnv
  let type := (← getConstInfo splitter).type
  let heap := mkConst ``CertiLean.Runtime.Heap
  -- The same claim with one argument of the runs, by its position, read at the entry heap.
  let atHeap (position : Nat) (runs : Expr) : Expr :=
    mkAppN runs.getAppFn (runs.getAppArgs.modify position fun argument =>
      .app (.lam `heap heap (argument.liftLooseBVars 0 1) .default) (.bvar 0))
  let changes : List (String × Array Name × (Expr → Expr)) := [
    ("the program", #[``CalleesRun], atHeap 0), ("the runtime", #[], atHeap 1),
    ("the projections", #[``CalleesRun], atHeap 2), ("the code", #[``CalleesRun], atHeap 3),
    ("the calls", #[``CalleesRun], atHeap 4),
    ("a hypothesis", #[``CalleesRun], fun runs => .forallE `h (mkConst ``True) (runs.liftLooseBVars 0 1) .default),
    ("a conjunction", #[``And], fun runs => mkApp2 (mkConst ``And) runs (mkConst ``False))]
  for (text, heads, change) in changes do
    let some changed := exchangeEntry change type | throwError "{splitter} has no runs at every entry"
    let found := unlistedPremises env splitter changed
    unless found == heads.map (unlistedPremise ++ ·.toString) do
      throwError "with {text} at every entry the report names {found}"

/-- `type` with the first leading hypothesis `∀ below, below ≤ depth → …` that is one on the runs of closures
(`runHypothesis?`) changed by `change`, which gets the bound and what follows it. -/
partial def exchangeNesting (change : Expr → Expr → Expr) (type : Expr) : Option Expr :=
  match type.consumeMData with
  | .forallE name domain body info =>
      match runHypothesis? domain, domain.consumeMData with
      | some _, .forallE _ nat (.forallE _ bound runs _) _ =>
          some (.forallE name (.forallE `below nat (change bound runs) .default) body info)
      | _, _ => (exchangeNesting change body).map (.forallE name domain · info)
  | _ => none

run_meta do
  let env ← getEnv
  let claim := ``CertiLean.Tactic.ClosureSelfTailTests.allTwice.certified.refines_reached
  let type := (← getConstInfo claim).type
  unless (unlistedPremises env claim type).isEmpty do throwError "the report names a premise of {claim}"
  let head := unlistedPremise ++ (``CertiLean.EndToEnd.RouteForeignClosuresAt).toString
  let implies (bound runs : Expr) : Expr := .forallE `h bound runs .default
  let changes : List (String × (Expr → Expr → Expr)) := [
    -- At every depth from the bound on.
    ("the reversed bound", fun bound runs => implies (mkApp2 (bound.stripArgsN 2) bound.appArg! (.bvar 0)) runs),
    ("no bound", fun _ runs => implies (mkConst ``True) runs),
    -- The calls of the bound itself at every depth below it.
    ("other calls", fun bound runs => match runs with
      | .app (.app rest (.app calls _)) below => implies bound (mkApp2 rest (.app calls (.lit (.natVal 0))) below)
      | _ => implies bound runs)]
  for (text, change) in changes do
    let some type := exchangeNesting change type | throwError "{claim} has no runs at each nesting depth"
    let found := unlistedPremises env claim type
    unless found == #[head] do throwError "with {text} the report names {found} for {claim}"

/-! ## Arguments of the function -/

/-- A type of arguments that no list of types has. -/
inductive Side where
  | left
  | right

/-- A function whose claim is about both arguments. -/
def pick (_ : Side) (_ : PLift False) : Bool := true

/-- A function of a type and a value of it. -/
def constOf {α : Type} (_ : α) : Bool := true

/-- Return claims about every call, and about every pair of the arguments. -/
def Calls : Prop := ∀ program function (side : Side) (no : PLift False),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (pick side no).toUInt8)
def Pairs : Prop := ∀ program function (pair : Side × PLift False),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (pick pair.1 pair.2).toUInt8)

/-- About every call, with variables that the function does not get. -/
def Beside : Prop := ∀ program function (pair : Side × PLift False) (side : Side) (_no : PLift False),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (pick side pair.2).toUInt8)

/-- A call in the type of another variable, and one in the arguments of the C function. -/
def InType : Prop := ∀ program function (side : Side) (no : PLift False), List (Fin (pick side no).toNat) →
  CertiLean.EndToEnd.Returns program function [] (.uint8 0)
def InArguments : Prop := ∀ program function (side : Side) (no : PLift False),
  CertiLean.EndToEnd.Returns program function [.uint8 (pick side no).toUInt8] (.uint8 0)

/-- A call of a function of every type at a type without a value. -/
def AtType : Prop := ∀ program function (no : PLift False),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (constOf no).toUInt8)

run_meta do
  let named (function claim : Name) (heads : Array Name) : MetaM Unit := do
    let some type := (← getConstInfo claim).value? | throwError "no definition"
    let found := unlistedPremises (← getEnv) (function ++ `certified.returns) type
    -- A certified claim fixes its function, so the report names a variable for it.
    unless found == (#[``Clight.Function] ++ heads).map (unlistedPremise ++ ·.toString) do
      throwError "{claim} is reported with {found}"
  named ``pick ``Calls #[]
  named ``pick ``Pairs #[]
  named ``pick ``Beside #[``Prod, ``PLift]
  named ``pick ``InType #[``Side, ``PLift]
  named ``pick ``InArguments #[``Side, ``PLift]
  named ``constOf ``AtType #[``PLift]

/-- Functions with arguments that depend on others, a proof of a condition among them, and one whose type is written with
a definition. -/
def addNonempty {α : Type} [Nonempty α] (x y : UInt8) : UInt8 := x + y + 3
def subProof {p : Prop} (_ : p) (x y : UInt8) : UInt8 := x - y
def apart (x y : UInt8) (_ : x ≠ y) : Bool := true
inductive Day where | mon | tue | wed deriving DecidableEq

#guard_msgs (drop all) in
certilean addNonempty
#guard_msgs (drop all) in
certilean subProof
#guard_msgs (drop all) in
certilean instDecidableEqDay

-- The report names no argument in the claims about them.
run_meta do
  let env ← getEnv
  for (function, claims) in [(``addNonempty, [`computes, `returns, `total]), (``subProof, [`computes, `returns, `total]),
      (``instDecidableEqDay, [`computes, `returnsAtCalls])] do
    for claim in claims do
      let claim := function ++ `certified ++ claim
      let found := unlistedPremises env claim (← getConstInfo claim).type
      unless found.isEmpty do throwError "{claim} is reported with {found}"

/-- A condition on two arguments, in claims about every two of them. -/
def Apart : Prop := ∀ program function (x y : UInt8) (h : x ≠ y),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (apart x y h).toUInt8)
def ApartPair : Prop := ∀ program function (pair : UInt8 × UInt8) (h : pair.1 ≠ pair.2),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (apart pair.1 pair.2 h).toUInt8)

/-- The same condition where nobody meets it, or only for some of the arguments, and a proof of a fixed proposition. -/
def ApartSame : Prop := ∀ program function (x : UInt8) (h : x ≠ x),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (apart x x h).toUInt8)
def ApartFixed : Prop := ∀ program function (y : UInt8) (h : 0 ≠ y),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (apart 0 y h).toUInt8)
def ApartOther : Prop := ∀ program function (x y z : UInt8) (h : x ≠ y) (_ : x ≠ z),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (apart x y h).toUInt8)
def OfFalse : Prop := ∀ program function (h : False),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (subProof h 0 0))

/-- Conditions on two arguments, one each, and the claim at one variable for both, where they exclude each other. -/
def twoProofs (p q : Prop) (_ : p) (_ : ¬ q) : UInt8 := 0
def TwoProofs : Prop := ∀ program function (p q : Prop) (h : p) (other : ¬ q),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (twoProofs p q h other))
def OneProposition : Prop := ∀ program function (p : Prop) (h : p) (other : ¬ p),
  CertiLean.EndToEnd.Returns program function [] (.uint8 (twoProofs p p h other))

run_meta do
  let named (function claim : Name) (heads : Array Name) : MetaM Unit := do
    let some type := (← getConstInfo claim).value? | throwError "no definition"
    let found := unlistedPremises (← getEnv) (function ++ `certified.returns) type
    unless found == (#[``Clight.Function] ++ heads).map (unlistedPremise ++ ·.toString) do
      throwError "{claim} is reported with {found}"
  named ``apart ``Apart #[]
  named ``apart ``ApartPair #[]
  named ``apart ``ApartSame #[``Ne]
  named ``apart ``ApartFixed #[``Ne]
  named ``apart ``ApartOther #[``Ne]
  named ``subProof ``OfFalse #[``False]
  named ``twoProofs ``TwoProofs #[]
  named ``twoProofs ``OneProposition #[`h, ``Not]

/-! ## Hypotheses that a premise with a text of its own states -/

/-- `type` with the first leading hypothesis that is an instance of `template` changed by `change`. -/
partial def changeInstance (template : Template) (change : Expr → Expr) (type : Expr) : Option Expr :=
  match type.consumeMData with
  | .forallE name domain body info =>
      if (template.instance? domain).isSome then some (.forallE name (change domain) body info)
      else (changeInstance template change body).map (.forallE name domain · info)
  | _ => none

/-- `type` with the first leading hypothesis that is an instance of `template` stated twice. -/
partial def twice (template : Template) (type : Expr) : Option Expr :=
  match type.consumeMData with
  | .forallE name domain body info =>
      if (template.instance? domain).isSome then
        some (.forallE name domain (.forallE name (domain.liftLooseBVars 0 1) (body.liftLooseBVars 0 1) info) info)
      else (twice template body).map (.forallE name domain · info)
  | _ => none

run_meta do
  let env ← getEnv
  -- A total claim over every base of the generated runtime.
  let total := ``CertiLean.Tactic.LineModuleTests.succByte.certified.total
  unless (claimReport env total).1 == some #[excludedPremise] do
    throwError "{total} is reported with {(claimReport env total).1}"
  -- A read of an object whose initializer reads statics: each hypothesis is stated once, a changed one is named.
  let claim := ``CertiLeanTest.Certify.OnceInitStatic.leastChar.certified.refines_static_closed
  let type := (← getConstInfo claim).type
  unless (unlistedPremises env claim type).isEmpty do
    throwError "{claim} is reported with {unlistedPremises env claim type}"
  let both (domain : Expr) : Expr := mkApp2 (mkConst ``And) domain (mkConst ``False)
  let everyName : Expr → Expr
    | .forallE name type (.forallE _ _ body _) info => .forallE name type (.forallE `h (mkConst ``True) body .default) info
    | domain => domain
  for (template, change) in [(template% StaticRead.Typed, both), (template% StaticRead.Stored, both),
      (template% StaticRead.Tagged, both), (template% StaticRead.Tagged, everyName)] do
    let some changed := changeInstance template change type | throwError "{claim} has no such hypothesis"
    unless unlistedPremises env claim changed == #[unlistedPremise ++ (``And).toString] do
      throwError "with a changed hypothesis {claim} is reported with {unlistedPremises env claim changed}"
  -- An object under another name than that of the cell.
  let otherName : Expr → Expr
    | .app object (.app value _) => .app object (.app value (toExpr `other))
    | domain => domain
  let some changed := changeInstance (template% StaticRead.Stored) otherName type | throwError "no such hypothesis"
  unless unlistedPremises env claim changed == #[unlistedPremise ++ (``CertiLean.Runtime.Value.IsObject).toString] do
    throwError "at another name {claim} is reported with {unlistedPremises env claim changed}"
  -- A second hypothesis of the same kind.
  for (template, head) in [(template% StaticRead.Typed, ``GeneratedValueType),
      (template% StaticRead.Stored, ``CertiLean.Runtime.Value.IsObject), (template% StaticRead.Tagged, ``And)] do
    let some changed := twice template type | throwError "{claim} has no such hypothesis"
    unless unlistedPremises env claim changed == #[unlistedPremise ++ head.toString] do
      throwError "with a hypothesis stated twice {claim} is reported with {unlistedPremises env claim changed}"
  -- The same hypotheses in front of another conclusion are named.
  let other ← mkArrow type (mkConst ``True)
  let swapped := type.replace fun e => if e.isAppOf ``CertiLean.EndToEnd.OnceCellsCallRefinesWarm then some (mkConst ``True) else none
  unless (unlistedPremises env claim swapped).size == 3 && (unlistedPremises env claim other).size == 1 do
    throwError "the hypotheses of {claim} in front of another conclusion are reported with {unlistedPremises env claim swapped}"

/-! ## Statements that are no claim from argument trees -/

/-- The claim from argument trees at one alternative of a `match`, and nothing at the other. -/
def Alternatives : Prop :=
  ∀ n : Nat, match n with
    | 0 => True
    | _ + 1 => ∀ program runtime ids primitives function declaration code,
      CertiLean.EndToEnd.CountedTreeRuns program runtime ids primitives function declaration code

run_meta do
  let some alternatives := (← getConstInfo ``Alternatives).value? | throwError "no definition"
  if (treesForm? (← getEnv) alternatives).isSome then
    throwError "one alternative of a match is read as the claim"

end CertiLeanTest.Certify.ClaimHypotheses
