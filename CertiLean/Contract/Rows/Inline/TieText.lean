/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.ObjectsTie
public import CertiLean.Contract.TaskPart
public import CertiLean.Contract.Rows.Inline.Claim
public import CertiLean.Tactic.Certify.Scalar.ArrayCall

/-!
# The tie of an inline claim, as text

A claim `Refines step tie code` holds from the memories in which `tie` holds, so a report has to say
what `tie` asks. `tieText?` reads this off the statement: it unfolds the tie down to the conditions
that the library names (`tieConditions`), and gives the text of each one. The text of a condition is
for the arguments that it has in the claims of modules, about the world, the state and the memory of
the caller (`condition?`). A tie with any other condition, or with one of these at other arguments,
has no text, and `Row.addRow` rejects its row.

The conditions fall in two groups, as for the claims of modules. The conditions on the memory of the
caller are premises. The tie of the big numbers (`MpzTied`), which only says what the ghost is,
belongs to the scope.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open Lean Meta

/-- The conditions of a tie that have a text. Every other definition in a tie is unfolded. -/
def tieConditions : List Name :=
  [``CompCert.V318.Concrete.Runtime.MpzTied, ``CompCert.V318.Concrete.Runtime.CountsReady,
    ``Certify.ArrayCall.ArrayTieAt, ``Certify.StringCall.StringTie, ``Certify.ThunkCall.ThunkTie,
    ``Certify.ByteArrayCall.PayloadTie, ``CompCert.V318.Concrete.Runtime.ObjectsTie,
    ``CompCert.V318.Concrete.Runtime.TasksHeld, `CertiLean.Tactic.Header.Inline.Task.Start.Shared,
    `CertiLean.Tactic.Header.Inline.StringPush.Storage]

/-- The conditions of the proposition `e` of a tie: its conjuncts, with `True → p` read as `p` and
the definitions unfolded that are not in `tieConditions`. `none` when a part has another form. -/
partial def conditionsOf? (env : Environment) (e : Expr) : Option (Array Expr) := do
  let e := e.consumeMData.headBeta
  if e.isConstOf ``True then return #[]
  if let some (left, right) := e.and? then
    return (← conditionsOf? env left) ++ (← conditionsOf? env right)
  if let .forallE _ premise conclusion _ := e then
    guard !conclusion.hasLooseBVars
    guard (premise.consumeMData.isConstOf ``True)
    return ← conditionsOf? env conclusion
  let .const name levels := e.getAppFn | none
  if name ∈ tieConditions then return #[e]
  let some (.defnInfo info) := env.find? name | none
  conditionsOf? env ((info.value.instantiateLevelParams info.levelParams levels).beta e.getAppArgs)

/-- The variables at which a report reads a tie: a ghost, an entry world, and the world, the state
and the memory of the caller. -/
def tieVariables : Array Expr :=
  #[`ghost, `entry, `caller, `state, `memory].map fun name => .fvar ⟨name⟩

/-- The conditions of the tie `tie`, at `tieVariables`. -/
def tieConditions? (env : Environment) (tie : Expr) : Option (Array Expr) :=
  conditionsOf? env (mkAppN tie tieVariables)

/-- The name of the condition `e` of a tie and its parameters: the arguments before the world, the
state and the memory of the caller, and for storage and big numbers before the ghost and the
entry world too. `none` when the condition is about another ghost, world, state or memory. -/
def condition? (e : Expr) : Option (Name × List Expr) := do
  let name ← e.getAppFn.constName?
  let about := if name == ``CompCert.V318.Concrete.Runtime.MpzTied ||
      name == `CertiLean.Tactic.Header.Inline.StringPush.Storage then tieVariables
    else tieVariables.extract 2 5
  let arguments := e.getAppArgs.toList
  let parameters := arguments.length - about.size
  guard (arguments.drop parameters == about.toList)
  return (name, arguments.take parameters)

/-- The parameters with which `ArrayCall.ArrayTie` reads the arrays of the heap: the strict reading,
and the count of the header of an object. -/
def arrayParameters? (env : Environment) : Option (List Expr) := do
  let .defnInfo info ← env.find? ``Certify.ArrayCall.ArrayTie | none
  let (_, parameters) ← condition? <| info.value.beta <|
    #[mkConst ``ObjectReading.strict] ++ tieVariables.extract 2 5
  return parameters

/-- A name without the namespaces that every name of a tie has. -/
def shortName (name : Name) : String :=
  let parts := name.components.map Name.toString
  let inner := parts.dropWhile
    ["CertiLean", "CompCert", "V318", "Concrete", "Runtime", "Tactic", "Certify", "Header", "Inline",
      "Source", "Model"].contains
  ".".intercalate (if inner.isEmpty then parts.getLast?.toList else inner)

/-- The text of a predicate on objects: its constant, with its arguments that are constants. -/
def predicateText? (e : Expr) : Option String := do
  let name ← e.getAppFn.constName?
  let arguments ← e.getAppArgs.toList.mapM fun a => shortName <$> a.constName?
  return " ".intercalate (shortName name :: arguments)

/-- The premise of a claim whose tie is `ByteArrayCall.PayloadTie held`: the objects `what` of the
caller are at their blocks. The relation of the two states does not give this. -/
def payloadPremise (held what : String) : String :=
  s!"PayloadTie {held} caller ({what} is at its block)"

/-- The premise of a claim that reads the scalar arrays of the kind named `kind`
(`ScalarArrayCall.Held`). -/
def scalarPremise? (kind : Name) : Option String :=
  match kind with
  | ``Source.Model.ScalarKind.byte =>
    some (payloadPremise "(ScalarArrayCall.Held .byte)" "every byte array")
  | ``Source.Model.ScalarKind.float =>
    some (payloadPremise "(ScalarArrayCall.Held .float)" "every FloatArray")
  | _ => none

/-- The caller premise shared by the counted route and the owning task read. -/
def taskPremise : String :=
  "TasksHeld caller (every task and every promise that is not persistent has its header \
    and its words at its block, a task without a value and a thunk can be written there, and every array, \
    thunk, reference and external object that is not persistent lies in a block of malloc)"

/-- What a report says of the tie of a claim: the premises on the memory of the caller, and the ties
that belong to the scope. `none` for a tie with a condition that has no text. -/
def tieText? (env : Environment) (tie : Expr) : Option (Array String × Array String) := do
  let mut premises := #[]
  let mut scope := #[]
  for condition in ← tieConditions? env tie do
    match ← condition? condition with
    | (``CompCert.V318.Concrete.Runtime.MpzTied, []) =>
      scope := scope.push "the MPZ tie at every ghost of the route"
    | (``CompCert.V318.Concrete.Runtime.CountsReady, [headroom]) =>
      guard (headroom.nat? == some 0)
      premises := premises.push "CountsReady caller"
    | (``Certify.ArrayCall.ArrayTieAt, parameters) =>
      guard (some parameters == arrayParameters? env)
      premises := premises.push "ArrayCall.ArrayTie caller"
    | (``Certify.StringCall.StringTie, [reading]) =>
      guard (reading.isConstOf ``ObjectReading.strict)
      premises := premises.push "StringCall.StringTie caller"
    | (``Certify.ThunkCall.ThunkTie, []) => premises := premises.push "ThunkCall.ThunkTie caller"
    | (``Certify.ByteArrayCall.PayloadTie, [held]) =>
      guard (held.isAppOfArity ``Certify.ScalarArrayCall.Held 1)
      premises := premises.push (← scalarPremise? (← held.appArg!.constName?))
    | (``CompCert.V318.Concrete.Runtime.TasksHeld, []) => premises := premises.push taskPremise
    | (`CertiLean.Tactic.Header.Inline.StringPush.Storage, []) =>
      scope := scope.push "the MPZ tie at every ghost of the route"
      premises := premises.push "StringPush.Storage caller (a code map for closures, \
        ReleasedObjects, scalar headers, array, thunk and string representations, \
        string capacities and writable storage for nonpersistent strings)"
    | (`CertiLean.Tactic.Header.Inline.Task.Start.Shared, []) =>
      premises := premises.push "Task.Start.Shared caller (a code map for the closures and a \
        framed headed MPZ ghost of the counted route, ReleasedObjects, scalar payload headers \
        and writable references)"
      premises := premises.push taskPremise
    | (``CompCert.V318.Concrete.Runtime.ObjectsTie, [good]) =>
      premises := premises.push s!"ObjectsTie ({← predicateText? good}) caller"
    | _ => none
  return (premises, scope)

/-- The tie `tie` of a member of a family, with the definitions unfolded that choose it by the
member: `NatArith.tie .mod` is `Counted`. The arguments are reduced to constructors. -/
partial def headTie (tie : Expr) : MetaM Expr := do
  let tie ← whnfCore tie
  let tie := mkAppN tie.getAppFn (← tie.getAppArgs.mapM whnfR)
  if tie.getAppFn.constName?.getD .anonymous ∈ tieConditions then return tie
  match ← unfoldDefinition? tie with
  | some unfolded =>
    let unfolded ← whnfCore unfolded
    if unfolded.isLambda then return tie else headTie unfolded
  | none => return tie

end CertiLean.Tactic.Header.Inline
