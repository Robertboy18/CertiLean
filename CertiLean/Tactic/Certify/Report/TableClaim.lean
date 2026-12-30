/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Assumption
public meta import CertiLean.Contract.Rows.Domain
public meta import CertiLean.Simulation.Concrete.Closure.Locks

public import CertiLean.Assumption
public import CertiLean.Contract.Rows.Domain
public import CertiLean.Contract.Rows.Inline.Step
public import CertiLean.Simulation.Concrete.Closure.Locks
public import CertiLean.Source.Claim.ArrayCall
public import CertiLean.Source.Claim.CallFamily
public import CertiLean.Tactic.Certify.Report.Claim.ProcessDomain

/-!
# Claims for calls through a runtime table

Classify the statement that was checked. Borrowed number calls have a
separate theorem after a negative lookup rules out the consuming constructor.

A table (`Source.Model.CallTable`) gives each of its operations a source step, which may exist on a
part of the arguments only. `claimDomains` reads those restrictions off the tables that a statement
names (`claimTables`), for the operations that the code calls, so a new table or operation needs
no entry here. `rowDomains` reads them off the claim of an inline body that states a step of its own. These
functions are text: they prove nothing, and no verdict reads them.
-/

public meta section

namespace CertiLeanCertify

open Lean Meta
open CertiLean.Source.Model (CallTable)
open CertiLean.Tactic.Header.Inline (payloadPremise scalarPremise?)

/-- The premise of the claims with reads of a byte array (`EndToEnd.ByteArrayTied`). -/
def bytesPremise : String := payloadPremise "ByteArrayHeld" "every byte array"

/-- A local module uses the same memory invariant as one function on the
selected table. A table or header that cannot be read stays unclassified, and so does the claim of
an inline body whose tie has a condition that `Header.Inline.tieText?` cannot name. The conditions
of such a tie on the memory of the caller are the premises. -/
def tableClaim? (env : Environment) (name : Name) (args : Array Expr) (bytes : String) :
    Option (Array String × String) := do
  if name == ``CertiLean.Tactic.Header.Inline.RefinesLiteral then
    return (#[], "every program with the header body and its initialized C string literal, \
      at every runtime satisfying the body’s external contracts")
  if name == ``CertiLean.Tactic.Header.Inline.Refines then
    let (premises, ties) ← CertiLean.Tactic.Header.Inline.tieText? env (← args[1]?)
    let under := if ties.isEmpty then "" else s!", under {" and ".intercalate ties.toList}"
    return (premises, s!"every program containing the transcribed runtime body and its \
      callees, at every runtime with the data layers and the contracts of the external \
      functions that the body calls{under}")
  if name == `CertiLean.EndToEnd.ScalarTable.IndexedRefines then
    let kind ← args[0]?.bind (·.getAppFn.constName?)
    let layout ← match kind with
      | `CertiLean.Source.Model.ScalarKind.byte => some "byte array"
      | `CertiLean.Source.Model.ScalarKind.float => some "binary64 array"
      | _ => none
    return (#[← scalarPremise? kind], s!"EndToEnd.ScalarTable.withIndex with {layout} reads, checked Nat comparisons \
      and arithmetic, under the scalar array tie and the MPZ tie at the caller's word ghost")
  let (head, header) ← if name == `CertiLean.EndToEnd.RuntimeModuleRefines then do
      let head ← match args[0]?.bind (·.getAppFn.constName?) with
        | some `CertiLean.Source.Model.RuntimeTable.bytes => some `CertiLean.EndToEnd.ByteArrayModuleCallRefines
        | some `CertiLean.Source.Model.RuntimeTable.floats => some `CertiLean.EndToEnd.FloatCallRefines
        | some `CertiLean.Source.Model.RuntimeTable.ip => some `CertiLean.EndToEnd.IPRefines
        | some `CertiLean.Source.Model.RuntimeTable.writes => some `CertiLean.EndToEnd.ByteWriteRefines
        | some `CertiLean.Source.Model.RuntimeTable.numbers => some `CertiLean.EndToEnd.NumberCallRefines
        | some `CertiLean.Source.Model.RuntimeTable.scalars => some `CertiLean.EndToEnd.ScalarExportRefines
        | _ => none
      let header ← match args[1]?.bind (·.getAppFn.constName?) with
        | some `Bool.true => some ", with the generated projection helpers"
        | some `Bool.false => some ""
        | _ => none
      pure (head, header)
    else pure (name, "")
  let form (premises : Array String) (scope : String) := some (premises, scope ++ header)
  match head with
  | `CertiLean.EndToEnd.ByteArrayModuleCallRefines => form #[bytesPremise] bytes
  | `CertiLean.EndToEnd.IPRefines =>
      form #[payloadPremise "IPCall.Held" "every object that can be read as an address or as its text"]
        "EndToEnd.ipRuntime with the IPv4 and IPv6 parser and printer contracts, \
        under the address and string representations"
  | `CertiLean.EndToEnd.FloatCallRefines =>
      form #[← scalarPremise? `CertiLean.Source.Model.ScalarKind.float]
        "EndToEnd.floatCallRuntime with the contracts of lean_sarray_size, \
        lean_float_array_size, lean_float_array_fget and lean_float_array_uget on binary64 payloads, under the MPZ tie \
        at every ghost of the route and the scalar array tie"
  | `CertiLean.EndToEnd.ScalarExportRefines =>
      form #[] "EndToEnd.scalarExportRuntime with the contracts of lean_float_to_bits, \
        lean_float_of_bits, lean_float_isnan, lean_float_isfinite and lean_float_isinf and those of \
        lean_float32, at every ghost of the route"
  | `CertiLean.EndToEnd.ByteWriteRefines =>
      form #["ByteWrite.Tied caller"] "EndToEnd.byteWriteRuntime with byte array reads \
        including lean_byte_array_get on tagged indices, lean_mk_empty_byte_array \
        on successful allocation with a tagged capacity, and \
        the contracts of lean_byte_array_push and lean_byte_array_copy_slice on \
        unmarked buffers with tagged slice arguments, checked capacities and reference counts"
  | `CertiLean.EndToEnd.BorrowedNumbersRefine =>
      form #[] "EndToEnd.numberCallRuntime with the borrowed conversions, the trailing-zero \
        count and the hash functions of mixHash and mixHash32, under the MPZ tie at every ghost of \
        the route"
  | `CertiLean.EndToEnd.NumberCallRefines =>
      form #["NumberExternal.Counts (Number.consumes program) caller"]
        "EndToEnd.numberCallRuntime with the integer conversions, the trailing-zero count and \
        the hash functions of mixHash and mixHash32, under the MPZ tie and MPZ count agreement if \
        the unit defines lean_int_neg_succ_of_nat"
  | `CertiLean.EndToEnd.ExactCallRefines | `CertiLean.EndToEnd.ExactModuleCallRefines =>
      form #[] "EndToEnd.exactCallRuntime under the MPZ tie at the caller's word ghost, with \
        the big-number contracts for exact division on divisible inputs"
  | _ => none

/-- `k` at the body of the existentials of `e` (`Exists`), each bound as a local of its binder
name. -/
partial def underExists (e : Expr) (k : Expr → MetaM α) : MetaM α :=
  match e.consumeMData with
  | .app (.app (.const ``Exists _) _) (.lam name type body _) =>
      withLocalDeclD name type fun x => underExists (body.instantiate1 x) k
  | e => k e

/-- The conjuncts of the proposition `e`, left to right. -/
partial def conjuncts (e : Expr) : Array Expr :=
  match e.consumeMData.and? with
  | some (left, right) => conjuncts left ++ conjuncts right
  | none => #[e.consumeMData]

/-- The values of the locals `outputs` that the condition `c` fixes: `o = t` or `t = o` fixes `o`
to `t`, and `(o₁, o₂) = t` fixes `o₁` to `t.1` and `o₂` to `t.2`, for distinct locals of `outputs`
and a term `t` that names none of them; none for any other condition. -/
def outputValues? (outputs : Array FVarId) (c : Expr) : MetaM (Option (Array (FVarId × Expr))) := do
  let output? (e : Expr) : Option FVarId :=
    match e.consumeMData with
    | .fvar x => if outputs.contains x then some x else none
    | _ => none
  let names (e : Expr) := outputs.any e.containsFVar
  let some (_, left, right) := c.eq? | return none
  let fixes (side value : Expr) : MetaM (Option (Array (FVarId × Expr))) := do
    if names value then return none
    if let some x := output? side then return some #[(x, value)]
    if let some (_, _, first, second) := side.consumeMData.app4? ``Prod.mk then
      if let (some x, some y) := (output? first, output? second) then
        if x != y then
          return some #[(x, ← mkAppM ``Prod.fst #[value]), (y, ← mkAppM ``Prod.snd #[value])]
    return none
  if let some values ← fixes left right then return some values
  fixes right left

/-- The conditions of the proposition `e` on the inputs, with the locals `outputs` existentially
projected: propositions in the context of `e` whose conjunction is `∃ outputs, e` (up to the
binders of the existentials of `e` hoisted below). The conjuncts of `e` that name none of
`outputs` are conditions themselves; a conjunct that fixes an output (`outputValues?`) is dropped
and the value put for the output in the others; then the conjuncts that still name outputs are,
at the place of the first one, the conditions of the single one when it is a disjunction (the
disjunction of the conditions of its two sides, none when one side has none) or `∃ x : T, b` with
`T` free of `outputs` (the conditions of `b` under the existential, with the binder `x` kept when
they name it, `∃ x : T, c₁ ∧ … ∧ cₙ`, and dropped when they do not, where a binder that is a proof
adds its proposition `T` itself first, as the report prints no binder type), and otherwise the
one condition `∃ o₁ … oₖ, d₁ ∧ … ∧ dₘ` over the outputs they name. So no conjunct that names an
output is lost: at `Thunk.get`, the payload `.thunk (some r) closure` of a forced thunk, whose
cached value `r` is the result, stays a condition, `∃ result, o.payload = .thunk (some result)
closure ∧ …`. -/
partial def inputConditions (outputs : Array FVarId) (e : Expr) : MetaM (Array Expr) := do
  let all (cs : Array Expr) : Expr :=
    cs.pop.foldr (fun c rest => mkApp2 (mkConst ``And) c rest) cs.back!
  let mut outputs := outputs
  let mut items := conjuncts e
  repeat
    let mut found := none
    for (item, index) in items.zipIdx do
      if let some values ← outputValues? outputs item then
        found := some (index, values)
        break
    let some (index, values) := found | break
    items := (items.eraseIdxIfInBounds index).map fun c =>
      values.foldl (fun c (x, value) => c.replaceFVar (.fvar x) value) c
    outputs := outputs.filter fun x => !values.any (·.1 == x)
  let names (e : Expr) := outputs.any e.containsFVar
  let named := items.filter names
  let single (e : Expr) : MetaM (Array Expr) := do
    if let some (left, right) := e.app2? ``Or then
      let left ← inputConditions outputs left
      let right ← inputConditions outputs right
      if left.isEmpty || right.isEmpty then return #[]
      return #[mkApp2 (mkConst ``Or) (all left) (all right)]
    match e with
    | .app (.app (.const ``Exists _) type) (.lam name _ body _) =>
        if names type then return #[]
        withLocalDeclD name type fun x => do
          let inner ← inputConditions outputs (body.instantiate1 x)
          let proof := if (← isProp type) then #[type] else #[]
          if inner.isEmpty then return proof
          if inner.any (·.containsFVar x.fvarId!) then
            return proof.push (← mkAppM ``Exists #[← mkLambdaFVars #[x] (all inner)])
          return proof ++ inner
    | _ => return #[]
  let projected (_ : Unit) : MetaM Expr := do
    let body := all named
    outputs.foldrM (init := body) fun x body => do
      if body.containsFVar x then mkAppM ``Exists #[← mkLambdaFVars #[.fvar x] body]
      else return body
  let isSingle (e : Expr) : Bool :=
    (e.app2? ``Or).isSome ||
      match e with
      | .app (.app (.const ``Exists _) type) (.lam _ _ _ _) => !names type
      | _ => false
  let mut conditions := #[]
  let mut placed := false
  for c in items do
    if !names c then
      conditions := conditions.push c
    else if !placed then
      placed := true
      match named with
      | #[one] =>
        if isSingle one then conditions := conditions ++ (← single one)
        else conditions := conditions.push (← projected ())
      | _ => conditions := conditions.push (← projected ())
  return conditions

/-- The constants of the type `CallTable Op` that the statement `type` names, directly or in the
definitions of propositions, primitives and tables that it unfolds to, in the order of their names.
A family of tables (`RuntimeTable.table`) counts with each of its tables. -/
def claimTables (env : Environment) (type : Expr) : Array Name := Id.run do
  let follow := CertiLean.Assumption.importing env #[``CallTable]
  let mut seen : NameHashSet := {}
  let mut tables := #[]
  let mut pending := type.getUsedConstants
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    unless (env.getModuleIdxFor? name).all (follow[·.toNat]!) do continue
    let some (.defnInfo info) := env.find? name | continue
    if info.type.isAppOf ``CallTable then tables := tables.push name
    let result := info.type.getForallBody
    if result.isProp || result.isAppOf ``CallTable ||
        result.isConstOf ``CertiLean.Runtime.Primitives then
      pending := pending ++ info.value.getUsedConstants
  return tables.qsort fun a b => a.toString < b.toString

/-- The closed values of the type `type`, in the order of its constructors: those of an inductive
type without parameters and recursion whose constructors take arguments of such types only. The
error names any other type. -/
partial def closedValues (type : Expr) : MetaM (Array Expr) := do
  let type ← whnf type
  let .const name levels := type | throwError "the values of {type} cannot be listed"
  let some (.inductInfo info) := (← getEnv).find? name
    | throwError "the values of {type} cannot be listed"
  if info.isRec then throwError "the values of {type} cannot be listed"
  info.ctors.toArray.flatMapM fun constructor => complete (mkConst constructor levels)
where
  /-- The applications of `e` to closed values of the types of its arguments. -/
  complete (e : Expr) : MetaM (Array Expr) := do
    match ← whnf (← inferType e) with
    | .forallE _ domain _ _ =>
        (← closedValues domain).flatMapM fun argument => complete (mkApp e argument)
    | _ => return #[e]

/-- `e` with every `match` on a constructor replaced by its case. -/
def reduceMatchers (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => return match ← reduceMatcher? e with
    | .reduced e => .visit e
    | _ => .done e)

/-- The conditions of the source step `step` on the call, as text: `step` at the arguments
`arguments`, the state `state`, the state after the call `after` and the result `result`, unfolded,
and, under its leading existentials, its conditions with `after` and `result` existentially
projected (`inputConditions`: the shape of the argument list first, the conditions nested under a
later existential or a disjunction with their binders, and the conditions that still name an output
under one existential over them), with the abbreviations of the source model unfolded
(`Header.sourceAbbreviation`, with the case of the operation of each `match`), and with a
disjunction, and an existential before the last condition, in parentheses, so that their conjunction
reads as one. The definitions that `expands` selects are unfolded too. -/
def stepConditions (step : Expr) (expands : Name → Bool := fun _ => false) :
    MetaM (Array String) := do
  let env ← getEnv
  forallTelescope (← whnf (← inferType step)) fun binders _ => do
    let [arguments, state, after, result] ← binders.toList.mapM inferType | return #[]
    withLocalDeclD `arguments arguments fun arguments =>
    withLocalDeclD `state state fun state =>
    withLocalDeclD `after after fun after =>
    withLocalDeclD `result result fun result => do
      let unfolded ← whnf (mkAppN step #[arguments, state, after, result])
      underExists unfolded fun body => do
        let mut texts := #[]
        let conditions ← inputConditions #[after.fvarId!, result.fvarId!] body
        for (condition, index) in conditions.zipIdx do
          let shown ← ppExpr (← reduceMatchers (← deltaExpand condition fun name =>
            CertiLean.Tactic.Header.sourceAbbreviation env name || expands name))
          let open? := (condition.app2? ``Or).isSome ||
            (condition.isAppOfArity ``Exists 2 && index + 1 < conditions.size)
          texts := texts.push (if open? then s!"({shown})" else s!"{shown}")
        return texts

open CertiLean.Source.Model in
/-- The Lean constants of the calls at which other threads act (`CallFamily.concurrent`). -/
def concurrentCalls : List Name :=
  CallFamily.kinds.flatMap fun kind => (kind.all.filter kind.concurrent).map kind.name

/-- The domains of the source steps of the calls `names` in the tables `tables` (`CallTable`): for
each operation of a table whose Lean constant is in `names`, the conditions of its source step
`CallTable.Step` (`stepConditions`), as the text `name: c₁ ∧ … ∧ cₙ (T.Step)` for the table
`T.table`, with the definition of the step at the end, here `T.Step`; none for an operation with no such condition.
At a call where other threads act the conditions are about the state after their changes before the call, and
the text says so. A name in two tables is stated once, at
the first of them: the tables of the reads and of the writes of a byte array have the same step at
a read (`RuntimeTable.same_step_of_name`). The source model
has no step of the operation where they fail, so the claim says nothing about the runs that call
it there: in `ArrayOp.table` the step `Array.push` exists only on an array object with the
single-threaded count one and a free slot (`size < capacity`), the branch of `lean_array_push` that
writes in place, and a push on a shared or full array, which copies or grows it in C, has no source
step (in `ArrayOp.countedTable`, the table of the counted route, it has one);
`String.Pos.Raw.get'` only at a valid position that is not the end, a condition nested under the
existential of its proof; `Thunk.get` only at a forced thunk, whose payload holds the cached
value, the branch of `lean_thunk_get_own` that reads it, while an unforced thunk, which C forces,
has no source step; and `Int.trailingZeros` only below `2 ^ 64`, the range of its `size_t`. -/
private def tableDomainsUsing (tables names : Array Name) (extra : Name → Option String) :
    MetaM (Array String) := do
  let mut domains := #[]
  let mut stated : NameSet := {}
  for table in tables do
    let tableE := mkConst table
    let type ← inferType tableE
    for operation in ← closedValues type.appArg! do
      let name ← reduceEval (α := Name) (← mkAppM ``CallTable.name #[tableE, operation])
      if !names.contains name || stated.contains name then continue
      stated := stated.insert name
      let step ← mkAppM ``CallTable.Step #[tableE, operation]
      -- The definition that the table has as this step: `ArrayOp.Step`, or `ArrayOp.CountedStep`.
      let head := (← whnfHeadPred step fun e => return e.isAppOf ``CallTable.Step).getAppFn
      let origin := match head.constName? with
        | some (.str rest last) => s!"{rest.getString!}.{last}"
        | _ => s!"{table.getPrefix.getString!}.Step"
      let texts ← stepConditions step
      let moment := if concurrentCalls.contains name then
        ", at the state after the changes that other threads make before the call" else ""
      unless texts.isEmpty do
        let ordinary := s!"{" ∧ ".intercalate texts.toList} ({origin}{moment})"
        let cases := match extra name with
          | none => ordinary
          | some more => s!"({ordinary}) ∨ ({more})"
        domains := domains.push s!"{name}: {cases}"
  return domains

/-- The operation domains when the reader uses only the original runtime tables. -/
def tableDomains (tables names : Array Name) : MetaM (Array String) :=
  tableDomainsUsing tables names (fun _ => none)

/-- `tableDomains` at the table of the `Array`, `String` and `Thunk` calls. -/
def arrayDomains (names : Array Name) : MetaM (Array String) :=
  tableDomains #[``CertiLean.Source.Model.ArrayOp.table] names

/-- The condition of a claim on the locks of the thread, for code that calls a lock primitive (`Runtime.lockActs`). ISO
C++ gives such a call a meaning only when the thread keeps the lock protocol, and the memory does not show which locks
a thread holds. When the certificate has the theorem `locks` (`kept`), the lock calls of the code of the module keep the
protocol in every run that returns, and what is left is a condition on its caller and on the closures from outside,
whose lock calls the theorem does not see. What the threads have to do together, and that no lock is destroyed while a
thread holds it, is a condition in both cases. The source step of a lock call does not ask for any of this. -/
def lockDomain (kept : Bool) : String :=
  (if kept then
    "the lock protocol: in every run that returns, the lock calls of this module keep it (theorem locks) when the \
      thread holds none of the locks that they take. The theorem does not see the lock calls of a closure from \
      outside: each that the run applies has to keep the protocol and to leave the locks of the thread as they are"
  else
    "the lock protocol: the claim is about runs in which the thread takes no lock that it holds, except a recursive \
      one, and gives back, or waits with, only locks that it holds, each in the mode in which it took it. No theorem \
      says that this function keeps it") ++
  "; threads that wait with one condition variable at the same time use one lock, no thread ends while it holds a \
    lock, no lock is freed while a thread holds it, and no condition variable is freed while a thread waits with it"

/-- The domains of the calls `names` of a certified function whose refinement theorem is `refines`:
`tableDomains` at the tables that its statement names (`claimTables`), and `lockDomain` when one of the calls is a lock
primitive. -/
def claimDomainsUsing (refines : Name) (names : Array Name) (extra : Name → Option String) :
    MetaM (Array String) := do
  let env ← getEnv
  let some info := env.find? refines | return #[]
  let process := (ProcessScope.matched? info.type).isSome
  let ordinary := if process then names.filter (· != ``Task.get) else names
  let domains ← tableDomainsUsing (claimTables env info.type) ordinary extra
  let domains := if process then domains ++ ProcessScope.domains names else domains
  return if names.any fun name => (CertiLean.Runtime.lockAct? name).isSome then
    domains.push (lockDomain (env.contains (refines.modifyBase Name.getPrefix ++ `locks))) else domains

/-- The table and lock conditions in the absence of a supplementary reader. -/
def claimDomains (refines : Name) (names : Array Name) : MetaM (Array String) :=
  claimDomainsUsing refines names (fun _ => none)

/-- Whether a module of `Tactic.Header.Inline` defines the proposition `name`, such as
`ScalarArray.Written`: a condition of its steps that a reader of the report cannot look up. -/
def stepPredicate (env : Environment) (name : Name) : Bool :=
  (`CertiLean.Tactic.Header.Inline).isPrefixOf name &&
    (env.find? name).any (·.type.getForallBody.isProp)

/-- The task-manager branch of the three inline task declarations. A
synchronous successor checks one of the transferred objects at the time
of the calling thread's own step. Worker scheduling is outside that step. -/
def taskStartDomain (name : Name) (predecessor : Option String) : String :=
  let objects := if predecessor.isSome then "closure and predecessor" else "closure"
  let sync := match predecessor with
    | none => ""
    | some position =>
      s!" The sync byte is 0 or 1. With 1 the predecessor ({position} C argument) must be \
        counted and unfinished at this step (ForeignParam.Waits)."
  s!"{name}: the calling thread's registered ForeignCall.Step with a task manager. It consumes \
    a natural priority by SynchronousRelease, passes min(priority, UINT_MAX - 1) and \
    keep_alive = false, and transfers the {objects} by ShareRun. It creates a fresh pending \
    task with one shared reference.{sync} The step leaves worker choice, timing and the \
    closure result open. Other threads may complete the task before return (Task.Start.step)."

open CertiLean.Tactic.Header.Inline in
/-- The domain of `name` when its theorem `refines` is a claim of an inline body
(`Header.Inline.Refines`) that states a source step `S` of its own (`Step.of _ S _` or
`Step.given name S`), such as `ScalarGet.GetOrZero`: the text `name: c₁ ∧ … ∧ cₙ (S)` of the
conditions of the step (`stepConditions`), with the propositions unfolded that belong to it
(`stepPredicate`). For the calls of a function of an argument and a proof about it
(`Step.guarded`), the text `name: P (Step.guarded)` of the proposition `P` that the Lean function
asks. None for a step of a table or a primitive, whose domains `claimDomains` and
`Header.stepDomains` give, and for `Step.unary`, which takes every argument of the Lean function. -/
def rowDomains (refines name : Name) : MetaM (Array String) := do
  let env ← getEnv
  let some info := env.find? refines | return #[]
  forallTelescope info.type fun _ claim => do
    unless claim.isAppOfArity ``Refines 3 do return #[]
    let step := claim.getArg! 0
    let step := if step.isAppOfArity ``Step.of 3 || step.isAppOfArity ``Step.given 2 then
      step.getArg! 1 else step
    let some head := step.getAppFn.constName? | return #[]
    if [``CallTable.Step, ``CertiLean.Source.Model.Prim, ``Step.unary].contains head then return #[]
    if head == ``Task.Start.step && step.isAppOfArity head 1 then
      let kind ← whnf step.appArg!
      if kind.isConstOf ``Task.Start.spawn then return #[taskStartDomain name none]
      if kind.isAppOfArity ``Task.Start.link 1 then
        let successor ← whnf kind.appArg!
        if successor.isConstOf ``Task.Link.bind then return #[taskStartDomain name (some "first")]
        if successor.isConstOf ``Task.Link.map then return #[taskStartDomain name (some "second")]
    if head == ``Step.guarded then
      return ← forallBoundedTelescope (← inferType step.appArg!) (some 2) fun arguments _ => do
        let some proof := arguments[1]? | return #[]
        return #[s!"{name}: {← ppExpr (← inferType proof)} (Step.guarded)"]
    let texts ← stepConditions step (stepPredicate env)
    return if texts.isEmpty then #[] else
      #[s!"{name}: {" ∧ ".intercalate texts.toList} ({head.getString!})"]

end CertiLeanCertify
