/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Base.Attempt
import CertiLean.Base.AuxLemma
import CertiLean.Base.CheckedOnce
import CertiLean.Tactic.Certify.Bridge
import CertiLean.Base.Heartbeats
import CertiLean.Base.KernelBlockers

/-!
# Kernel evaluation helpers

`kernel_rfl` closes a goal `a = b` by sending `Eq.refl a : a = b` to the
kernel, which decides the equation by its own definitional unfolding. It is
`decide +kernel` for equations whose type has no `Decidable` instance. The
elaborator's `rfl` refuses irreducible definitions such as the transparent
emitter's well-founded recursions; the kernel unfolds them.

`kernel_eval name : type := term` evaluates `term` with the interpreter,
defines `name` as the resulting constructor term, and proves `name_eq :
term = .ok name` (or `= some name`, or `= name`) by the kernel. Later proofs
can then rewrite a computed value to a literal that `simp` can take apart.
When the value is a structure with two or more large fields (see the option
`kernel_eval.splitSize`), the equation is proved partwise: one theorem
`name_eq._proof_<k>`, checked by the kernel, per field (and one that the
computation succeeds), joined into `name_eq` by congruence. Each part states
its field against a new definition `name._part_<k>` holding that field of the
literal, and `name._part_<k>_eq : name._part_<k> = proj name`, also checked by
the kernel, links it to the projection of `name`. A checker that re-runs the
evaluation (such as an importer into another prover) then checks one field at a
time against a literal instead of one conversion over the whole value, and
compares each literal field with the field of `name` in a theorem of its own,
with no evaluation. A large field that is a list literal with more entries than
the option `kernel_eval.blockSize` is stated in blocks of that many entries in
the same way, `name_eq._proof_<k> : ((proj …).drop n).take b = name._part_<k>`,
with a part `(proj …).drop N = []` for its length `N`, and one link
`name._blocks_<k>_eq` per such field joins the blocks to the projection of
`name`, so the checker compares one block at a time. Each part
reduces the term again, so when the parts do not fit in `maxHeartbeats` (a term
that is costly to reduce and cheap to compare) they are dropped for the parts
without blocks, and those for the one equation, and a computation in
`Except ε α` above `Type` has the one equation.
`kernel_value` is the older form of the same command: it compiles `name` and
calls the equation `name.eq`; it is kept for its existing users.

Both produce ordinary declarations checked by the kernel; no axiom is
involved.

`okValue` names the value of a computation that the kernel has shown to
succeed, `eq_okValue` is the corresponding equation, and
`eq_ok_of_okValue_eq` turns an equation for that value into one for the
computation, with no axiom.

The module also exports `check_bridge` (from `Tactic.Certify.Bridge`), so the
end-to-end source modules, which import this one, can check their recordings
without a new import: a module's direct imports appear in the header of the C
file Lean emits for it.
-/

namespace CertiLean.EndToEnd

open Lean Meta Elab Tactic Command

/-- `mkAuxLemma` with asynchronous checking off and a heartbeat count of its own
(`withOwnHeartbeats`): the kernel's allocations do not count toward the elaboration's limit, except
under certify's limits (`Tactic.Certify.checksCount`). When the kernel rejects the lemma, the state is
the one before the call (`Tactic.Certify.attemptOr`): Lean keeps a rejected theorem as an axiom, and no
such constant stays. -/
def mkAuxLemmaSync (levelParams : List Name) (type value : Expr) : MetaM Name :=
  Prod.fst <$> withOwnHeartbeats (withOptions (Elab.async.set · false) <|
    Tactic.Certify.attemptOr (mkAuxLemma levelParams type value) throw)

/-- Close `a = b` by kernel definitional equality. The kernel checks this equation here, also when the file
has a lemma with the same statement (`withoutFileLemmas`). -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  if type.hasMVar || type.hasFVar then
    throwError "kernel_rfl: the goal must be closed{indentExpr type}"
  let some (_, lhs, _) := type.eq?
    | throwError "kernel_rfl: the goal is not an equation{indentExpr type}"
  let proof ← mkEqRefl lhs
  let levels := (collectLevelParams {} type).params
  let lemmaName ← withoutFileLemmas (mkAuxLemmaSync levels.toList type proof)
  goal.assign (mkConst lemmaName (levels.toList.map .param))
  replaceMainGoal []

/-- The messages of the kernel's limits, its deterministic timeout and its deep recursion, which
`addDecl` throws as ordinary errors (`throwKernelException`), not as runtime ones. -/
def kernelLimitMessages : IO (List String) :=
  [Kernel.Exception.deterministicTimeout, .deepRecursion].mapM (·.toMessageData {} |>.toString)

/-- The text of `message` when it is text only, under its contexts, as the kernel's limits are; none
for a message with terms, which is not rendered. -/
private partial def plainText? : MessageData → Option String
  | .withContext _ message | .withNamingContext _ message => plainText? message
  | .ofFormatWithInfos { fmt := .text text, .. } => some text
  | _ => none

/-- Whether `error` is one of the kernel's limits (`kernelLimitMessages`). -/
def isKernelLimit (error : Exception) : IO Bool := do
  let .error _ message := error | return false
  let some text := plainText? message | return false
  return (← kernelLimitMessages).contains text

/-- The shape of the term that `kernel_eval` evaluates. -/
inductive ResultShape where
  /-- `Except ε α`: the literal is the value of `.ok`. -/
  | except
  /-- `Option α`: the literal is the value of `some`. -/
  | option
  /-- `α` itself. -/
  | plain

/-- The quoted value of a successful computation, or a description of its failure. -/
def quoteExcept {ε : Type u} {α : Type v} [ToExpr α] (describe : ε → String) :
    Except ε α → Except String Expr
  | .ok value => .ok (toExpr value)
  | .error error => .error (describe error)

/-- The quoted value of `some`, or a failure for `none`. -/
def quoteOption {α : Type v} [ToExpr α] : Option α → Except String Expr
  | some value => .ok (toExpr value)
  | none => .error "none"

/-- The quoted value. -/
def quotePlain {α : Type v} [ToExpr α] (value : α) : Except String Expr :=
  .ok (toExpr value)

/-- `addDecl` with asynchronous checking off and a heartbeat count of its own
(`withOwnHeartbeats`): the kernel's allocations do not count toward the elaboration's limit, except
under certify's limits (`Tactic.Certify.checksCount`), where the check counts toward the limit, does
not start once it is spent, has a share of what is left of it for its steps (`kernelStepLimit`),
and is followed by a check of it. A decision checks a declaration once from the same constants
(`Tactic.Certify.checkedOnce`). -/
def addDeclSync (decl : Declaration) : CoreM Unit :=
  Tactic.Certify.checkedOnce (.declaration decl) () <|
    discard <| withOwnHeartbeats <| withOptions (Elab.async.set · false) (addDecl decl)

/-- `addAndCompile` with the check of `addDeclSync`. -/
def addAndCompileSync (decl : Declaration) : CoreM Unit :=
  Tactic.Certify.checkedOnce (.compiled decl) () do
    addDeclSync decl
    compileDecl decl

/--
`addDecl` with asynchronous checking off and a heartbeat count of its own
(`withOwnHeartbeats`), returning the heartbeats the check allocated, in the
thousands that `maxHeartbeats` counts: 0 for a check that the decision made before
(`Tactic.Certify.checkedOnce`).
-/
def addDeclHeartbeats (decl : Declaration) : CoreM Nat :=
  Tactic.Certify.checkedOnce (.declaration decl) 0 do
    let ((), heartbeats) ← withOwnHeartbeats <| withOptions (Elab.async.set · false) (addDecl decl)
    return heartbeats / 1000

/--
The shape of `term`'s type against the literal's type `type`, the expression
that quotes `term`'s value as `Except String Expr`, and the right side of the
equation to prove for a literal `literal`.
-/
def quotation (type term : Expr) :
    MetaM (ResultShape × Expr × (Expr → MetaM Expr)) := do
  let termType ← whnfR (← inferType term)
  let describeError (ε : Expr) : MetaM Expr := do
    match ← trySynthInstance (← mkAppM ``Repr #[ε]) with
    | .some _ =>
        withLocalDeclD `error ε fun error => do
          mkLambdaFVars #[error] (← mkAppM ``reprStr #[error])
    | _ => return .lam `error ε (toExpr "error") .default
  if termType.isAppOfArity ``Except 2 then
    if ← isDefEq termType.appArg! type then
      let describe ← describeError termType.appFn!.appArg!
      return (.except, ← mkAppM ``quoteExcept #[describe, term],
        fun literal => mkAppOptM ``Except.ok #[termType.appFn!.appArg!, type, literal])
  if termType.isAppOfArity ``Option 1 then
    if ← isDefEq termType.appArg! type then
      return (.option, ← mkAppM ``quoteOption #[term], fun literal => mkSome type literal)
  unless ← isDefEq termType type do
    throwError "kernel_eval: the term has type{indentExpr termType}\nwhich is not \
      {type}, Except _ {type} or Option {type}"
  return (.plain, ← mkAppM ``quotePlain #[term], pure)

/--
The interpreter's value of `quoted`, an expression of type `Except String Expr`
such as the second component of `quotation type term`.
-/
def evalQuoted (quoted : Expr) : MetaM (Except String Expr) := do
  unsafe evalExpr (Except String Expr)
    (← mkAppM ``Except #[mkConst ``String, mkConst ``Expr]) quoted

/--
A definition of the current module that `reuse` accepts and whose type is
`type` and value `value`, if there is one.
-/
def localDefinition? (reuse : Name → Bool) (type value : Expr) : CoreM (Option Name) := do
  return (← getEnv).constants.foldStage2 (s := none) fun found name info =>
    found <|> match info with
      | .defnInfo definition =>
          if reuse name && definition.type == type && definition.value == value then some name
          else none
      | _ => none

/-- The successful value of a computation known to succeed. -/
def okValue {ε α : Type} : (result : Except ε α) → result.isOk = true → α
  | .ok value, _ => value

/-- A computation that succeeds is `.ok` of its `okValue`. -/
theorem eq_okValue {ε α : Type} (result : Except ε α)
    (succeeds : result.isOk = true) :
    result = .ok (okValue result succeeds) := by
  cases result with
  | ok => rfl
  | error => simp [Except.isOk, Except.toBool] at succeeds

/--
A computation whose successful value is `value` is `.ok value`. The proof is a
match on the computation, so it uses no axiom.
-/
theorem eq_ok_of_okValue_eq {ε α : Type} {result : Except ε α}
    {succeeds : result.isOk = true} {value : α}
    (computes : okValue result succeeds = value) : result = .ok value :=
  match result, succeeds, computes with
  | .ok _, _, computes => congrArg Except.ok computes

/--
A list from position `n` is the block of its `b` entries from `n` followed by the
list from position `b + n`: one step of the join of a list field stated in
blocks (`addEquation`). The proof is a structural recursion with no axiom (core's
`List.drop_drop` uses `propext`).
-/
theorem drop_eq_append_of_take {α : Type u} {block rest : List α} :
    ∀ {l : List α} {n b : Nat}, (l.drop n).take b = block → l.drop (b + n) = rest →
      l.drop n = block ++ rest
  | l, 0, b, hblock, hrest => by
      subst hblock
      subst hrest
      exact (List.take_append_drop b l).symm
  | [], _ + 1, b, hblock, hrest => by
      subst hblock
      subst hrest
      cases b <;> rfl
  | _ :: l, n + 1, _, hblock, hrest => drop_eq_append_of_take (l := l) (n := n) hblock hrest

/--
The size, in distinct expression objects, from which `kernel_eval` counts a
field of its value as large. A value that is a structure literal with two or
more large fields gets one kernel-checked equation per field (see
`addEquation`); `0` keeps one equation for the whole value.
-/
register_option kernel_eval.splitSize : Nat := {
  defValue := 4096
  descr := "kernel_eval: the size (distinct expression objects) from which a field of the \
    value counts as large; a structure value with two or more large fields is proved one \
    field at a time (0: never)" }

/--
The structure literal `S.mk params fields` when `S` is a structure whose fields
are data (not proofs) whose types do not depend on earlier fields: the
structure, its universe levels, its parameters and its fields.
-/
def structureLiteral? (literal : Expr) :
    MetaM (Option (Name × List Level × Array Expr × Array Expr)) := do
  let .const ctorName us := literal.getAppFn | return none
  let some (.ctorInfo ctor) := (← getEnv).find? ctorName | return none
  unless isStructure (← getEnv) ctor.induct do return none
  let args := literal.getAppArgs
  unless args.size == ctor.numParams + ctor.numFields do return none
  let params := args[:ctor.numParams].toArray
  let fields := args[ctor.numParams:].toArray
  let ctorType ← instantiateForall (← instantiateTypeLevelParams ctor.toConstantVal us) params
  let independent ← forallTelescopeReducing ctorType fun xs _ => do
    for h : i in [0:xs.size] do
      let type ← inferType xs[i]
      if (← isProp type) || xs[:i].toArray.any (type.containsFVar ·.fvarId!) then return false
    return true
  return if independent then some (ctor.induct, us, params, fields) else none

/--
`structureLiteral? literal` when `splitSize` is positive and at least two of
the fields have `splitSize` or more distinct expression objects
(`Expr.numObjs`), and `none` otherwise.
-/
def splitFields? (splitSize : Nat) (literal : Expr) :
    MetaM (Option (Name × List Level × Array Expr × Array Expr)) := do
  if splitSize == 0 then return none
  let some found@(_, _, _, fields) ← structureLiteral? literal | return none
  let mut large := 0
  for field in fields do
    if (← field.numObjs) ≥ splitSize then large := large + 1
  return if large ≥ 2 then some found else none

/--
The number of entries in a block of `kernel_eval`'s partwise equations: a field
part whose literal is a list of `kernel_eval.splitSize` or more distinct
expression objects with more entries than this is stated one block of this many
entries at a time (see `addEquation`); `0` keeps one part per field.
-/
register_option kernel_eval.blockSize : Nat := {
  defValue := 10
  descr := "kernel_eval: the number of entries in a block: a large list field of a partwise \
    equation with more entries is proved one block at a time (0: never)" }

/--
The universe level, the type of the entries and the entries of `literal` when
it is a list literal, a spine of `List.cons` that ends in `List.nil`.
-/
def listLiteral? (literal : Expr) : Option (Level × Expr × Array Expr) := Id.run do
  let mut entries := #[]
  let mut rest := literal
  while rest.isAppOfArity ``List.cons 3 do
    entries := entries.push rest.appFn!.appArg!
    rest := rest.appArg!
  match rest with
  | .app (.const ``List.nil [u]) type => return some (u, type, entries)
  | _ => return none

/--
A proof of `value = S.mk params (S.f₁ value) … (S.fₙ value)` for the structure
`S` (`induct`), by cases on `value`: no reduction of `value` is involved.
-/
def structureEta (induct : Name) (us : List Level) (params : Array Expr) (value : Expr) :
    MetaM Expr := do
  let env ← getEnv
  let some info := getStructureInfo? env induct
    | throwError "kernel_eval: {induct} is not a structure"
  let ctor := (getStructureCtor env induct).name
  let goal ← withLocalDeclD `value (← inferType value) fun x => do
    let fields ← info.fieldNames.mapM (mkProjection x ·)
    mkForallFVars #[x] (← mkEq x (mkAppN (.const ctor us) (params ++ fields)))
  let proof ← mkFreshExprMVar goal
  let (xs, goal) ← proof.mvarId!.intros
  for subgoal in ← goal.cases xs[0]! do subgoal.mvarId.refl
  return mkApp (← instantiateMVars proof) value

/--
A proof of `value = target`, where `target` unfolds to `literal`: the theorem
`addPart value target` when `literal` does not split (`splitFields?`), and
otherwise the structure eta rules of `value` and `target` joined by congruence
over one such proof per field, recursively.
-/
partial def partwiseProof (splitSize : Nat) (addPart : Expr → Expr → TermElabM Expr)
    (value target literal : Expr) : TermElabM Expr := do
  let some (induct, us, params, fields) ← splitFields? splitSize literal
    | addPart value target
  let some info := getStructureInfo? (← getEnv) induct
    | throwError "kernel_eval: {induct} is not a structure"
  let ctor := (getStructureCtor (← getEnv) induct).name
  let mut congruence ← mkEqRefl (mkAppN (.const ctor us) params)
  for name in info.fieldNames, field in fields do
    let fieldProof ← partwiseProof splitSize addPart (← mkProjection value name)
      (← mkProjection target name) field
    congruence ← mkCongr congruence fieldProof
  mkEqTrans (← mkEqTrans (← structureEta induct us params value) congruence)
    (← mkEqSymm (← structureEta induct us params target))

/--
Prove `equationName : equation`, where `equation` is `term = .ok value`,
`term = some value` or `term = value` (by `shape`) and `value` is a constant
whose definition is `literal`. When `literal` does not split
(`splitFields? splitSize`), or `term : Except ε α` lies above `Type` (the
universe of `okValue` and `eq_ok_of_okValue_eq`), the proof is `Eq.refl term`.
Otherwise it is assembled from `equationName._proof_1 : term.isOk = true` (or
`term.isSome = true`; there is none for `plain`) and one theorem
`equationName._proof_<k>` per field of `literal` (recursively, per field of a
field that splits), each proved by `Eq.refl` of its left side and checked by
the kernel on its own, so a wrong value is rejected at the first field that
differs. The right side of each is a new definition `value._part_<k>`, whose
value is that field of `literal` (noncomputable, checked by the kernel when it
is added), and `value._part_<k>_eq : value._part_<k> = proj value` (by
`Eq.refl`, the comparison of the field of `literal` with the field of `value`'s
definition, with no reduction of `term`) turns it into the projection of
`value` that the congruence joins. A rejected equation leaves the environment
as it was (the new definitions included).

A field whose literal is a list (`listLiteral?`) of `splitSize` or more
distinct expression objects with more entries than the option
`kernel_eval.blockSize` (`b`, read from the options; `0` turns blocks off) is
stated in blocks instead, so a wrong value is rejected at the first block that
differs: for the block of `b` entries from entry `n` (the last block holds the
entries left), the part `equationName._proof_<k> : ((proj …).drop n).take b =
value._part_<k>`, whose right side is a new definition of the block's entries,
as above; then the part `(proj …).drop N = []` for the `N` entries of the
field; and one link `value._blocks_<k₀>_eq : value._part_<k₀> ++ (… ++
(value._part_<k> ++ [])) = proj value` (by `Eq.refl`, with no reduction of
`term`), where `k₀` is the field's first part. The field's proof is
`List.drop_zero` followed by one `drop_eq_append_of_take` per block and the
link, with no axiom.

Each part makes the kernel reduce `term` again, so the parts cost about one
reduction of `term` each, where the one equation costs one in all. The parts
are dropped (the environment is restored) when they do not fit in
`maxHeartbeats`: before each part after the first, when the heartbeats used so
far (the kernel's on the parts included) and the cheapest part so far for each
part left exceed it, and when a part
runs out of heartbeats or recursion depth, the elaboration's or the kernel's
(`isKernelLimit`). Parts with blocks are then tried
again without blocks (one part per field), and parts without blocks give way to
the one equation `Eq.refl term`. The heartbeats of the dropped parts do not
count against the next try, which gets the budget it has without them, but
under `certified.sharedHeartbeats`, where the next try has what is left of the
one budget (`skipHeartbeats`), the kernel's on the parts included. Returns
the heartbeats the kernel used on all of them (dropped parts included), in the
thousands that `maxHeartbeats` counts.
-/
def addEquation (splitSize : Nat) (shape : ResultShape) (equationName : Name)
    (term equation : Expr) (value : Name) (literal : Expr) : TermElabM Nat := do
  let addTheorem (name : Name) (type proof : Expr) : TermElabM Nat :=
    addDeclHeartbeats <| .thmDecl { name, levelParams := [], type, value := proof }
  let env ← getEnv
  let whole : TermElabM Nat := do
    try addTheorem equationName equation (← mkEqRefl term)
    catch error =>
      setEnv env
      throw error
  let covered ← match shape with
    | .except => do
        let level ← instantiateLevelMVars (← getLevel (← inferType term))
        pure (level.normalize == Level.one)
    | _ => pure true
  if !covered || (← splitFields? splitSize literal).isNone then return ← whole
  -- the fields that `partwiseProof` proves on their own, in the order of its parts
  let successParts := if shape matches .plain then 0 else 1
  let mut leaves := #[]
  let mut pending := #[literal]
  while !pending.isEmpty do
    let next := pending.back!
    pending := pending.pop
    match ← splitFields? splitSize next with
    | some (_, _, _, fields) => pending := pending ++ fields.reverse
    | none => leaves := leaves.push next
  -- the entries of each of them that is a list literal of `splitSize` or more objects
  let mut lists := #[]
  for leaf in leaves do
    lists := lists.push <| if (← leaf.numObjs) ≥ splitSize then listLiteral? leaf else none
  let blockSize := kernel_eval.blockSize.get (← getOptions)
  let blocked := blockSize != 0 && lists.any fun found? =>
    found?.any fun (_, _, entries) => entries.size > blockSize
  let initHeartbeats := (← readThe Core.Context).initHeartbeats
  let start ← IO.getNumHeartbeats
  let heartbeats ← IO.mkRef (0 : Nat)
  let dropped ← IO.mkRef false
  let split (blockSize : Nat) : TermElabM Nat := do
    -- the first entry and the length of each block of each field (none: one part)
    let blocks := lists.map fun found? => match found? with
      | some (_, _, entries) =>
          if blockSize == 0 || entries.size ≤ blockSize then #[]
          else ((List.range ((entries.size + blockSize - 1) / blockSize)).map fun i =>
            (i * blockSize, min blockSize (entries.size - i * blockSize))).toArray
      | none => #[]
    -- one part per field, or one per block and one for the length
    let count := blocks.foldl (fun count ranges => count + ranges.size + 1) successParts
    let parts ← IO.mkRef (0 : Nat)
    let ownEarlier ← ownHeartbeatsSoFar
    let fields ← IO.mkRef (0 : Nat)
    let cheapest ← IO.mkRef (none : Option Nat)
    -- the number of the next part, once the parts left are seen to fit in `maxHeartbeats`
    let nextPart : TermElabM Nat := do
      let k ← parts.modifyGet fun k => (k + 1, k + 1)
      if let some least ← cheapest.get then
        let context ← readThe Core.Context
        -- with the parts that have heartbeat counts of their own (`addDeclHeartbeats`)
        let used := (← IO.getNumHeartbeats) - context.initHeartbeats +
          ((← ownHeartbeatsSoFar) - ownEarlier)
        if context.maxHeartbeats != 0 &&
            used + (count + 1 - k) * least * 1000 > context.maxHeartbeats then
          dropped.set true
          throwError "kernel_eval: the {count} parts of {equationName} do not fit in \
            maxHeartbeats"
      return k
    -- the part `equationName._proof_<k> : lhs = rhs`, by `Eq.refl lhs`
    let addProof (k : Nat) (lhs rhs : Expr) : TermElabM Expr := do
      let name := equationName ++ Name.mkSimple s!"_proof_{k}"
      let used ← addTheorem name (← mkEq lhs rhs) (← mkEqRefl lhs)
      heartbeats.modify (· + used)
      cheapest.modify fun least => some ((least.getD used).min used)
      return mkConst name
    -- the new noncomputable definition `value._part_<k> : type := field`
    let addConstant (k : Nat) (type field : Expr) (doc : String) : TermElabM Expr := do
      let name := value ++ Name.mkSimple s!"_part_{k}"
      let defined ← addDeclHeartbeats <| .defnDecl {
        name
        levelParams := []
        type
        value := field
        hints := .regular 0
        safety := .safe }
      heartbeats.modify (· + defined)
      modifyEnv (addNoncomputable · name)
      addDocStringCore name doc
      return mkConst name
    -- the link `name : lhs = rhs`, by `Eq.refl lhs`, with no reduction of `term`
    let addLink (name : Name) (lhs rhs : Expr) : TermElabM Expr := do
      let linked ← addTheorem name (← mkEq lhs rhs) (← mkEqRefl lhs)
      heartbeats.modify (· + linked)
      return mkConst name
    let addPart (lhs rhs : Expr) : TermElabM Expr := do
      let k ← nextPart
      if k ≤ successParts then return ← addProof k lhs rhs
      let i ← fields.modifyGet fun i => (i, i + 1)
      let some field := leaves[i]?
        | throwError "kernel_eval: {equationName} has no field for its part {k}"
      let name := equationName ++ Name.mkSimple s!"_proof_{k}"
      let ranges := blocks[i]?.getD #[]
      let some (u, type, entries) := lists[i]?.join.filter fun _ => !ranges.isEmpty
        | let linkName := value ++ Name.mkSimple s!"_part_{k}_eq"
          let constant ← addConstant k (← inferType rhs) field s!"Field {k} of the literal of \
            `{value}`, against which `{name}` states its part (`{linkName}` links it to the \
            projection of `{value}`)."
          mkEqTrans (← addProof k lhs constant) (← addLink linkName constant rhs)
      let nil := mkApp (.const ``List.nil [u]) type
      let drop (n : Nat) (list : Expr) := mkApp3 (.const ``List.drop [u]) type (mkNatLit n) list
      let linkName := value ++ Name.mkSimple s!"_blocks_{k}_eq"
      let mut steps := #[]
      for (first, length) in ranges do
        let part ← if first == 0 then pure k else nextPart
        let partName := equationName ++ Name.mkSimple s!"_proof_{part}"
        let block := (entries.extract first (first + length)).foldr
          (fun entry rest => mkApp3 (.const ``List.cons [u]) type entry rest) nil
        let constant ← addConstant part (mkApp (.const ``List [u]) type) block
          s!"Entries {first} to {first + length - 1} of field {k} of the literal of `{value}`, \
            against which `{partName}` states its block (`{linkName}` joins the blocks to the \
            projection of `{value}`)."
        let proof ← addProof part
          (mkApp3 (.const ``List.take [u]) type (mkNatLit length) (drop first lhs)) constant
        steps := steps.push (first, length, constant, proof)
      let mut chain ← addProof (← nextPart) (drop entries.size lhs) nil
      let mut rest := nil
      for (first, length, constant, proof) in steps.reverse do
        chain := mkAppN (.const ``drop_eq_append_of_take [u])
          #[type, constant, rest, lhs, mkNatLit first, mkNatLit length, proof, chain]
        let some (_, _, appended) := (← inferType chain).eq?
          | throwError "kernel_eval: the join of the blocks of part {k} is not an equation"
        rest := appended
      mkEqTrans (← mkEqSymm (mkApp2 (.const ``List.drop_zero [u]) type lhs))
        (← mkEqTrans chain (← addLink linkName rest rhs))
    let target := mkConst value
    let proof ← match shape with
      | .except =>
          let succeeds ← addPart (← mkAppM ``Except.isOk #[term]) (toExpr true)
          let chain ← partwiseProof splitSize addPart (← mkAppM ``okValue #[term, succeeds])
            target literal
          mkAppM ``eq_ok_of_okValue_eq #[chain]
      | .option =>
          let succeeds ← addPart (← mkAppM ``Option.isSome #[term]) (toExpr true)
          let chain ← partwiseProof splitSize addPart (← mkAppM ``Option.get #[term, succeeds])
            target literal
          mkEqTrans (← mkEqSymm (← mkAppM ``Option.some_get #[succeeds]))
            (← mkCongrArg (← mkAppOptM ``Option.some #[← inferType target]) chain)
      | .plain => partwiseProof splitSize addPart term target literal
    let used ← addTheorem equationName equation (← instantiateMVars proof)
    return (← heartbeats.get) + used
  -- `attempt`, or, when its parts do not fit in `maxHeartbeats`, the environment restored and
  -- `next` (`what`) with the budget it has without them, or under `certified.sharedHeartbeats`
  -- with what they left of it (`skipHeartbeats`)
  let orElse (attempt next : TermElabM Nat) (what : String) : TermElabM Nat :=
    CertiLean.Tactic.Certify.attemptOr attempt fun error => do
      let ranOut := error.isRuntime || (← isKernelLimit error)
      unless ranOut || (← dropped.get) do throw error
      trace[CertiLean.kernel] "kernel_eval {equationName}: the parts do not fit in \
        maxHeartbeats ({if ranOut then "a part ran out" else "by the cheapest part"}, \
        {← heartbeats.get} heartbeats on the dropped parts); {what}"
      dropped.set false
      let skipped := (← IO.getNumHeartbeats) - start
      controlAt CoreM fun runInBase =>
        withReader (fun context =>
          CertiLean.Tactic.Certify.skipHeartbeats skipped { context with initHeartbeats })
          (runInBase next)
  let one : TermElabM Nat := return (← heartbeats.get) + (← whole)
  if blocked then
    orElse (split blockSize) (orElse (split 0) one "one equation") "the parts without blocks"
  else orElse (split 0) one "one equation"

/-- Check a proposed quotation by the same kernel equation as `addValuePartwise`.
`propose` receives the expression that would compute the quotation, so a caller that
already evaluated the term can supply the result without running it again. -/
def addValueUsing (propose : Expr → MetaM (Except String Expr))
    (splitSize : Nat) (reuse? : Option (Name → Bool))
    (declName equationName : Name) (type term : Expr) (doc? : Option String) (compile : Bool)
    (transform : Expr → Expr) : TermElabM (Name × Nat × Nat) := do
  let (shape, quoted, result) ← quotation type term
  let literal ← match ← propose quoted with
    | .ok literal => pure (_root_.ShareCommon.shareCommon' (transform literal))
    | .error message => throwError "kernel_eval: the computation failed: {message}"
  let existing? ← match reuse? with
    | some reuse => localDefinition? reuse type literal
    | none => pure none
  let valueName ← match existing? with
    | some existing => pure existing
    | none =>
        let decl : Declaration := .defnDecl {
          name := declName
          levelParams := []
          type
          value := literal
          hints := .regular 0
          safety := .safe }
        if compile then addAndCompileSync decl
        else
          addDeclSync decl
          modifyEnv (addNoncomputable · declName)
        enableRealizationsForConst declName
        addDocStringCore declName <| doc?.getD
          s!"The value of `{← ppExpr term}`, computed by the interpreter and checked by \
            the kernel in `{equationName}`."
        pure declName
  let equation ← mkEq term (← result (mkConst valueName))
  let start ← IO.monoMsNow
  try
    let heartbeats ← addEquation splitSize shape equationName term equation valueName literal
    return (valueName, heartbeats, (← IO.monoMsNow) - start)
  catch error =>
    let blockers ← KernelBlockers.blockersOfTerm term
    let env ← getEnv
    throwError m!"kernel_eval: the kernel rejected{indentExpr equation}\n{error.toMessageData}\n\
      kernel blockers of the term:{indentD (MessageData.joinSep
        (blockers.toList.map (·.describe env)) Format.line)}"

/--
Evaluate `term` with the interpreter and prove `equationName : term = <result>`
by kernel definitional equality, checked synchronously, where `<result>` is a
constant holding the quoted result, passed through `transform`: when `reuse?`
is `some reuse`, a definition of the current module that `reuse` accepts, of
type `type` and with that value, if there is one, and otherwise the new
definition `declName : type` (compiled when `compile`, noncomputable
otherwise). The equation is one `Eq.refl`, or proved partwise when the value
splits at `splitSize` (see `addEquation`). Returns the name of that constant,
the heartbeats the kernel used on the equation (its parts included), in the
thousands that `maxHeartbeats` counts, and the milliseconds of that check.
-/
def addValuePartwise (splitSize : Nat) (reuse? : Option (Name → Bool))
    (declName equationName : Name) (type term : Expr) (doc? : Option String) (compile : Bool)
    (transform : Expr → Expr) : TermElabM (Name × Nat × Nat) :=
  addValueUsing evalQuoted splitSize reuse? declName equationName type term doc? compile transform

/--
Evaluate `term` with the interpreter and prove `equationName : term = <result>`
by one kernel definitional equality (`Eq.refl term`), checked synchronously,
where `<result>` is a constant holding the quoted result, passed through
`transform` (the identity by default): when `reuse?` is `some reuse`, a
definition of the current module that `reuse` accepts, of type `type` and with
that value, if there is one, and otherwise the new definition `declName : type`
(compiled when `compile`, noncomputable otherwise). Returns the name of that
constant, the heartbeats the kernel used on the equation, in the thousands that
`maxHeartbeats` counts, and the milliseconds of that check.
-/
def addValueReusing (reuse? : Option (Name → Bool)) (declName equationName : Name)
    (type term : Expr) (doc? : Option String) (compile : Bool)
    (transform : Expr → Expr := id) : TermElabM (Name × Nat × Nat) :=
  addValuePartwise 0 reuse? declName equationName type term doc? compile transform

/--
Evaluate `term` with the interpreter, add `declName : type` defined as the
quoted result (compiled when `compile`, noncomputable otherwise), and prove
`equationName : term = <result>` by kernel definitional equality, checked
synchronously, partwise when the value splits at the option
`kernel_eval.splitSize`, with its large list fields in blocks of
`kernel_eval.blockSize` entries (see `addEquation`). Returns the heartbeats the
kernel used on the equation (its parts included), in the thousands that
`maxHeartbeats` counts.
-/
def addValue (declName equationName : Name) (type term : Expr)
    (doc? : Option String) (compile : Bool) : TermElabM Nat := do
  return (← addValuePartwise (kernel_eval.splitSize.get (← getOptions)) none declName
    equationName type term doc? compile id).2.1

/--
`kernel_eval name : type := term` evaluates `term` with the interpreter,
quotes the result through `ToExpr type`, adds the definition `name : type`
holding that constructor term, and proves `name_eq` by the kernel:
`name_eq : term = .ok name` when `term : Except ε type`,
`name_eq : term = some name` when `term : Option type`, and
`name_eq : term = name` when `term : type`.

The proof of `name_eq` is `Eq.refl term` unless the value is a structure
literal with two or more fields of `kernel_eval.splitSize` (default 4096) or
more distinct expression objects; then each field gets its own theorem
`name_eq._proof_<k> : proj (value of term) = name._part_<k>` against a new
noncomputable definition `name._part_<k>` holding the field of the literal (and
`name_eq._proof_1` states that `term` succeeds), proved by `Eq.refl` and
checked by the kernel, a field that splits in the same way is split again,
`name._part_<k>_eq : name._part_<k> = proj name` (by `Eq.refl`) links each to
the field of `name`, and `name_eq` is assembled from them by congruence
(`addEquation`). A field that is a list of `kernel_eval.splitSize` or more
objects with more entries than `kernel_eval.blockSize` (default 10) is stated in
blocks of that many entries instead: `name_eq._proof_<k> : ((proj (value of
term)).drop n).take b = name._part_<k>` for each block, `name_eq._proof_<k> :
(proj (value of term)).drop N = []` for its `N` entries, and one link
`name._blocks_<k>_eq : name._part_<k> ++ (… ++ []) = proj name` (by `Eq.refl`).
`set_option kernel_eval.blockSize 0 in` keeps one part per field, and so do
parts with blocks that do not fit in `maxHeartbeats`.
`set_option kernel_eval.splitSize 0 in` keeps one `Eq.refl`, and so do a
computation in `Except ε type` above `Type` and a value whose parts do not fit
in `maxHeartbeats` (each part reduces `term` again).

`name` is marked `noncomputable`, so the command changes no compiled code;
`kernel_eval +compile` compiles it instead. A doc comment before the command
becomes the docstring of `name`. If the interpreter returns `.error e` (shown
with `Repr`) or `none`, the command fails before any kernel work; if the
kernel rejects `name_eq`, the error lists the kernel blockers of `term`
(see `#kernel_blockers`). The term must be closed. The kernel's heartbeats
are traced under `trace.CertiLean.kernel`.
-/
syntax (name := kernelEval) (docComment)?
  "kernel_eval " ("+compile ")? ident " : " term " := " term : command

initialize registerTraceClass `CertiLean.kernel

/-- Elaborate the type and term of `kernel_eval` or `kernel_value`. -/
def elabValueInput (type value : Term) : TermElabM (Expr × Expr) := do
  let type ← Term.elabType type
  let value ← Term.elabTerm value none
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if value.hasMVar || value.hasFVar then
    throwError "kernel_eval: the term must be closed{indentExpr value}"
  return (type, value)

/-- Elaborates `kernel_eval`: elaborates the type and the closed term (`elabValueInput`) and adds `name`, in the
current namespace, with the equation `name_eq` by `addValue`, compiling `name` under `+compile` and giving it the text
of a preceding doc comment as its docstring; the kernel's heartbeats are traced under `trace.CertiLean.kernel`. -/
@[command_elab kernelEval]
def elabKernelEval : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? kernel_eval $[+compile%$compile?]? $name:ident : $type := $value) =>
      liftTermElabM do
        let (type, value) ← elabValueInput type value
        let declName := (← getCurrNamespace) ++ name.getId
        let doc? ← doc?.mapM getDocStringText
        let heartbeats ← addValue declName (declName.appendAfter "_eq") type value doc?
          compile?.isSome
        trace[CertiLean.kernel] "kernel_eval {declName}: kernel {heartbeats} heartbeats"
  | _ => throwUnsupportedSyntax

/--
`kernel_value name : type := term` is the older form of `kernel_eval`: it
defines `name` as the value of `term` (which must have type `type`),
compiled, and proves `name.eq : term = name` by kernel definitional equality.
New code uses `kernel_eval`.
-/
syntax (name := kernelValue)
  "kernel_value " ident " : " term " := " term : command

/-- Elaborates `kernel_value`: elaborates the closed term at type `type` and adds the compiled definition `name`, in
the current namespace, with the equation `name.eq` by `addValue`; with no doc comment to pass, `name` gets the
docstring that `addValue` generates ("The value of …, computed by the interpreter and checked by the kernel …"). -/
@[command_elab kernelValue]
def elabKernelValue : CommandElab := fun stx => do
  match stx with
  | `(kernel_value $name:ident : $type := $value) =>
      liftTermElabM do
        let type ← Term.elabType type
        let value ← Term.elabTermEnsuringType value type
        Term.synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        if value.hasMVar || value.hasFVar then
          throwError "kernel_value: the value must be closed{indentExpr value}"
        let declName := (← getCurrNamespace) ++ name.getId
        discard <| addValue declName (declName ++ `eq) type value none true
  | _ => throwUnsupportedSyntax

/-- A successful association-list lookup names a member of the list. -/
theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α]
    {entries : List (α × β)} {key : α} {value : β}
    (found : entries.lookup key = some value) :
    (key, value) ∈ entries := by
  induction entries with
  | nil => simp at found
  | cons entry entries inductionHypothesis =>
      obtain ⟨entryKey, entryValue⟩ := entry
      by_cases sameKey : key = entryKey
      · subst sameKey
        simp only [List.lookup, beq_self_eq_true] at found
        cases found
        exact List.mem_cons_self
      · have different : (key == entryKey) = false := by
          simpa using sameKey
        simp only [List.lookup, different] at found
        exact List.mem_cons_of_mem _ (inductionHypothesis found)

end CertiLean.EndToEnd

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the `congr_simp`
lemmas below. -/
attribute [local simp] CertiLean.EndToEnd.okValue.congr_simp
