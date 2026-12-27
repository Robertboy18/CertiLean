/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.FindLabel
public import CertiLean.CompCert.V318.Semantics.Steps

/-!
# Determinism of the Clight steps that call no external function

* `EvalExpr.unique`, `EvalLValue.unique`, `EvalExprList.unique`: expression evaluation is
  deterministic at a model whose dereference is functional and whose pointer values are
  injective (`EvalFunctional`).
* `AllocateVariables.unique`, `BindParameters.unique`, `FunctionEntry1.unique`: the function entry
  `function_entry1` is deterministic for a functional allocator and a functional assignment.
* `Step.unique`: at a model and function entry with functional evaluation, assignment, freeing
  and entry (`StepFunctional`), a step from a state that calls no external function
  (`State.CallsExternal`: a `builtin` statement or the call of an external function) is
  deterministic, trace included.
* `Clight.Statement.callFree`: the statement has no `call` and no `builtin`.
  `CallFreeState function bottom`: the states of a call of `function` with the call continuation
  `bottom` before it returns. When the body of `function` is call-free, a step from such a state
  reaches such a state or returns to `bottom` (`CallFreeState.step`, with `findLabel_callFree`
  and `selectSwitch_callFree`), and no such state calls an external function
  (`CallFreeState.not_callsExternal`), so its step is deterministic (`CallFreeState.step_unique`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

variable {model : Model} {locals : LocalEnvironment model} {temps : TempEnvironment model}
  {memory : model.Memory}

/-- The hypotheses on a model under which expression evaluation is deterministic. -/
structure EvalFunctional (model : Model) : Prop where
  dereference_unique : ∀ {type memory block offset bitfield value value'},
    model.dereference type memory block offset bitfield value →
      model.dereference type memory block offset bitfield value' → value = value'
  pointerValue_injective : ∀ {block offset block' offset'},
    model.pointerValue block offset = model.pointerValue block' offset' →
      block = block' ∧ offset = offset'

-- `EvalExpr.unique` is proved by the recursor of the mutual inductive `EvalExpr`/`EvalLValue`
-- with both motives, not by well-founded mutual recursion, whose `_mutual` term carries `sizeOf`
-- decrease proofs.
/--
At a model satisfying `EvalFunctional`, an expression evaluates to at most one value in
given environments and memory.
-/
theorem EvalExpr.unique (hmodel : EvalFunctional model) {expression : Clight.Expr}
    {value value' : model.Value}
    (h : EvalExpr model locals temps memory expression value)
    (h' : EvalExpr model locals temps memory expression value') : value = value' := by
  refine EvalExpr.rec
    (motive_1 := fun expression value _ => ∀ {value'},
      EvalExpr model locals temps memory expression value' → value = value')
    (motive_2 := fun expression block offset bitfield _ => ∀ {block' offset' bitfield'},
      EvalLValue model locals temps memory expression block' offset' bitfield' →
        block = block' ∧ offset = offset' ∧ bitfield = bitfield')
    ?constInt ?constFloat ?constSingle ?constLong ?temp ?addressOf ?unary ?binary ?cast ?sizeOf
    ?alignOf ?lvalue ?localVariable ?globalVariable ?dereference ?structField ?unionField h h'
  case constInt => intro _ _ _ h'; cases h' with
    | constInt => rfl
    | lvalue l _ => cases l
  case constFloat => intro _ _ _ h'; cases h' with
    | constFloat => rfl
    | lvalue l _ => cases l
  case constSingle => intro _ _ _ h'; cases h' with
    | constSingle => rfl
    | lvalue l _ => cases l
  case constLong => intro _ _ _ h'; cases h' with
    | constLong => rfl
    | lvalue l _ => cases l
  case sizeOf => intro _ _ _ h'; cases h' with
    | sizeOf => rfl
    | lvalue l _ => cases l
  case alignOf => intro _ _ _ h'; cases h' with
    | alignOf => rfl
    | lvalue l _ => cases l
  case temp => intro _ _ _ hlookup _ h'; cases h' with
    | temp hlookup' => exact Option.some.inj (hlookup.symm.trans hlookup')
    | lvalue l _ => cases l
  case addressOf => intro _ _ _ _ _ ihl _ h'; cases h' with
    | addressOf hl' =>
      obtain ⟨rfl, rfl, -⟩ := ihl hl'
      rfl
    | lvalue l _ => cases l
  case unary => intro _ _ _ _ _ _ ho ihv _ h'; cases h' with
    | unary hv' ho' =>
      cases ihv hv'
      exact Option.some.inj (ho.symm.trans ho')
    | lvalue l _ => cases l
  case binary => intro _ _ _ _ _ _ _ _ _ ho ihl ihr _ h'; cases h' with
    | binary hl' hr' ho' =>
      cases ihl hl'
      cases ihr hr'
      exact Option.some.inj (ho.symm.trans ho')
    | lvalue l _ => cases l
  case cast => intro _ _ _ _ _ hc ihv _ h'; cases h' with
    | cast hv' hc' =>
      cases ihv hv'
      exact Option.some.inj (hc.symm.trans hc')
    | lvalue l _ => cases l
  case lvalue => intro _ _ _ _ _ hl hd ihl _ h'; cases h' with
    | lvalue hl' hd' =>
      obtain ⟨rfl, rfl, rfl⟩ := ihl hl'
      exact hmodel.dereference_unique hd hd'
    | _ => cases hl
  case localVariable => intro _ _ _ hlookup _ _ _ h'; cases h' with
    | «local» hlookup' =>
      cases hlookup.symm.trans hlookup'
      exact ⟨rfl, rfl, rfl⟩
    | global hlocal _ => cases hlookup.symm.trans hlocal
  case globalVariable => intro _ _ _ hlocal hglobal _ _ _ h'; cases h' with
    | «local» hlookup' => cases hlocal.symm.trans hlookup'
    | global _ hglobal' =>
      cases hglobal.symm.trans hglobal'
      exact ⟨rfl, rfl, rfl⟩
  case dereference => intro _ _ _ _ _ ihp _ _ _ h'; cases h' with
    | dereference hp' =>
      obtain ⟨rfl, rfl⟩ := hmodel.pointerValue_injective (ihp hp')
      exact ⟨rfl, rfl, rfl⟩
  case structField => intro _ _ _ _ _ _ _ _ _ _ ht hf ihp _ _ _ h'; cases h' with
    | structField hp' ht' hf' =>
      obtain ⟨rfl, rfl⟩ := hmodel.pointerValue_injective (ihp hp')
      cases ht.symm.trans ht'
      cases hf.symm.trans hf'
      exact ⟨rfl, rfl, rfl⟩
    | unionField hp' ht' hf' => cases ht.symm.trans ht'
  case unionField => intro _ _ _ _ _ _ _ _ _ _ ht hf ihp _ _ _ h'; cases h' with
    | structField hp' ht' hf' => cases ht.symm.trans ht'
    | unionField hp' ht' hf' =>
      obtain ⟨rfl, rfl⟩ := hmodel.pointerValue_injective (ihp hp')
      cases ht.symm.trans ht'
      cases hf.symm.trans hf'
      exact ⟨rfl, rfl, rfl⟩

/--
At a model satisfying `EvalFunctional`, an l-value expression evaluates to at most one
block, offset and bit-field.
-/
theorem EvalLValue.unique (hmodel : EvalFunctional model) {expression : Clight.Expr}
    {block block' : model.Block} {offset offset' : model.Offset}
    {bitfield bitfield' : model.Bitfield}
    (h : EvalLValue model locals temps memory expression block offset bitfield)
    (h' : EvalLValue model locals temps memory expression block' offset' bitfield') :
    block = block' ∧ offset = offset' ∧ bitfield = bitfield' := by
  cases h with
  | «local» hlookup => cases h' with
    | «local» hlookup' =>
      cases hlookup.symm.trans hlookup'
      exact ⟨rfl, rfl, rfl⟩
    | global hlocal _ => cases hlookup.symm.trans hlocal
  | global hlocal hglobal => cases h' with
    | «local» hlookup' => cases hlocal.symm.trans hlookup'
    | global _ hglobal' =>
      cases hglobal.symm.trans hglobal'
      exact ⟨rfl, rfl, rfl⟩
  | dereference hp => cases h' with
    | dereference hp' =>
      obtain ⟨rfl, rfl⟩ := hmodel.pointerValue_injective (EvalExpr.unique hmodel hp hp')
      exact ⟨rfl, rfl, rfl⟩
  | structField hp ht hf => cases h' with
    | structField hp' ht' hf' =>
      obtain ⟨rfl, rfl⟩ := hmodel.pointerValue_injective (EvalExpr.unique hmodel hp hp')
      cases ht.symm.trans ht'
      cases hf.symm.trans hf'
      exact ⟨rfl, rfl, rfl⟩
    | unionField hp' ht' hf' => cases ht.symm.trans ht'
  | unionField hp ht hf => cases h' with
    | structField hp' ht' hf' => cases ht.symm.trans ht'
    | unionField hp' ht' hf' =>
      obtain ⟨rfl, rfl⟩ := hmodel.pointerValue_injective (EvalExpr.unique hmodel hp hp')
      cases ht.symm.trans ht'
      cases hf.symm.trans hf'
      exact ⟨rfl, rfl, rfl⟩

/--
At a model satisfying `EvalFunctional`, a list of argument expressions evaluates and
converts to at most one value list for given parameter types.
-/
theorem EvalExprList.unique (hmodel : EvalFunctional model) {expressions : List Clight.Expr}
    {types : List Clight.CType} {values values' : List model.Value}
    (h : EvalExprList model locals temps memory expressions types values)
    (h' : EvalExprList model locals temps memory expressions types values') :
    values = values' := by
  induction h generalizing values' with
  | nil => cases h'; rfl
  | cons he hc _ ih =>
    cases h' with
    | cons he' hc' ht' =>
      cases EvalExpr.unique hmodel he he'
      cases hc.symm.trans hc'
      cases ih ht'
      rfl

/--
For an allocator that gives at most one memory and block per memory and size,
allocating a variable list gives a unique local environment and memory.
-/
theorem AllocateVariables.unique {allocator : LocalAllocator model}
    (hallocator : ∀ {memory size allocated block allocated' block'},
      allocator memory size allocated block → allocator memory size allocated' block' →
        allocated = allocated' ∧ block = block')
    {variables : List (Clight.Ident × Clight.CType)}
    {locals locals' locals'' : LocalEnvironment model}
    {memory' memory'' : model.Memory}
    (h : AllocateVariables model allocator locals memory variables locals' memory')
    (h' : AllocateVariables model allocator locals memory variables locals'' memory'') :
    locals' = locals'' ∧ memory' = memory'' := by
  induction h generalizing locals'' memory'' with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ _ _ ha _ ih =>
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ ha' ht' =>
      obtain ⟨rfl, rfl⟩ := hallocator ha ha'
      exact ih ht'

/--
For a functional assignment, binding the parameters to the argument values gives a
unique memory.
-/
theorem BindParameters.unique
    (hassign : ∀ {type memory block offset bitfield value memory' memory''},
      model.assign type memory block offset bitfield value memory' →
        model.assign type memory block offset bitfield value memory'' → memory' = memory'')
    {parameters : List (Clight.Ident × Clight.CType)} {values : List model.Value}
    {memory' memory'' : model.Memory}
    (h : BindParameters model locals memory parameters values memory')
    (h' : BindParameters model locals memory parameters values memory'') :
    memory' = memory'' := by
  induction h generalizing memory'' with
  | nil => cases h'; rfl
  | cons _ _ _ _ _ _ _ _ _ hl ha _ ih =>
    cases h' with
    | cons _ _ _ _ _ _ _ _ _ hl' ha' ht' =>
      cases hl.symm.trans hl'
      cases hassign ha ha'
      exact ih ht'

/--
For a functional allocator and a functional assignment, `FunctionEntry1` gives a
unique local environment, temporary environment and memory.
-/
theorem FunctionEntry1.unique {allocator : LocalAllocator model}
    (hallocator : ∀ {memory size allocated block allocated' block'},
      allocator memory size allocated block → allocator memory size allocated' block' →
        allocated = allocated' ∧ block = block')
    (hassign : ∀ {type memory block offset bitfield value memory' memory''},
      model.assign type memory block offset bitfield value memory' →
        model.assign type memory block offset bitfield value memory'' → memory' = memory'')
    {function : Clight.Function} {arguments : List model.Value}
    {locals' : LocalEnvironment model} {temps' : TempEnvironment model}
    {memory' memory'' : model.Memory}
    (h : FunctionEntry1 model allocator function arguments memory locals temps memory')
    (h' : FunctionEntry1 model allocator function arguments memory locals' temps' memory'') :
    locals = locals' ∧ temps = temps' ∧ memory' = memory'' := by
  cases h with
  | intro _ _ ha hb ht =>
    cases h' with
    | intro _ _ ha' hb' ht' =>
      obtain ⟨rfl, rfl⟩ := AllocateVariables.unique (allocator := allocator) @hallocator ha ha'
      exact ⟨rfl, ht.trans ht'.symm, BindParameters.unique hassign hb hb'⟩

/-- The states whose step calls an external function: a builtin statement and the call of an
external function. -/
def State.CallsExternal : State model → Prop
  | .executing _ (.builtin ..) .. => True
  | .calling (.external ..) .. => True
  | _ => False

/-- The hypotheses on a model and a function entry under which a step that calls no external
function is deterministic. -/
structure StepFunctional (model : Model) (functionEntry : FunctionEntry model) : Prop
    extends EvalFunctional model where
  assign_unique : ∀ {type memory block offset bitfield value memory' memory''},
    model.assign type memory block offset bitfield value memory' →
      model.assign type memory block offset bitfield value memory'' → memory' = memory''
  freeLocals_unique : ∀ {blocks memory memory' memory''},
    model.freeLocals blocks memory memory' → model.freeLocals blocks memory memory'' →
      memory' = memory''
  entry_unique : ∀ {function arguments memory locals temps memory' locals' temps' memory''},
    functionEntry function arguments memory locals temps memory' →
      functionEntry function arguments memory locals' temps' memory'' →
        locals = locals' ∧ temps = temps' ∧ memory' = memory''

/--
At a model and function entry satisfying `StepFunctional`, a step from a state that does
not call an external function (`State.CallsExternal`) has a unique trace and target.
-/
theorem Step.unique {functionEntry : FunctionEntry model}
    (hmodel : StepFunctional model functionEntry) {state target target' : State model}
    {trace trace' : model.Trace} (internal : ¬ state.CallsExternal)
    (h : Step model functionEntry state trace target)
    (h' : Step model functionEntry state trace' target') : trace = trace' ∧ target = target' := by
  have he := hmodel.toEvalFunctional
  cases h with
  | assign hl hr hc ha => cases h' with
    | assign hl' hr' hc' ha' =>
      obtain ⟨rfl, rfl, rfl⟩ := EvalLValue.unique he hl hl'
      cases EvalExpr.unique he hr hr'
      cases hc.symm.trans hc'
      cases hmodel.assign_unique ha ha'
      exact ⟨rfl, rfl⟩
  | setTemp hv => cases h' with
    | setTemp hv' =>
      cases EvalExpr.unique he hv hv'
      exact ⟨rfl, rfl⟩
  | call hcl hf ha hfind _ => cases h' with
    | call hcl' hf' ha' hfind' _ =>
      cases hcl.symm.trans hcl'
      cases EvalExpr.unique he hf hf'
      cases EvalExprList.unique he ha ha'
      cases hfind.symm.trans hfind'
      exact ⟨rfl, rfl⟩
  | builtin => exact absurd trivial internal
  | ifThenElse hv hb => cases h' with
    | ifThenElse hv' hb' =>
      cases EvalExpr.unique he hv hv'
      cases hb.symm.trans hb'
      exact ⟨rfl, rfl⟩
  | returnNone hf => cases h' with
    | returnNone hf' =>
      cases hmodel.freeLocals_unique hf hf'
      exact ⟨rfl, rfl⟩
  | returnSome hv hc hf => cases h' with
    | returnSome hv' hc' hf' =>
      cases EvalExpr.unique he hv hv'
      cases hc.symm.trans hc'
      cases hmodel.freeLocals_unique hf hf'
      exact ⟨rfl, rfl⟩
  | skipCall hcall hf => cases h' with
    | skipCall _ hf' =>
      cases hmodel.freeLocals_unique hf hf'
      exact ⟨rfl, rfl⟩
    | _ => exact False.elim hcall
  | switch hv ha => cases h' with
    | switch hv' ha' =>
      cases EvalExpr.unique he hv hv'
      cases ha.symm.trans ha'
      exact ⟨rfl, rfl⟩
  | goto hf => cases h' with
    | goto hf' =>
      cases hf.symm.trans hf'
      exact ⟨rfl, rfl⟩
  | internalFunction hentry => cases h' with
    | internalFunction hentry' =>
      obtain ⟨rfl, rfl, rfl⟩ := hmodel.entry_unique hentry hentry'
      exact ⟨rfl, rfl⟩
  | externalFunction => exact absurd trivial internal
  | _ => cases h' <;> first | exact ⟨rfl, rfl⟩ | exact False.elim ‹_›

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.CompCert.V318

mutual
/-- The statement has no `call` and no `builtin`. -/
def Clight.Statement.callFree : Clight.Statement → Bool
  | .call .. | .builtin .. => false
  | .sequence first second => first.callFree && second.callFree
  | .ifThenElse _ thenBranch elseBranch => thenBranch.callFree && elseBranch.callFree
  | .loop body increment => body.callFree && increment.callFree
  | .switch _ statements => statements.callFree
  | .label _ body => body.callFree
  | _ => true

/-- The labeled statements have no `call` and no `builtin`. -/
def Clight.LabeledStatements.callFree : Clight.LabeledStatements → Bool
  | .nil => true
  | .cons _ statement tail => statement.callFree && tail.callFree
end

namespace ClightSemantics

variable {model : Model}

/-- The statements of the continuation are call-free down to its call continuation, which is
`bottom`. -/
def Continuation.CallFreeTo : Continuation model → Continuation model → Prop
  | .stop, bottom => .stop = bottom
  | .sequence next continuation, bottom => next.callFree ∧ continuation.CallFreeTo bottom
  | .loopBody body increment continuation, bottom =>
    body.callFree ∧ increment.callFree ∧ continuation.CallFreeTo bottom
  | .loopIncrement body increment continuation, bottom =>
    body.callFree ∧ increment.callFree ∧ continuation.CallFreeTo bottom
  | .switch continuation, bottom => continuation.CallFreeTo bottom
  | .call result function locals temps continuation, bottom =>
    .call result function locals temps continuation = bottom

/-- `sequenceOfLabeledStatements` of call-free labeled statements is call-free. -/
theorem sequenceOfLabeledStatements_callFree :
    ∀ {statements : Clight.LabeledStatements}, statements.callFree →
      (sequenceOfLabeledStatements statements).callFree :=
  sequenceOfLabeledStatements_of_cons
    (S := fun statement => statement.callFree = true)
    (L := fun statements => statements.callFree = true) rfl
    (fun first second => by
      simp only [Clight.Statement.callFree, Bool.and_eq_true]; exact ⟨first, second⟩)
    (fun h => by
      simp only [Clight.LabeledStatements.callFree, Bool.and_eq_true] at h; exact h)

/--
A suffix that `selectSwitchCase` selects from call-free labeled statements is
call-free.
-/
theorem selectSwitchCase_callFree {value : Int} :
    ∀ {statements selected : Clight.LabeledStatements}, statements.callFree →
      selectSwitchCase value statements = some selected → selected.callFree :=
  selectSwitchCase_of_tail
    (L := fun statements => statements.callFree = true)
    (fun h => by
      simp only [Clight.LabeledStatements.callFree, Bool.and_eq_true] at h; exact h.2)

/-- The `selectSwitchDefault` suffix of call-free labeled statements is call-free. -/
theorem selectSwitchDefault_callFree :
    ∀ {statements : Clight.LabeledStatements}, statements.callFree →
      (selectSwitchDefault statements).callFree :=
  selectSwitchDefault_of_tail
    (L := fun statements => statements.callFree = true)
    (fun h => by
      simp only [Clight.LabeledStatements.callFree, Bool.and_eq_true] at h; exact h.2)

/-- The `selectSwitch` suffix of call-free labeled statements is call-free. -/
theorem selectSwitch_callFree {value : Int} {statements : Clight.LabeledStatements}
    (h : statements.callFree) : (selectSwitch value statements).callFree :=
  selectSwitch_of_tail
    (L := fun statements => statements.callFree = true)
    (fun h => by
      simp only [Clight.LabeledStatements.callFree, Bool.and_eq_true] at h; exact h.2) h

/-- A continuation call-free down to `bottom` has `bottom` as its call continuation. -/
theorem callContinuation_of_callFreeTo {bottom continuation : Continuation model}
    (h : continuation.CallFreeTo bottom) : continuation.callContinuation = bottom := by
  induction continuation with
  | stop => exact h
  | sequence _ _ ih => exact ih h.2
  | loopBody _ _ _ ih => exact ih h.2.2
  | loopIncrement _ _ _ ih => exact ih h.2.2
  | switch _ ih => exact ih h
  | call => exact h

/-- Call-free statements and continuations call-free down to `bottom` are kept by label search. -/
theorem findLabelInvariant_callFree (bottom : Continuation model) :
    FindLabelInvariant (fun statement : Clight.Statement => statement.callFree = true)
      (fun statements : Clight.LabeledStatements => statements.callFree = true)
      (fun continuation : Continuation model => continuation.CallFreeTo bottom) where
  sequence h := by simpa [Clight.Statement.callFree] using h
  ifThenElse h := by simpa [Clight.Statement.callFree] using h
  loop h := by simpa [Clight.Statement.callFree] using h
  switch h := by simpa [Clight.Statement.callFree] using h
  label h := by simpa [Clight.Statement.callFree] using h
  cons h := by simpa [Clight.LabeledStatements.callFree] using h
  labeledSequence h := sequenceOfLabeledStatements_callFree h
  sequenceFrame next continuation := ⟨next, continuation⟩
  loopBodyFrame body increment continuation := ⟨body, increment, continuation⟩
  loopIncrementFrame body increment continuation := ⟨body, increment, continuation⟩
  switchFrame continuation := continuation

/--
Label search in a call-free statement, under a continuation call-free down to `bottom`,
finds a call-free statement and a continuation call-free down to `bottom`.
-/
theorem findLabel_callFree {label : Clight.Ident} {bottom : Continuation model} :
    ∀ {statement : Clight.Statement} {continuation : Continuation model}
      {statement' : Clight.Statement} {continuation' : Continuation model},
      statement.callFree → continuation.CallFreeTo bottom →
        findLabel label statement continuation = some (statement', continuation') →
          statement'.callFree ∧ continuation'.CallFreeTo bottom :=
  (findLabelInvariant_callFree bottom).found label

/--
Label search in call-free labeled statements, under a continuation call-free down
to `bottom`, finds a call-free statement and a continuation call-free down to
`bottom`.
-/
theorem findLabelInLabeled_callFree {label : Clight.Ident} {bottom : Continuation model} :
    ∀ {statements : Clight.LabeledStatements} {continuation : Continuation model}
      {statement' : Clight.Statement} {continuation' : Continuation model},
      statements.callFree → continuation.CallFreeTo bottom →
        findLabelInLabeled label statements continuation = some (statement', continuation') →
          statement'.callFree ∧ continuation'.CallFreeTo bottom :=
  (findLabelInvariant_callFree bottom).foundInLabeled label

/-- A call continuation is call-free down to itself. -/
theorem Continuation.IsCall.callFreeTo_self {bottom : Continuation model} (h : bottom.IsCall) :
    bottom.CallFreeTo bottom := by
  cases bottom <;> first | rfl | exact h.elim

/-- A call continuation that is call-free down to `bottom` is `bottom`. -/
theorem Continuation.IsCall.eq_of_callFreeTo {bottom continuation : Continuation model}
    (call : continuation.IsCall) (h : continuation.CallFreeTo bottom) : continuation = bottom := by
  cases continuation <;> first | exact h | exact call.elim

/-- The states of a call of `function` with the call continuation `bottom` before it returns:
the call state, and the states that execute a call-free statement of `function` under a
continuation whose statements are call-free down to `bottom`. -/
inductive CallFreeState (function : Clight.Function) (bottom : Continuation model) :
    State model → Prop where
  | calling {arguments : List model.Value} {memory : model.Memory} :
    CallFreeState function bottom (.calling (.internal function) arguments bottom memory)
  | executing {statement : Clight.Statement} {continuation : Continuation model}
      {locals : LocalEnvironment model} {temps : TempEnvironment model} {memory : model.Memory}
      (hstatement : statement.callFree) (hcontinuation : continuation.CallFreeTo bottom) :
    CallFreeState function bottom
      (.executing function statement continuation locals temps memory)

/-- No state of `CallFreeState` calls an external function. -/
theorem CallFreeState.not_callsExternal {function : Clight.Function}
    {bottom : Continuation model} {state : State model}
    (h : CallFreeState function bottom state) : ¬ state.CallsExternal := by
  cases h with
  | @executing statement _ _ _ _ hs _ =>
    cases statement <;> simp_all [State.CallsExternal, Clight.Statement.callFree]
  | calling => simp [State.CallsExternal]

/-- A state of `CallFreeState` is not a returning state. -/
theorem CallFreeState.ne_returning {function : Clight.Function} {bottom : Continuation model}
    {state : State model} (h : CallFreeState function bottom state) (value : model.Value)
    (continuation : Continuation model) (memory : model.Memory) :
    state ≠ .returning value continuation memory := by
  intro heq
  cases h <;> cases heq

/-- When the body of `function` is call-free and `bottom` is a call continuation, a step from a
state of `CallFreeState function bottom` reaches a state of `CallFreeState function bottom` or a
state that returns to `bottom`. -/
theorem CallFreeState.step {functionEntry : FunctionEntry model} {function : Clight.Function}
    {bottom : Continuation model} (hbody : function.body.callFree) (hbottom : bottom.IsCall)
    {state target : State model} {trace : model.Trace}
    (h : CallFreeState function bottom state)
    (hstep : Step model functionEntry state trace target) :
    CallFreeState function bottom target ∨
      ∃ value memory, target = .returning value bottom memory := by
  cases h with
  | calling =>
    cases hstep with
    | internalFunction _ => exact .inl (.executing hbody hbottom.callFreeTo_self)
  | executing hs hk =>
    cases hstep with
    | assign => exact .inl (.executing rfl hk)
    | setTemp => exact .inl (.executing rfl hk)
    | call => simp [Clight.Statement.callFree] at hs
    | builtin => simp [Clight.Statement.callFree] at hs
    | sequence =>
      simp only [Clight.Statement.callFree, Bool.and_eq_true] at hs
      exact .inl (.executing hs.1 ⟨hs.2, hk⟩)
    | skipSequence => exact .inl (.executing hk.1 hk.2)
    | continueSequence => exact .inl (.executing rfl hk.2)
    | breakSequence => exact .inl (.executing rfl hk.2)
    | ifThenElse =>
      simp only [Clight.Statement.callFree, Bool.and_eq_true] at hs
      split
      · exact .inl (.executing hs.1 hk)
      · exact .inl (.executing hs.2 hk)
    | loop =>
      have hs' := hs
      simp only [Clight.Statement.callFree, Bool.and_eq_true] at hs'
      exact .inl (.executing hs'.1 ⟨hs'.1, hs'.2, hk⟩)
    | skipLoopBody => exact .inl (.executing hk.2.1 hk)
    | continueLoopBody => exact .inl (.executing hk.2.1 hk)
    | breakLoopBody => exact .inl (.executing rfl hk.2.2)
    | skipLoopIncrement =>
      exact .inl (.executing (by simp [Clight.Statement.callFree, hk.1, hk.2.1]) hk.2.2)
    | breakLoopIncrement => exact .inl (.executing rfl hk.2.2)
    | returnNone =>
      rw [callContinuation_of_callFreeTo hk]
      exact .inr ⟨_, _, rfl⟩
    | returnSome =>
      rw [callContinuation_of_callFreeTo hk]
      exact .inr ⟨_, _, rfl⟩
    | skipCall hcall =>
      rw [hcall.eq_of_callFreeTo hk]
      exact .inr ⟨_, _, rfl⟩
    | switch =>
      simp only [Clight.Statement.callFree] at hs
      exact .inl (.executing (sequenceOfLabeledStatements_callFree (selectSwitch_callFree hs)) hk)
    | skipSwitch => exact .inl (.executing rfl hk)
    | breakSwitch => exact .inl (.executing rfl hk)
    | continueSwitch => exact .inl (.executing rfl hk)
    | label =>
      simp only [Clight.Statement.callFree] at hs
      exact .inl (.executing hs hk)
    | goto hfind =>
      rw [callContinuation_of_callFreeTo hk] at hfind
      obtain ⟨hs', hk'⟩ := findLabel_callFree hbody hbottom.callFreeTo_self hfind
      exact .inl (.executing hs' hk')

/-- A step from a state of `CallFreeState` is deterministic, trace included. -/
theorem CallFreeState.step_unique {functionEntry : FunctionEntry model}
    (hmodel : StepFunctional model functionEntry) {function : Clight.Function}
    {bottom : Continuation model} {state target target' : State model}
    {trace trace' : model.Trace} (h : CallFreeState function bottom state)
    (hstep : Step model functionEntry state trace target)
    (hstep' : Step model functionEntry state trace' target') : trace = trace' ∧ target = target' :=
  Step.unique hmodel h.not_callsExternal hstep hstep'

/-- A state that returns to `stop` has no step. -/
theorem Step.not_returning_stop {functionEntry : FunctionEntry model} {value : model.Value}
    {memory : model.Memory} {trace : model.Trace} {target : State model} :
    ¬ Step model functionEntry (.returning value .stop memory) trace target := by
  intro h
  cases h

end ClightSemantics
end CertiLean.CompCert.V318
