/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Runtime.CalledExternalsKey
import CertiLean.CompCert.V318.Semantics.Unrebase

/-!
# Checked execution of a closed Clight call

One step packages its successor with the Clight derivation and uniqueness at that state.
An external operation needs both properties, even if only one branch of the program uses it.
-/

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.Source.Claim

variable {p : CheckedProgram} {r : Runtime.Interface}

local notation "M" => clightModel p r
local notation "Q" => ClightSemantics.State M

/-- One runtime operation, with a relation independent of witness search. -/
structure Operation where
  rule : List Value → Memory.State → Value → Memory.State → Prop
  unique : ∀ {vs m v m' w m''}, rule vs m v m' → rule vs m w m'' → v = w ∧ m' = m''
  check : Nat → (vs : List Value) → (m : Memory.State) →
    Option { out : Value × Memory.State // rule vs m out.1 out.2 }

/-- An accepted call must return, and every transition from these arguments and memory
must produce the same result and memory. -/
structure Effect (r : Runtime.Interface) (ef : Clight.ExternalFunction) (args : List Value)
    (m : Memory.State) (out : Value × Memory.State) : Prop where
  call : ∃ t, r.externalCall ef args m t out.1 out.2
  unique : ∀ {t v m'}, r.externalCall ef args m t v m' → v = out.1 ∧ m' = out.2

abbrev Handler (r : Runtime.Interface) :=
  (ef : Clight.ExternalFunction) → (args : List Value) → (m : Memory.State) →
    Option { out // Effect r ef args m out }

/-- The step is valid and no alternative successor is possible. -/
structure Next (q q' : Q) : Prop where
  step : ∃ t, Step M (Clight1FunctionEntry p r) q t q'
  unique : ∀ {t s}, Step M (Clight1FunctionEntry p r) q t s → s = q'

private theorem internalStep {q q' : Q} (internal : ¬q.CallsExternal)
    (h : Step M (Clight1FunctionEntry p r) q (clightModel p r).emptyTrace q') : Next q q' :=
  ⟨⟨_, h⟩, fun h' => (Step.unique (stepFunctional p r) internal h' h).2⟩

private theorem externalStep {ef : Clight.ExternalFunction} {args : List Value}
    {m : Memory.State} {out : Value × Memory.State} (h : Effect r ef args m out)
    {ts t cc} {k : Continuation M} :
    Next (.calling (.external ef ts t cc) args k m) (.returning out.1 k out.2) := by
  obtain ⟨trace, call⟩ := h.call
  refine ⟨⟨trace, .externalFunction call⟩, ?_⟩
  intro t s e
  cases e with
  | externalFunction other =>
    obtain ⟨rfl, rfl⟩ := h.unique other
    rfl

private def allocate (l : LocalEnvironment M) (m : Memory.State) :
    (xs : List (Clight.Ident × Clight.CType)) →
      { res : LocalEnvironment M × Memory.State //
        AllocateVariables M (allocator p r) l m xs res.1 res.2 }
  | [] => ⟨(l, m), .nil _ _⟩
  | (x, t) :: xs =>
    let a := m.allocate 0 ((clightModel p r).sizeOf t)
    let b := allocate (l.set x (a.2, t)) a.1 xs
    ⟨b.val, .cons _ _ _ _ _ _ _ _ _ rfl b.property⟩

private def localBlock (l : LocalEnvironment M) (x : Clight.Ident) (t : Clight.CType) :
    Option { b : Block // l x = some (b, t) } := do
  let ⟨(b, u), h⟩ ← (l x).attach
  if eq : typeBeq u t then
    return ⟨b, by rw [← eq_of_typeBeq eq]; exact h⟩
  else none

private def bindArgs (l : LocalEnvironment M) (m : Memory.State) :
    (xs : List (Clight.Ident × Clight.CType)) → (vs : List Value) →
      Option { m' // BindParameters M l m xs vs m' }
  | [], [] => some ⟨m, .nil _⟩
  | (x,t) :: xs, v :: vs => do
    let ⟨b, hb⟩ ← localBlock l x t
    let ⟨m', hm⟩ ← (Memory.assignLocation p.composites t m b Offset.zero .full v).attach
    let ⟨m'', tail⟩ ← bindArgs l m' xs vs
    return ⟨m'', .cons _ _ _ _ _ _ _ _ _ hb hm tail⟩
  | _, _ => none

/-- Keep locations until the parent expression determines whether a load is needed.
In particular, taking the address of a string global does not load its first byte. -/
private inductive Operand (l : LocalEnvironment M) (env : TempEnvironment M)
    (m : Memory.State) (e : Clight.Expr) where
  | value (v : Value) (h : EvalExpr M l env m e v)
  | location (b : Block) (o : Offset) (bf : Bitfield) (h : EvalLValue M l env m e b o bf)

private def load {l : LocalEnvironment M} {env : TempEnvironment M}
    {m : Memory.State} {e : Clight.Expr} (operand : Option (Operand l env m e)) :
    Option { v // EvalExpr M l env m e v } := do
  match ← operand with
  | .value v h => return ⟨v, h⟩
  | .location b o bf hl =>
    let ⟨v, hv⟩ ← (Memory.dereferenceLocation e.typeOf m b o bf).attach
    return ⟨v, .lvalue hl hv⟩

private def operand (l : LocalEnvironment M) (env : TempEnvironment M) (m : Memory.State) :
    (e : Clight.Expr) → Option (Operand l env m e)
  | .variable x t => do
    if absent : l x = none then
      let ⟨b, hb⟩ ← ((clightModel p r).findSymbol x).attach
      return .location b Offset.zero .full (.global absent hb)
    else
      let ⟨b, hb⟩ ← localBlock l x t
      return .location b Offset.zero .full (.local hb)
  | .dereference e _ => do
    let ⟨.pointer b o, hv⟩ ← load (operand l env m e) | none
    return .location b o .full (.dereference hv)
  | .field e field _ => do
    let ⟨.pointer b o, hv⟩ ← load (operand l env m e) | none
    match ht : e.typeOf with
    | .struct c _ =>
      let ⟨(d, bf), hd⟩ ← ((clightModel p r).structFieldOffset c field).attach
      return .location b (Offset.add o d) bf (.structField hv ht hd)
    | .union c _ =>
      let ⟨(d, bf), hd⟩ ← ((clightModel p r).unionFieldOffset c field).attach
      return .location b (Offset.add o d) bf (.unionField hv ht hd)
    | _ => none
  | .addressOf e _ => do
    let .location b o .full hl ← operand l env m e | none
    return .value (.pointer b o) (.addressOf hl)
  | .unary op e _ => do
    let ⟨v, hv⟩ ← load (operand l env m e)
    let ⟨result, ho⟩ ← ((clightModel p r).unary op v e.typeOf m).attach
    return .value result (.unary hv ho)
  | .binary op a b _ => do
    let ⟨v, hv⟩ ← load (operand l env m a)
    let ⟨w, hw⟩ ← load (operand l env m b)
    let ⟨result, ho⟩ ← ((clightModel p r).binary op v a.typeOf w b.typeOf m).attach
    return .value result (.binary hv hw ho)
  | .cast e t => do
    let ⟨v, hv⟩ ← load (operand l env m e)
    let ⟨w, hw⟩ ← ((clightModel p r).cast v e.typeOf t m).attach
    return .value w (.cast hv hw)
  | .constInt n _ => some (.value (.int n) .constInt)
  | .constLong n _ => some (.value (.long n) .constLong)
  | .constFloat n _ => some (.value (.float n) .constFloat)
  | .constSingle n _ => some (.value (.single n) .constSingle)
  | .tempVariable x _ => do
    let ⟨v, hv⟩ ← (env x).attach
    return .value v (.temp hv)
  | .sizeOf t _ => some (.value _ (.sizeOf (measured := t)))
  | .alignOf t _ => some (.value _ (.alignOf (measured := t)))

private def eval (l : LocalEnvironment M) (env : TempEnvironment M) (m : Memory.State)
    (e : Clight.Expr) := load (operand l env m e)

private def arguments (l : LocalEnvironment M) (env : TempEnvironment M) (m : Memory.State) :
    (es : List Clight.Expr) → (ts : List Clight.CType) →
    Option { vs // EvalExprList M l env m es ts vs }
  | [], [] => some ⟨[], .nil⟩
  | e :: es, t :: ts => do
    let ⟨v, hv⟩ ← eval l env m e
    let ⟨w, hw⟩ ← ((clightModel p r).cast v e.typeOf t m).attach
    let ⟨ws, hs⟩ ← arguments l env m es ts
    return ⟨w :: ws, .cons hv hw hs⟩
  | _, _ => none
/-- Partial executable step for the statements generated by EmitC. Failure is inconclusive. -/
def next (handler : Handler r) : (q : Q) → Option { s // Next q s }
  | .calling (.internal f) vs k m => do
    let xs := f.parameters ++ f.variables
    if h : (xs.map Prod.fst).Nodup then
      let a := allocate (emptyLocalEnvironment M) m xs
      let ⟨m', hb⟩ ← bindArgs a.val.1 a.val.2 f.parameters vs
      return ⟨.executing f f.body k a.val.1 (createUndefinedTemps M f.temporaries) m',
        internalStep id (.internalFunction (.intro _ h a.property hb rfl))⟩
    else none
  | .calling (.external ef _ _ _) vs k m => do
    let ⟨out, he⟩ ← handler ef vs m
    return ⟨.returning out.1 k out.2, externalStep he⟩
  | .returning v (.call x f l env k) m =>
    some ⟨.executing f .skip k l (setOptionalTemp x v env) m, internalStep id .returnState⟩
  | .executing f (.sequence a b) k l env m =>
    some ⟨.executing f a (.sequence b k) l env m, internalStep id .sequence⟩
  | .executing f .skip (.sequence b k) l env m =>
    some ⟨.executing f b k l env m, internalStep id .skipSequence⟩
  | .executing f (.label _ a) k l env m =>
    some ⟨.executing f a k l env m, internalStep id .label⟩
  | .executing f (.goto label) k l env m => do
    let ⟨(a,k'), ha⟩ ← (findLabel label f.body k.callContinuation).attach
    return ⟨.executing f a k' l env m, internalStep id (.goto ha)⟩
  | .executing f (.call x fn args) k l env m => do
    let ⟨(ts,t,cc), hc⟩ ← ((clightModel p r).classifyFunction fn.typeOf).attach
    let ⟨v, hv⟩ ← eval l env m fn
    let ⟨vs, ha⟩ ← arguments l env m args ts
    let ⟨g, hg⟩ ← ((clightModel p r).findFunction v).attach
    if ht : typeBeq (fundefType g) (.function ts t cc) then
      return ⟨.calling g vs (.call x f l env k) m, internalStep id
        (.call hc hv ha hg (eq_of_typeBeq ht))⟩
    else none
  | .executing f (.assign left e) k l env m => do
    let .location b o bf hb ← operand l env m left | none
    let t := left.typeOf
    let ⟨v, hv⟩ ← eval l env m e
    let ⟨w, hw⟩ ← ((clightModel p r).cast v e.typeOf t m).attach
    let ⟨m', hm⟩ ← (Memory.assignLocation p.composites t m b o bf w).attach
    return ⟨.executing f .skip k l env m', internalStep id (.assign hb hv hw hm)⟩
  | .executing f (.setTemp x e) k l env m => do
    let ⟨v, hv⟩ ← eval l env m e
    return ⟨.executing f .skip k l (env.set x v) m, internalStep id (.setTemp hv)⟩
  | .executing f (.ifThenElse e a b) k l env m => do
    let ⟨v, hv⟩ ← eval l env m e
    let ⟨d, hd⟩ ← ((clightModel p r).boolValue v e.typeOf m).attach
    return ⟨.executing f (if d then a else b) k l env m, internalStep id (.ifThenElse hv hd)⟩
  | .executing f (.switch e cases) k l env m => do
    let ⟨v, hv⟩ ← eval l env m e
    let ⟨a, ha⟩ ← ((clightModel p r).switchArgument v e.typeOf).attach
    return ⟨.executing f (sequenceOfLabeledStatements (selectSwitch a cases))
      (.switch k) l env m, internalStep id (.switch hv ha)⟩
  | .executing f .skip (.switch k) l env m =>
    some ⟨.executing f .skip k l env m, internalStep id .skipSwitch⟩
  | .executing f .break (.switch k) l env m =>
    some ⟨.executing f .skip k l env m, internalStep id .breakSwitch⟩
  | .executing f (.return (some e)) k l env m => do
    let ⟨v, hv⟩ ← eval l env m e
    let ⟨w, hw⟩ ← ((clightModel p r).cast v e.typeOf f.returnType m).attach
    let ⟨m', hm⟩ ← (m.freeList ((clightModel p r).blocksOfLocals l)).attach
    return ⟨.returning w k.callContinuation m', internalStep id (.returnSome hv hw hm)⟩
  | .executing _ (.return none) k l _ m => do
    let ⟨m', hm⟩ ← (m.freeList ((clightModel p r).blocksOfLocals l)).attach
    return ⟨.returning Value.undefined k.callContinuation m', internalStep id (.returnNone hm)⟩
  | _ => none


private def terminal : Q → Option Value
  | .returning v .stop _ => some v
  | _ => none

/-- Replay at most `fuel` transitions, accepting only at the outer return. -/
def run (handler : Handler r) : Nat → Q → Option Value
  | 0, q => terminal q
  | n+1, q => match terminal q with
    | some v => some v
    | none => (next handler q).bind fun s => run handler n s.val

private theorem beforeReturn {q : Q} {k : Continuation M} (call : k.IsCall)
    (hn : terminal q = none) (v : Value) (m : Memory.State) :
    q.rebase k ≠ .returning v k m := by
  intro e
  cases q with
  | returning _ c _ =>
    have hc : c.rebase k = k := (State.returning.inj e).2.1
    have hk := Continuation.isCall_of_rebase (hc.symm ▸ call : (c.rebase k).IsCall)
    cases c with
    | stop => contradiction
    | call => exact Continuation.call_rebase_ne _ _ _ _ _ hc
    | _ => exact hk.elim
  | _ => contradiction

/-- Replay once at `stop`. Each successor commutes with placing the call in any
caller, and every actual step before the outer return is such a successor. -/
private theorem run_sound {handler : Handler r} {fuel : Nat} {q : Q} {v : Value}
    (h : run handler fuel q = some v) (f : Clight.Function) (x : ClightCall p r)
    (call : x.continuation.IsCall) :
    (clightSystem p r f).Halts x (q.rebase x.continuation) ∧
      ∀ y, (clightSystem p r f).Ends x (q.rebase x.continuation) y → y = v := by
  have base := Continuation.callContinuation_of_isCall call
  suffices final : ∀ q v, terminal (p := p) (r := r) q = some v →
      (clightSystem p r f).Halts x (q.rebase x.continuation) ∧
        ∀ y, (clightSystem p r f).Ends x (q.rebase x.continuation) y → y = v by
    induction fuel generalizing q with
    | zero => exact final _ _ h
    | succ n ih =>
      rw [run] at h
      split at h
      · next w he => exact final _ _ (he.trans h)
      · next hn =>
        obtain ⟨⟨s, hs⟩, _, tail⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨halts, value⟩ := ih tail
        have unique {t s'} (step : Step M (Clight1FunctionEntry p r)
            (q.rebase x.continuation) t s') : s' = s.rebase x.continuation := by
          obtain ⟨_, step', rfl⟩ := Step.unrebase call (fun _ _ e => by
            cases e
            contradiction) step
          rw [hs.unique step']
        constructor
        · obtain ⟨t, step⟩ := hs.step
          refine .step ⟨_, t, Step.rebase call step⟩ ?_
          rintro q' ⟨_, step'⟩
          rw [unique step']
          exact halts
        · intro y e
          cases e with
          | final e =>
            obtain ⟨m, he⟩ := e
            rw [base] at he
            exact False.elim (beforeReturn call hn y m he)
          | step _ step e =>
            obtain ⟨t, step⟩ := step
            rw [unique step] at e
            exact value y e
  intro q v hq
  unfold terminal at hq
  split at hq
  · next w m =>
    cases hq
    refine ⟨.final ⟨m, by rw [base]; rfl⟩, ?_⟩
    intro y e
    cases e with
    | final e =>
      obtain ⟨m', he⟩ := e
      rw [base] at he
      cases he
      rfl
    | step hn _ _ => exact False.elim (hn v ⟨m, by rw [base]; rfl⟩)
  · contradiction

/-- The memory used at entry is explicit in the claim. A missing memory cannot
satisfy the execution check. -/
def inputsAt (p : CheckedProgram) (r : Runtime.Interface) (args : List Value)
    (start : Option Memory.State) : Inputs Unit (ClightCall p r) where
  Rep _ x := x.arguments = args ∧ x.memory = start.getD Memory.empty ∧ x.continuation.IsCall
  covers _ := ⟨⟨args, _, .stop⟩, rfl, rfl, trivial⟩

/-- A closed call from the checked program's initialized globals. -/
def inputs (p : CheckedProgram) (r : Runtime.Interface) (args : List Value) :=
  inputsAt p r args (Global.initialMemory p.input)

/-- Find the actual entry in the linked program. Keep it in the certificate so the
kernel also checks that it is the function selected from the recording. -/
def entry? (p : CheckedProgram) (id : Clight.Ident) : Option Clight.Function :=
  match lookupKey id.toNat p.input.definitions with
  | some (.function (.internal f)) => some f
  | _ => none

def checkFrom (start : Option Memory.State) (p : CheckedProgram) (handler : Handler r) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) : Option (Clight.Function × Value) := do
  let f ← entry? p id
  let m ← start
  let v ← run (p := p) handler fuel (.calling (.internal f) args .stop m)
  return (f, v)

def check (p : CheckedProgram) (handler : Handler r) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) :=
  checkFrom (Global.initialMemory p.input) p handler id args fuel

/-- Lift replay from the supplied entry memory to every caller continuation.
The replay bound limits the check, not the executions covered by the theorem. -/
theorem totalFrom {B : Type} (start : Option Memory.State) (p : CheckedProgram) (handler : Handler r) (id : Clight.Ident)
    (f : Clight.Function) (args : List Value) (fuel : Nat) (out : B → Value)
    (inj : ∀ a b, out a = out b → a = b) (spec : B)
    (h : checkFrom start p handler id args fuel = some (f, out spec)) :
    TotalCorrect (clightSystem p r f) (inputsAt p r args start) (clightOutputs p r out inj)
      (fun _ => spec) := by
  obtain ⟨g, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have sound (x : ClightCall p r) (hx : (inputsAt p r args start).Rep () x) :
      (clightSystem p r f).Halts x ((clightSystem p r f).start x) ∧
        ∀ y, (clightSystem p r f).Run x y → y = out spec := by
    rcases x with ⟨vs, mem, k⟩
    change vs = args ∧ mem = _ ∧ k.IsCall at hx
    obtain ⟨rfl, rfl, hk⟩ := hx
    rw [hm]
    exact run_sound hv f _ hk
  exact ⟨fun _ x hx => (sound x hx).2, fun _ x hx => (sound x hx).1⟩

/-- Specialize the entry memory to the program’s initial global memory. -/
theorem total {B : Type} (p : CheckedProgram) (handler : Handler r) (id : Clight.Ident)
    (f : Clight.Function) (args : List Value) (fuel : Nat) (out : B → Value)
    (inj : ∀ a b, out a = out b → a = b) (spec : B)
    (h : check p handler id args fuel = some (f, out spec)) :
    TotalCorrect (clightSystem p r f) (inputs p r args) (clightOutputs p r out inj)
      (fun _ => spec) :=
  totalFrom (Global.initialMemory p.input) p handler id f args fuel out inj spec h

end CertiLean.EndToEnd.Replay
