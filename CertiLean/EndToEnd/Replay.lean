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

/-- Select an updated row with a direct Boolean elimination on the injective block key.
This test runs at each skipped block for every byte accessed by the kernel. -/
private def putRow {α : Type} (rows : Block → α) (b : Block) (row : α) (q : Block) : α :=
  Bool.casesOn (motive := fun _ => α) (q.toNat == b.toNat) (rows q) row

/-- The natural keys identify exactly the same blocks as the memory model. -/
private theorem putRow_eq {α : Type} (rows : Block → α) (b : Block) (row : α) :
    putRow rows b row = Memory.updateBlock rows b row := by
  funext q
  by_cases eq : q = b
  · simp [eq, putRow, Memory.updateBlock]
  · have ne : q.toNat ≠ b.toNat := fun h => eq (Clight.Positive.toNat_injective h)
    simp [eq, beq_eq_false_iff_ne.mpr ne, putRow, Memory.updateBlock]

/-- Unpack the incoming memory once per local. This keeps earlier permission
and content maps out of chains of projections during kernel evaluation. -/
private def allocateLocal (m : Memory.State) (high : Int) : Memory.State × Block :=
  match m with
  | ⟨contents, current, maximum, b⟩ =>
    let perm := fun off : Int => if 0 ≤ off ∧ off < high then some Memory.Permission.freeable else none
    (⟨putRow contents b (fun _ => .undefined), putRow current b perm,
      putRow maximum b perm, FrontendHelpers.positiveSucc b⟩, b)

/-- An optimized local allocation has exactly the prescribed memory and identifier. -/
private theorem allocateLocal_eq (m : Memory.State) (high : Int) :
    m.allocate 0 high = allocateLocal m high := by
  cases m
  simp only [allocateLocal, putRow_eq, Memory.State.allocate]

private def allocate (l : LocalEnvironment M) (m : Memory.State) :
    (xs : List (Clight.Ident × Clight.CType)) →
      { res : LocalEnvironment M × Memory.State //
        AllocateVariables M (allocator p r) l m xs res.1 res.2 }
  | [] => ⟨(l, m), .nil _ _⟩
  | (x, t) :: xs =>
    let a := allocateLocal m ((clightModel p r).sizeOf t)
    let b := allocate (l.set x (a.2, t)) a.1 xs
    ⟨b.val, .cons _ _ _ _ _ _ _ _ _ (allocateLocal_eq _ _) b.property⟩

private def localBlock (l : LocalEnvironment M) (x : Clight.Ident) (t : Clight.CType) :
    Option { b : Block // l x = some (b, t) } := do
  let ⟨(b, u), h⟩ ← (l x).attach
  if eq : typeBeq u t then
    return ⟨b, by rw [← eq_of_typeBeq eq]; exact h⟩
  else none

/-- Dispatch by block before decoding offsets. Unpack the input once so later
reads of a parameter do not have to unfold projections of every earlier store. -/
private def store (m : Memory.State) (chunk : Clight.MemoryChunk) (b : Block) (off : Int)
    (v : Value) : Option Memory.State :=
  match m with
  | ⟨contents, current, maximum, nextBlock⟩ =>
    if m.validAccess chunk b off .writable then
      let row := Memory.setCells (Memory.encode chunk v) off (contents b)
      some ⟨putRow contents b row, current, maximum, nextBlock⟩
    else none

/-- The row update changes neither the permission check nor the encoded bytes. -/
private theorem store_eq (m : Memory.State) (chunk : Clight.MemoryChunk) (b : Block)
    (off : Int) (v : Value) : store m chunk b off v = m.store chunk b off v := by
  cases m
  simp only [store, putRow_eq, Memory.State.store]

/-- Use the row update for full by-value assignments, including parameter binding.
Object copies and bitfields still use the general Clight operation. -/
private def assign (ce : CompositeEnvironment) (t : Clight.CType) (m : Memory.State)
    (b : Block) (o : Offset) (bf : Bitfield) (v : Value) : Option Memory.State :=
  match bf, accessMode t with
  | .full, .byValue chunk =>
    if o.toNat + Memory.chunkSize chunk ≤ 2 ^ 64 then store m chunk b (.ofNat o.toNat) v
    else none
  | _, _ => Memory.assignLocation ce t m b o bf v

/-- A by-value access uses exactly the address bound from CompCert's pointer store. -/
private theorem assign_eq (ce : CompositeEnvironment) (t : Clight.CType) (m : Memory.State)
    (b : Block) (o : Offset) (bf : Bitfield) (v : Value) :
    assign ce t m b o bf v = Memory.assignLocation ce t m b o bf v := by
  unfold assign
  split
  · rename_i chunk mode
    simp only [Memory.assignLocation, mode, Memory.State.storePointer, store_eq]
  · rfl

private def bindArgs (l : LocalEnvironment M) (m : Memory.State) :
    (xs : List (Clight.Ident × Clight.CType)) → (vs : List Value) →
      Option { m' // BindParameters M l m xs vs m' }
  | [], [] => some ⟨m, .nil _⟩
  | (x,t) :: xs, v :: vs => do
    let ⟨b, hb⟩ ← localBlock l x t
    let ⟨m', hm⟩ ← (assign p.composites t m b Offset.zero .full v).attach
    let ⟨m'', tail⟩ ← bindArgs l m' xs vs
    return ⟨m'', .cons _ _ _ _ _ _ _ _ _ hb ((assign_eq _ _ _ _ _ _ _).symm.trans hm) tail⟩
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
/-- Select a block before testing the byte interval. Keeping this selector directly in
the row avoids unfolding both `clearLocal` and `putRow` for every byte of a skipped block. -/
private def clearLocal (map : Block → Int → Option Memory.Permission)
    (block : Block) (low high : Int) :=
  fun q => Bool.casesOn (motive := fun _ => Int → Option Memory.Permission)
    (q.toNat == block.toNat) (map q)
    (fun i => if low ≤ i ∧ i < high then none else map block i)

/-- Reordering the block and interval tests preserves every permission. -/
private theorem clearLocal_eq (map : Block → Int → Option Memory.Permission)
    (block : Block) (low high : Int) :
    clearLocal map block low high = Memory.clearRange map block low high := by
  change putRow map block (fun i => if low ≤ i ∧ i < high then none else map block i) = _
  funext b i
  by_cases h : b = block <;> simp [h, putRow_eq, Memory.updateBlock, Memory.clearRange]

/-- Release local blocks with the same freeability test and interval updates
as Clight, dispatching by block before inspecting individual bytes. -/
private def freeLocals (m : Memory.State) : List (Block × Int × Int) → Option Memory.State
  | [] => some m
  | (b, lo, hi) :: rest =>
    if m.rangePermission .current b lo hi .freeable then
      match m with
      | ⟨contents, current, maximum, nextBlock⟩ =>
        freeLocals ⟨contents, clearLocal current b lo hi, clearLocal maximum b lo hi, nextBlock⟩ rest
    else none

/-- Expanding the update at each release yields the specified free list,
including a failed free at any point. -/
private theorem freeLocals_eq (m : Memory.State) (xs : List (Block × Int × Int)) :
    freeLocals m xs = m.freeList xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, lo, hi⟩ := x
    cases m
    rw [freeLocals, Memory.State.freeList, Memory.State.free]
    split <;> simp only [clearLocal_eq, ih]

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
    let ⟨m', hm⟩ ← (assign p.composites t m b o bf w).attach
    return ⟨.executing f .skip k l env m',
      internalStep id (.assign hb hv hw ((assign_eq _ _ _ _ _ _ _).symm.trans hm))⟩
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
    let ⟨m', hm⟩ ← (freeLocals m ((clightModel p r).blocksOfLocals l)).attach
    return ⟨.returning w k.callContinuation m',
      internalStep id (.returnSome hv hw ((freeLocals_eq _ _).symm.trans hm))⟩
  | .executing _ (.return none) k l _ m => do
    let ⟨m', hm⟩ ← (freeLocals m ((clightModel p r).blocksOfLocals l)).attach
    return ⟨.returning Value.undefined k.callContinuation m',
      internalStep id (.returnNone ((freeLocals_eq _ _).symm.trans hm))⟩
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

/-- Enter the next statement directly when the caller is resuming a sequence.
These forms only move the continuation and install the return value. -/
def expose : Q → Q
  | .returning v (.call x f l env (.sequence (.sequence a b) k)) m =>
    .executing f a (.sequence b k) l (setOptionalTemp x v env) m
  | .returning v (.call x f l env (.sequence a k)) m =>
    .executing f a k l (setOptionalTemp x v env) m
  | .executing f .skip (.sequence (.sequence a b) k) l env m =>
    .executing f a (.sequence b k) l env m
  | .executing f .skip (.sequence a k) l env m =>
    .executing f a k l env m
  | .executing f (.sequence a b) k l env m =>
    .executing f a (.sequence b k) l env m
  | q => q

/-- A property that propagates backwards through checked steps also propagates
through a statement boundary. In particular a nested call can keep the final
memory and its uniqueness proof while using the same rounds as the outer call. -/
theorem of_expose {P : Q → Prop} (back : ∀ {q q' : Q}, Next q q' → P q' → P q)
    {q : Q} (h : P (expose q)) : P q := by
  unfold expose at h
  split at h
  · exact back (internalStep id .returnState)
      (back (internalStep id .skipSequence) (back (internalStep id .sequence) h))
  · exact back (internalStep id .returnState) (back (internalStep id .skipSequence) h)
  · exact back (internalStep id .skipSequence) (back (internalStep id .sequence) h)
  · exact back (internalStep id .skipSequence) h
  · exact back (internalStep id .sequence) h
  · exact h

/-- Expand the bookkeeping at a statement boundary into zero to three ordinary
Clight transitions. The single-step checker computes exactly the exposed state. -/
private theorem expose_sound (handler : Handler r) (q : Q) (n : Nat) :
    ∃ k, n ≤ k ∧ k ≤ n + 3 ∧ run handler k q = run handler n (expose q) := by
  unfold expose
  split
  · exact ⟨n + 3, by omega, Nat.le_refl _, rfl⟩
  · exact ⟨n + 2, by omega, by omega, rfl⟩
  · exact ⟨n + 2, by omega, by omega, rfl⟩
  · exact ⟨n + 1, by omega, by omega, rfl⟩
  · exact ⟨n + 1, by omega, by omega, rfl⟩
  · exact ⟨n, by omega, by omega, rfl⟩

/-- Each round handles a statement boundary and one ordinary checked transition.
An outer return still succeeds with no fuel left. -/
def rounds (handler : Handler r) : Nat → Q → Option Value
  | 0, q => terminal q
  | n+1, q =>
    let s := expose q
    match terminal s with
    | some v => some v
    | none => (next handler s).bind fun t => rounds handler n t.val

/-- Any successful batch replay is also a single-step replay with at most four
transitions per round. All results therefore use the same Clight soundness proof. -/
theorem rounds_sound {handler : Handler r} {fuel : Nat} {q : Q} {v : Value}
    (h : rounds handler fuel q = some v) :
    ∃ k, k ≤ 4 * fuel ∧ run handler k q = some v := by
  induction fuel generalizing q with
  | zero => exact ⟨0, Nat.zero_le _, h⟩
  | succ n ih =>
    simp only [rounds] at h
    suffices ∃ j, j ≤ 4 * n + 1 ∧ run handler j (expose q) = some v by
      obtain ⟨j, limit, ok⟩ := this
      obtain ⟨k, _, bound, eq⟩ := expose_sound handler q j
      exact ⟨k, by omega, eq.trans ok⟩
    split at h
    · next w eq => exact ⟨0, Nat.zero_le _, eq.trans h⟩
    · next eq =>
      obtain ⟨t, step, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, bound, ok⟩ := ih tail
      refine ⟨k + 1, by omega, ?_⟩
      rw [run, eq]
      simp only [step, Option.bind_some, ok]

/-- A completed execution remains completed if given more steps. -/
private theorem run_more {handler : Handler r} {n k : Nat} {q : Q} {v : Value}
    (h : run handler n q = some v) (le : n ≤ k) : run handler k q = some v := by
  induction n generalizing q k with
  | zero =>
    change terminal q = some v at h
    cases k with
    | zero => exact h
    | succ k => rw [run, h]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [run] at h ⊢
      split at h
      · exact h
      · obtain ⟨s, step, tail⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨s, step, ih tail (by omega)⟩

/-- Every successful single-step replay also succeeds with the same number
of rounds, on the same state and handler, with exactly the same result. -/
theorem rounds_complete {handler : Handler r} {fuel : Nat} {q : Q} {v : Value}
    (h : run handler fuel q = some v) : rounds handler fuel q = some v := by
  induction fuel generalizing q with
  | zero => exact h
  | succ n ih =>
    obtain ⟨k, lower, _, eq⟩ := expose_sound handler q (n + 1)
    have rest := eq.symm.trans (run_more h lower)
    rw [run] at rest
    simp only [rounds]
    split at rest
    · exact rest
    · obtain ⟨s, step, tail⟩ := Option.bind_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr ⟨s, step, ih tail⟩

/-- Check a call in rounds from the caller's chosen initial memory. -/
def checkRounds (start : Option Memory.State) (p : CheckedProgram) (handler : Handler r)
    (id : Clight.Ident) (args : List Value) (fuel : Nat) : Option (Clight.Function × Value) := do
  let f ← entry? p id
  let m ← start
  let v ← rounds (p := p) handler fuel (.calling (.internal f) args .stop m)
  return (f, v)

/-- One transition after at most three continuation changes. -/
def stepBound (fuel : Nat) := 4 * fuel

/-- Convert a round certificate into the original single-step execution equation.
The handler and its own runtime budget stay fixed throughout the conversion. -/
theorem checkFrom_of_rounds (start : Option Memory.State) (p : CheckedProgram) (handler : Handler r)
    (id : Clight.Ident) (args : List Value) (fuel : Nat) (out : Clight.Function × Value)
    (h : checkRounds start p handler id args fuel = some out) :
    checkFrom start p handler id args (stepBound fuel) = some out := by
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, le, runOk⟩ := rounds_sound hv
  exact Option.bind_eq_some_iff.mpr ⟨f, hf, Option.bind_eq_some_iff.mpr
    ⟨m, hm, Option.bind_eq_some_iff.mpr ⟨v, run_more runOk le, h⟩⟩⟩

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
