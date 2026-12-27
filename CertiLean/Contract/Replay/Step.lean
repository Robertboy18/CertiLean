/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Unrebase
public import CertiLean.Contract.Runtime.CalledExternalsKey

import all CertiLean.CompCert.V318.Semantics.Model

/-!
# Checked execution of one Clight step

One step packages its successor with the Clight derivation and uniqueness at that state.
An external operation needs both properties, even if only one branch of the program uses it.
-/

@[expose] public section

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

/-- A checker for the external calls of `r`: on an external function, argument values and
memory it returns the result value and memory with their `Effect`, or `none` when it does not
decide the call. `next` uses it for external function calls and builtins. -/
abbrev Handler (r : Runtime.Interface) :=
  (ef : Clight.ExternalFunction) → (args : List Value) → (m : Memory.State) →
    Option { out // Effect r ef args m out }

/-- The step is valid and no alternative successor is possible. -/
structure Next (q q' : Q) : Prop where
  step : ∃ t, Step M (Clight1FunctionEntry p r) q t q'
  unique : ∀ {t s}, Step M (Clight1FunctionEntry p r) q t s → s = q'

/-- A deterministic internal transition provides its own successor certificate. -/
theorem internalStep {q q' : Q} (internal : ¬q.CallsExternal)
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

/-- Keep the model's identifier order, comparing the numeric keys already
used to index local memory. Equal keys replace an existing binding. -/
private def orderedInsert {β : Type} (x : Clight.Ident) (v : β × Clight.CType) :
    List (Clight.Ident × β × Clight.CType) → List (Clight.Ident × β × Clight.CType)
  | [] => [(x,v)]
  | y :: ys =>
    if x.toNat == y.1.toNat then (x,v) :: ys
    else if x.toNat < y.1.toNat then (x,v) :: y :: ys
    else y :: orderedInsert x v ys

/-- The cleanup order is unchanged, including on shadowed identifiers. -/
private theorem orderedInsert_eq (l : LocalEnvironment M) (x : Clight.Ident)
    (v : (M).Block × Clight.CType) : orderedInsert x v l.elements = (l.set x v).elements := by
  unfold LocalEnvironment.set
  dsimp only
  generalize l.elements = xs
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    suffices ∀ tail, orderedInsert x v ys = tail →
        orderedInsert x v (y :: ys) =
          if x = y.1 then (x, v) :: ys
          else if x.toNat < y.1.toNat then (x, v) :: y :: ys
          else y :: tail from this _ ih
    rintro tail rfl
    rw [orderedInsert]
    by_cases h : x = y.1
    · simp [h]
    · have ne : x.toNat ≠ y.1.toNat := fun e => h (Clight.Positive.toNat_injective e)
      simp [h, ne]

/-- Use the existing numeric row update and the ordered numeric insertion
for the lookup table and its list of bindings. -/
private def install (l : LocalEnvironment M) (x : Clight.Ident) (v : (M).Block × Clight.CType) :
    LocalEnvironment M where
  lookup := putRow l.lookup x (some v)
  elements := orderedInsert x v l.elements
  elementsOrdered := by rw [orderedInsert_eq]; exact (l.set x v).elementsOrdered
  elementsLookup := by
    rw [putRow_eq, orderedInsert_eq]
    exact (l.set x v).elementsLookup

/-- Both projections agree with the model, including the cleanup order. -/
private theorem install_eq (l : LocalEnvironment M) (x : Clight.Ident)
    (v : (M).Block × Clight.CType) : install (p := p) (r := r) l x v = l.set x v := by
  unfold install
  simp only [putRow_eq, orderedInsert_eq]
  rfl

private def allocate (l : LocalEnvironment M) (m : Memory.State) :
    (xs : List (Clight.Ident × Clight.CType)) →
      { res : LocalEnvironment M × Memory.State //
        AllocateVariables M (allocator p r) l m xs res.1 res.2 }
  | [] => ⟨(l, m), .nil _ _⟩
  | (x, t) :: xs =>
    let a := allocateLocal m ((clightModel p r).sizeOf t)
    let b := allocate (install (p := p) (r := r) l x (a.2, t)) a.1 xs
    ⟨b.val, .cons _ _ _ _ _ _ _ _ _ (allocateLocal_eq _ _)
      (install_eq (p := p) (r := r) l x (a.2, t) ▸ b.property)⟩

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

/-- A builtin evaluates its arguments in the caller. Their uniqueness
lets us use the same runtime effect certificate as an external call. -/
private theorem builtinStep {f : Clight.Function} {k : Continuation M}
    {l : LocalEnvironment M} {env : TempEnvironment M} {m : Memory.State}
    {x ef ts es vs out} (args : EvalExprList M l env m es ts vs)
    (effect : Effect r ef vs m out) :
    Next (.executing f (.builtin x ef ts es) k l env m)
      (.executing f .skip k l (setOptionalTemp x out.1 env) out.2) := by
  obtain ⟨trace, call⟩ := effect.call
  refine ⟨⟨trace, .builtin args call⟩, ?_⟩
  intro t s step
  cases step with
  | builtin otherArgs otherCall =>
    cases EvalExprList.unique (stepFunctional p r).toEvalFunctional args otherArgs
    obtain ⟨rfl, rfl⟩ := effect.unique otherCall
    rfl

/-- Falling off the end of a function releases its locals and returns
the undefined value to the caller. No loop or sequence frame may be skipped. -/
private def fallThrough (f : Clight.Function) (k : Continuation M)
    (l : LocalEnvironment M) (env : TempEnvironment M) (m : Memory.State) (call : k.IsCall) :
    Option { s // Next (.executing f .skip k l env m) s } := do
  let ⟨m', hm⟩ ← (freeLocals m ((clightModel p r).blocksOfLocals l)).attach
  return ⟨.returning Value.undefined k m', internalStep id
    (.skipCall call ((freeLocals_eq _ _).symm.trans hm))⟩

/-- Screen local identifiers with a 256-kilobit table. Each update sets one
bit. Reducing keys modulo a prime avoids depending on their low bits alone. -/
private def freshNames (seen : Nat) : List Clight.Ident → Bool
  | [] => true
  | x :: xs =>
    let i := x.toNat % 262139
    if seen.testBit i then false else freshNames (seen ||| 2 ^ i) xs

/-- A successful scan excludes every previously marked key and all
duplicates in the suffix. No injectivity assumption on the hash is needed. -/
private theorem freshNames_sound {seen : Nat} {xs : List Clight.Ident}
    (ok : freshNames seen xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, seen.testBit (x.toNat % 262139) = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [freshNames] at ok
    split at ok
    · contradiction
    · rename_i missing
      obtain ⟨distinct, clear⟩ := ih ok
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff] at clear
      refine ⟨List.nodup_cons.mpr ⟨?_, distinct⟩, ?_⟩
      · intro mem
        simpa using (clear x mem).2
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · exact Bool.eq_false_iff.mpr missing
        · exact (clear y mem).1

/-- Use the bitset only for larger local environments. Short lists and hash
collisions use exact comparisons of the injective natural-number keys. -/
private def distinctLocals (xs : List Clight.Ident) : Decidable xs.Nodup :=
  if h : decide (32 ≤ xs.length) && freshNames 0 xs then
    isTrue (freshNames_sound ((Bool.and_eq_true _ _).mp h).2).1
  else if h : (xs.map Clight.Positive.toNat).Nodup then
    isTrue (List.Pairwise.of_map Clight.Positive.toNat
      (fun _ _ ne eq => ne (congrArg Clight.Positive.toNat eq)) h)
  else
    isFalse fun nodup => h (List.pairwise_map.mpr
      (nodup.imp fun ne eq => ne (Clight.Positive.toNat_injective eq)))

/-- Executable Clight step. Failed operand checks and unsupported external
effects remain inconclusive. -/
@[no_expose] def next (handler : Handler r) : (q : Q) → Option { s // Next q s }
  | .calling (.internal f) vs k m => do
    let xs := f.parameters ++ f.variables
    let _ : Decidable (xs.map Prod.fst).Nodup := distinctLocals (xs.map Prod.fst)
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
  | .executing f .continue (.sequence _ k) l env m =>
    some ⟨.executing f .continue k l env m, internalStep id .continueSequence⟩
  | .executing f .break (.sequence _ k) l env m =>
    some ⟨.executing f .break k l env m, internalStep id .breakSequence⟩
  | .executing f (.loop a b) k l env m =>
    some ⟨.executing f a (.loopBody a b k) l env m, internalStep id .loop⟩
  | .executing f .skip (.loopBody a b k) l env m =>
    some ⟨.executing f b (.loopIncrement a b k) l env m, internalStep id .skipLoopBody⟩
  | .executing f .continue (.loopBody a b k) l env m =>
    some ⟨.executing f b (.loopIncrement a b k) l env m, internalStep id .continueLoopBody⟩
  | .executing f .break (.loopBody _ _ k) l env m =>
    some ⟨.executing f .skip k l env m, internalStep id .breakLoopBody⟩
  | .executing f .skip (.loopIncrement a b k) l env m =>
    some ⟨.executing f (.loop a b) k l env m, internalStep id .skipLoopIncrement⟩
  | .executing f .break (.loopIncrement _ _ k) l env m =>
    some ⟨.executing f .skip k l env m, internalStep id .breakLoopIncrement⟩
  | .executing f .continue (.switch k) l env m =>
    some ⟨.executing f .continue k l env m, internalStep id .continueSwitch⟩
  | .executing f .skip .stop l env m => fallThrough f .stop l env m trivial
  | .executing f .skip (.call x g l' env' k) l env m =>
    fallThrough f (.call x g l' env' k) l env m trivial
  | .executing f (.builtin x ef ts es) k l env m => do
    let ⟨vs, ha⟩ ← arguments l env m es ts
    let ⟨out, he⟩ ← handler ef vs m
    return ⟨.executing f .skip k l (setOptionalTemp x out.1 env) out.2, builtinStep ha he⟩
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


/-! ## Completeness of the step checker -/

/-- The type comparison succeeds for every well-typed local lookup. -/
private theorem localBlock_ok {l : LocalEnvironment M} {x t b} (h : l x = some (b, t)) :
    localBlock l x t = some ⟨b, h⟩ := by
  rw [localBlock, Option.attach_eq_some _ ⟨_, h⟩]
  simp only [bind, Option.bind, Clight.typeBeq_self, dite_true]
  rfl

mutual
/-- Induction over expression and location judgments recovers the exact
dependent witness. In particular, taking an address requires no load. -/
private theorem operand_ok {l : LocalEnvironment M} {env : TempEnvironment M} {m : Memory.State}
    {e v} (h : EvalExpr M l env m e v) :
    load (operand l env m e) = some ⟨v, h⟩ := by
  match h with
  | .constInt | .constFloat | .constSingle | .constLong | .sizeOf | .alignOf => rfl
  | .temp ht =>
    rw [operand, Option.attach_eq_some _ ⟨_, ht⟩]
    rfl
  | .addressOf hl =>
    have ih := location_ok hl
    rw [operand, ih]
    rfl
  | .unary hv ho =>
    have ih := operand_ok hv
    rw [operand, ih]
    simp only [bind, Option.bind, Option.attach_eq_some _ ⟨_, ho⟩]
    rfl
  | .binary hl hr ho =>
    have i := operand_ok hl
    have j := operand_ok hr
    rw [operand, i]
    simp only [bind, Option.bind, j, Option.attach_eq_some _ ⟨_, ho⟩]
    rfl
  | .cast hv hc =>
    have ih := operand_ok hv
    rw [operand, ih]
    simp only [bind, Option.bind, Option.attach_eq_some _ ⟨_, hc⟩]
    rfl
  | .lvalue hl hd =>
    have ih := location_ok hl
    rw [ih]
    simp only [load, bind, Option.bind, Option.attach_eq_some _ ⟨_, hd⟩]
    rfl
termination_by structural h

/-- A location judgment replays without dereferencing the location. -/
private theorem location_ok {l : LocalEnvironment M} {env : TempEnvironment M} {m : Memory.State}
    {e b o bf} (h : EvalLValue M l env m e b o bf) :
    operand l env m e = some (.location b o bf h) := by
  match h with
  | .«local» hl =>
    rw [operand, dite_eq_right (by rw [hl]; simp), localBlock_ok hl]
    rfl
  | .global absent hg =>
    rw [operand, dite_eq_left absent, Option.attach_eq_some _ ⟨_, hg⟩]
    rfl
  | .dereference hp =>
    have ih := operand_ok hp
    rw [operand, ih]
    rfl
  | .structField hp ht hf
  | .unionField hp ht hf =>
    have ih := operand_ok hp
    change load (operand l env m _) = some ⟨Value.pointer _ _, _⟩ at ih
    rw [operand, ih]
    simp only [bind, Option.bind]
    split
    case h_3 => rename_i h1 h2; first | exact False.elim (h1 _ _ ht) | exact False.elim (h2 _ _ ht)
    all_goals rename_i eq; rw [ht] at eq; cases eq
    rw [Option.attach_eq_some _ ⟨_, hf⟩]
    rfl
termination_by structural h
end

/-- Replay casts each argument to its declared formal type. -/
private theorem arguments_ok {l : LocalEnvironment M} {env : TempEnvironment M} {m : Memory.State}
    {es ts vs} (h : EvalExprList M l env m es ts vs) :
    arguments l env m es ts = some ⟨vs, h⟩ := by
  induction h with
  | nil => rfl
  | cons he hc _ ih =>
    rw [arguments, eval, operand_ok he]
    simp only [bind, Option.bind, Option.attach_eq_some _ ⟨_, hc⟩, ih]
    rfl

/-- Parameter initialization recovers the same memory, including by-value stores. -/
private theorem bind_ok {l : LocalEnvironment M} {m xs vs m'}
    (h : BindParameters M l m xs vs m') : bindArgs l m xs vs = some ⟨m', h⟩ := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ lookup write _ ih =>
    erw [bindArgs]
    erw [localBlock_ok (p := p) (r := r) lookup]
    have store := (assign_eq p.composites _ _ _ Offset.zero .full _).trans write
    simp only [bind, Option.bind]
    erw [Option.attach_eq_some _ ⟨_, store⟩]
    simp only
    erw [ih]
    rfl

/-- Runtime obligations are local to actual external calls. For a builtin,
only the arguments produced by Clight evaluation need to be supported. -/
def Handles (handler : Handler r) : ClightSemantics.State M → Prop
  | .calling (.external ef ..) vs _ m => (handler ef vs m).isSome = true
  | .executing _ (.builtin _ ef ts es) _ l env m =>
    ∀ vs, EvalExprList M l env m es ts vs → (handler ef vs m).isSome = true
  | _ => True

/-- Any semantic step can be replayed when its runtime operation is handled.
Ordinary Clight steps require no handler property. -/
theorem next_complete {q q' : ClightSemantics.State M} {trace} {handler : Handler r}
    (step : Step M (Clight1FunctionEntry p r) q trace q') (ok : Handles handler q) :
    (next handler q).isSome = true := by
  cases step with
  | sequence | skipSequence | continueSequence | breakSequence | loop
  | skipLoopBody | continueLoopBody | breakLoopBody | skipLoopIncrement
  | breakLoopIncrement | skipSwitch | breakSwitch | continueSwitch | label | returnState => rfl
  | goto found =>
    rw [next, Option.attach_eq_some _ ⟨_, found⟩]
    rfl
  | setTemp he =>
    rw [next]
    simp only [eval, operand_ok he]
    rfl
  | ifThenElse he test | switch he test =>
    rw [next]
    simp only [eval, operand_ok he]
    simp only [bind, Option.bind, Option.attach_eq_some _ ⟨_, test⟩]
    rfl
  | builtin args _ =>
    obtain ⟨_, supported⟩ := Option.isSome_iff_exists.mp (ok _ args)
    rw [next, arguments_ok args]
    simp only [bind, Option.bind, supported]
    rfl
  | externalFunction _ =>
    obtain ⟨_, supported⟩ := Option.isSome_iff_exists.mp ok
    rw [next, supported]
    rfl
  | assign hl hr cast write =>
    have store := (assign_eq p.composites _ _ _ _ _ _).trans write
    rw [next, location_ok hl]
    simp only [bind, Option.bind, eval, operand_ok hr, Option.attach_eq_some _ ⟨_, cast⟩,
      Option.attach_eq_some _ ⟨_, store⟩]
    rfl
  | call classify fn args found type =>
    rw [next, Option.attach_eq_some _ ⟨_, classify⟩]
    simp only [bind, Option.bind, eval, operand_ok fn, arguments_ok args,
      Option.attach_eq_some _ ⟨_, found⟩]
    rw [dite_eq_left (by rw [type, Clight.typeBeq_self])]
    rfl
  | returnNone free =>
    have done := (freeLocals_eq _ _).trans free
    rw [next, Option.attach_eq_some _ ⟨_, done⟩]
    rfl
  | returnSome he cast free =>
    have done := (freeLocals_eq _ _).trans free
    rw [next]
    simp only [eval, operand_ok he]
    simp only [bind, Option.bind, Option.attach_eq_some _ ⟨_, cast⟩,
      Option.attach_eq_some _ ⟨_, done⟩]
    rfl
  | skipCall call free =>
    have done := (freeLocals_eq _ _).trans free
    rename_i k _
    cases k <;> try cases call
    all_goals
      rw [next]
      simp only [fallThrough, Option.attach_eq_some _ ⟨_, done⟩]
      rfl
  | internalFunction h =>
    cases h with
    | intro _ nodup alloc bound _ =>
      have unique := AllocateVariables.unique (allocator := allocator p r)
        (fun h g => Prod.mk.inj (h.symm.trans g)) alloc (allocate _ _ _).property
      obtain ⟨rfl, rfl⟩ := unique
      rw [next]
      simp only [dite_eq_left nodup, bind_ok bound]
      rfl

/-- Successful steps require handler coverage only for the external request
actually made. Builtin arguments are unique by expression determinism. -/
theorem handles_of_next {q : ClightSemantics.State M} {handler : Handler r}
    (ok : (next handler q).isSome = true) : Handles handler q := by
  cases q with
  | executing f s k l env m =>
    cases s <;> try trivial
    intro vs args
    rw [next, arguments_ok args] at ok
    exact Option.isSome_of_isSome_bind ok
  | calling fn vs k m =>
    cases fn <;> try trivial
    rw [next] at ok
    simp only [Handles]
    exact Option.isSome_of_isSome_bind ok
  | returning => trivial

end CertiLean.EndToEnd.Replay
