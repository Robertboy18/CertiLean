/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Once.InitRuns
public import CertiLean.EndToEnd.Closing.ForwardStatic
public import CertiLean.EndToEnd.Closing.Warm.CellInitial
public import CertiLean.EndToEnd.Claim.ImmediateCall
public import CertiLean.Source.Claim.FixedCall

/-!
# Source correctness of calls that read initialized cells

`OnceTotal.Correct` includes a returning run with the Lean value from the actual initial
memory, even for initializers that read other cells. It exhibits an initialized memory with
the same allocation frontier and the same contents outside the cells. From every
compatible warm caller, all executions of the function end with the encoding of the
Lean result. The proof uses the existing impure execution theorem for the entire
function. A readback proof supplies the source run for each Lean argument.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source CertiLean.Source.Model CertiLean.Source.Claim

namespace OnceTotal

variable {p : CheckedProgram} {depth : Nat} {table full : OnceStatics} {fn : Clight.Function}
  {d : Decl .impure} {k : Code .impure}

/-- A valid caller of an initialized function. The allocation, heap and reserved
blocks are witnessed together. A cold cell cannot supply an arbitrary value. -/
def Ready (p : CheckedProgram) (table : OnceStatics) (m : Memory.State) : Prop :=
  ∃ (reserved : Block → Prop) (w : BlockAllocation) (s : CertiLean.Runtime.State),
    AllocationStateRelation dispatcherIds reserved w s m ∧
    (∀ b, reserved b → m.validBlock b) ∧ table.Warm p.input reserved w m

/-- A concrete initialized memory agrees with the program's initial memory away
from the slots and synchronization cells. -/
def Filled (p : CheckedProgram) (table : OnceStatics) : Prop :=
  ∃ initial m, Global.initialMemory p.input = some initial ∧
    Ready p table m ∧ m.nextBlock = initial.nextBlock ∧
    ∀ b, ¬ OnceStatics.CellBlock p.input table.cells b → initial.AgreesAt m b

/-- Construct the caller for a table of distinct cells containing immediate words.
Storing those words leaves the allocation frontier and all other globals intact. -/
theorem filled (init : OnceInitialRefinesAt p depth table full fn d k)
    (included : ∀ e ∈ table.cells, e ∈ full.cells ∧ full.value e.1 = table.value e.1)
    (distinct : (table.cells.flatMap fun e => [e.2.1, e.2.2]).Nodup)
    (targets : ∀ e ∈ table.cells, ∀ w : BlockAllocation, ∃ v,
      EmbeddedValueRelation w.embedding (table.value e.1) v ∧
        Memory.decode (OnceStatics.slotChunk (table.value e.1))
          (Memory.encode (OnceStatics.slotChunk (table.value e.1)) v) = v) :
    Filled p table := by
  obtain ⟨initial, start, reserved, w, valid, _, top, ⟨s, related⟩, cold, _⟩ := init
  have roots : table.ColdOrWarm p.input (fun _ => none) reserved w initial := by
    intro e member
    obtain ⟨inFull, same⟩ := included e member
    specialize cold e inFull
    rw [same] at cold
    exact cold
  obtain ⟨m, warm, next, outside⟩ := OnceStatics.warm_of_coldStores roots distinct
    fun e member => targets e member w
  refine ⟨initial, m, start, ⟨reserved, w, _,
    AllocationStateRelation.ofInitialSource related.avoidsReserved (top.trans next.symm)
      (fun _ => ""), ?_, warm⟩, next, outside⟩
  intro b member
  unfold Memory.State.validBlock
  rw [next]
  exact valid b member

variable {A B : Type}

/-- Each Lean input has an impure run. The argument words represent its
parameters, and the returned word is independent of the final allocation. -/
def Readback (p : CheckedProgram) (table : OnceStatics) (fn : Clight.Function)
    (d : Decl .impure) (k : Code .impure) (args : A → List Value) (out : B → Value)
    (f : A → B) : Prop :=
  let rt := CertiLean.Runtime.model ((prims.withWarmCells table.stored).closeCalls [d])
  ∀ x (s : CertiLean.Runtime.State), ∃ vs entry final result,
    ParametersTyped d.params.toList vs ∧
    bindParams rt d.params.toList vs (enter s) = some entry ∧
    Exec rt .empty entry k (.returned result final) ∧
    (∀ w : BlockAllocation, w.ArgumentsRelation vs (args x)) ∧
    (∀ rt m, ArgumentsCasted p rt m (fn.parameters.map Prod.snd) (args x)) ∧
    ∀ (w : BlockAllocation) v, w.ValueRelation result v → v = out (f x)

/-- In the program's initial memory the first call can execute the
initializer chain and return the Lean value. This is an existence result. -/
def First (p : CheckedProgram) (depth : Nat) (fn : Clight.Function)
    (args : A → List Value) (out : B → Value) (inj : ∀ b b', out b = out b' → b = b')
    (f : A → B) : Prop :=
  let rt := onceColdDispatcherAt p depth
  ∃ m, Global.initialMemory p.input = some m ∧
    ReturnsCorrectly (clightSystem p rt fn).Run (fixedCallInputs p rt m args)
      (clightOutputs p rt out inj) f

/-- Use the checked cold call with no source cell already filled. All reads
of nested cells are accounted for by the same initialization theorem. -/
theorem first {args : A → List Value} {out : B → Value} {f : A → B}
    (init : OnceInitialRefinesAt p depth table full fn d k)
    (source : Readback p table fn d k args out f)
    (inj : ∀ b b', out b = out b' → b = b') :
    First p depth fn args out inj f := by
  obtain ⟨m, start, reserved, w, valid, _, _, ⟨s, related⟩, cold, runs⟩ := init
  refine ⟨m, start, returnsCorrectly_of_fixedCalls ?_⟩
  intro a
  obtain ⟨vs, entry, final, r, typed, bind, exec, values, casted, output⟩ := source a s
  obtain ⟨v, memory, allocation, _, steps, _, _, _, result, _⟩ :=
    runs vs s entry r final typed bind exec reserved w m (fun _ => none) (args a) fn
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
      related valid cold (fun _ _ h => nomatch h) (values w) (casted _ m)
  obtain ⟨before, returned⟩ := steps.returning_of_callReturn
  exact ⟨v, before, memory, returned, output allocation v result⟩

/-- The program starts with the checked initializer claims. Every run from
any initialized caller returns the Lean value. Only the stop continuation is
used in the Clight input, so the caller cannot change the observed return. -/
def Correct (p : CheckedProgram) (depth : Nat) (table full : OnceStatics) (fn : Clight.Function)
    (d : Decl .impure) (k : Code .impure) (args : A → List Value) (out : B → Value)
    (inj : ∀ b b', out b = out b' → b = b') (f : A → B) : Prop :=
  OnceInitialRefinesAt p depth table full fn d k ∧ First p depth fn args out inj f ∧ Filled p table ∧
  ∀ m, Ready p table m →
    TotalCorrect (clightSystem p (dispatcher p) fn)
      (fixedCallInputs p (dispatcher p) m args) (clightOutputs p (dispatcher p) out inj) f

/-- Reuse the operational call for the source run. Returning to an arbitrary
caller includes returning to the stop frame. Determinism then covers every
execution from the same input. -/
theorem of_refines {args : A → List Value} {out : B → Value} {f : A → B}
    (init : OnceInitialRefinesAt p depth table full fn d k) (started : Filled p table)
    (runs : OnceCallRefines p table fn d k) (source : Readback p table fn d k args out f)
    (inj : ∀ b b', out b = out b' → b = b')
    (det : ∀ x : ClightCall p (dispatcher p), x.continuation = .stop →
      (clightSystem p (dispatcher p) fn).Deterministic x) :
    Correct p depth table full fn d k args out inj f := by
  refine ⟨init, first init source inj, started, ?_⟩
  rintro m ⟨reserved, w, s, related, valid, warm⟩
  refine ReturnsCorrectly.totalCorrect ?_ (returnsCorrectly_of_fixedCalls ?_)
  · intro a x hx
    apply det
    change x = _ at hx
    rw [hx]
  intro a
  obtain ⟨vs, entry, final, r, typed, bind, exec, values, casted, output⟩ := source a s
  obtain ⟨v, memory, allocation, _, steps, _, _, _, result, _⟩ :=
    runs vs s entry r final typed bind exec reserved w m (args a) fn
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
      related valid warm (values w) (casted _ m)
  obtain ⟨before, returned⟩ := steps.returning_of_callReturn
  exact ⟨v, before, memory, returned, output allocation v result⟩

/-- For a nullary reader the source run consists of the read and its return.
The compiler's stored value must agree with the encoding of the Lean definition.
Both a direct read and a persistent increment are covered by `Closing.readStored`. -/
theorem readback_scalar (res : B → CertiLean.Runtime.Scalar) (b : B)
    (name : Name) (stored : table.stored name = some (.scalar (res b)))
    (noArgs : d.params.toList = []) (nullary : fn.parameters = [])
    (read : readReturn? k = some name) :
    Readback p table fn d k (fun _ : Unit => []) (fun y => scalarValue (res y)) (fun _ => b) := by
  intro _ s
  obtain ⟨final, run, _⟩ := Closing.readStored (P := [d]) (globals := GlobalInfo.ofDecls [d])
    (state := enter s) read stored (fun _ eq => nomatch eq)
  refine ⟨[], enter s, final, .scalar (res b), ?_, ?_, run, fun _ => .nil, ?_, ?_⟩
  · rw [noArgs]
    exact .nil
  · rw [noArgs]
    rfl
  · intro _ m
    rw [nullary]
    exact .nil
  · intro w v h
    exact h.representation.target_unique (valueRelation_scalarValue _ _)

/-- A filled scalar slot witnesses the machine representation for the Lean
definition. The typed operational theorem is uniform in the value of the cell.
The checked initializer fixes that value, and `same` compares it to the source. -/
theorem scalar (res : B → CertiLean.Runtime.Scalar) (b : B)
    (inj : ∀ x y, scalarValue (res x) = scalarValue (res y) → x = y)
    (name : Name) (ty : Expr) (slot cell : Clight.Ident) (v : Name → SourceValue)
    (init : OnceInitialRefinesAt p depth ⟨[(name, slot, cell)], v⟩ full fn d k)
    (present : (name, slot, cell) ∈ full.cells) (agrees : full.value name = v name)
    (runs : ∀ val : Name → SourceValue, (∀ e ∈ [(name, ty, slot, cell)],
        GeneratedValueType (val e.1) e.2.1) →
      OnceCallRefines p ⟨[(name, slot, cell)], val⟩ fn d k)
    (same : v name = .scalar (res b)) (typed : GeneratedValueType (.scalar (res b)) ty)
    (apart : slot ≠ cell) (noArgs : d.params.toList = []) (nullary : fn.parameters = [])
    (read : readReturn? k = some name)
    (det : ∀ x : ClightCall p (dispatcher p), x.continuation = .stop →
      (clightSystem p (dispatcher p) fn).Deterministic x) :
    Correct p depth ⟨[(name, slot, cell)], v⟩ full fn d k (fun _ : Unit => [])
      (fun y => scalarValue (res y)) inj (fun _ => b) := by
  refine of_refines init (filled init ?_ ?_ ?_) (runs v ?_)
    (readback_scalar res b name ?_ noArgs nullary read) inj det
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨present, agrees⟩
  · simp [apart]
  · intro e mem w
    obtain rfl := List.mem_singleton.mp mem
    dsimp only
    rw [same]
    exact Closing.cellTarget_of_scalar (res b) w
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    dsimp only
    rw [same]
    exact typed
  · rw [OnceStatics.stored_of_mem (slot := slot) (cell := cell) (List.mem_singleton_self _)]
    exact congrArg some same


end OnceTotal

end CertiLean.EndToEnd
