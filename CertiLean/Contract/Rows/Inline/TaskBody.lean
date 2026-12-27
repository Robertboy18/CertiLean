/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.TaskValue
public import CertiLean.Contract.Exact.Waits
public import CertiLean.Contract.Rows.Inline.ColdTests
public import CertiLean.Contract.Rows.Inline.ObjectUpdates

/-!
# The owning read of a finished task

Lean 4.37.0 `lean.h` lines 1637–1642 call `lean_task_get`, increment the
borrowed result, release the task and return the result. The task manager
has already filled the result slot. An earlier wait requires a separate
step by another thread.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline
open Contract.WaitCall

/-- A contract effect that runs beside additional blocks also runs in the
stack frame of any caller. Only the pre-existing blocks may change. -/
theorem externalUpdates_of_beside {runtime : Runtime.Interface} {memory after : Memory.State}
    {external : Clight.ExternalFunction} {args : List Value} {v : Value}
    {effect : Memory.State → Memory.State → Prop} (beside : RunsBeside effect memory after)
    (call : ∀ {m out}, effect m out → runtime.externalCall external args m runtime.emptyTrace v out) :
    ExternalUpdates runtime memory external args after v where
  frontier := beside.frontier
  run later kept := by
    obtain ⟨out, ran, changed, frontier, other⟩ := beside.beside later kept
    exact ⟨_, out, changed, ⟨by rw [frontier]; exact Nat.le_refl _, fun b _ => other b⟩, call ran⟩

namespace Task

open ObjectBody (object var t1 retain release returned object_same)
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `object.cpp` lines 1247–1249 return the non-null value of a finished
task. Reading the slot borrows the result and leaves the count alone. -/
def borrow : Contract.Entry where
  spec := ⟨"lean_task_get", [object], object⟩
  rule _ args m r out := ∃ b, args = [.pointer b Offset.zero] ∧ Finished m b r ∧ out = m

/-- Two reads of this slot in the same memory must agree. -/
instance borrow_exact : borrow.Exact := .of_one fun first second => by
  obtain ⟨_, rfl, left, rfl⟩ := first
  obtain ⟨_, eq, right, rfl⟩ := second
  cases eq
  exact ⟨left.unique right, rfl⟩

/-- The task case of `lean_dec` (`lean.h` line 750). When the last reference
is given up, `deactivate_task` releases the held result before freeing the task
(`object.cpp` lines 1081–1088). -/
def drop : Contract.Entry where
  spec := ⟨"lean_dec", [object], .void⟩
  rule _ args m v out := ∃ b, args = [.pointer b Offset.zero] ∧ v = .undefined ∧
    (Contract.DecrementWord m (.pointer b Offset.zero) out ∨ ∃ r, LastTask b r m out)

/-- A task's final release is disjoint from the ordinary decrement. -/
instance drop_exact : drop.Exact := .of_one fun first second => by
  obtain ⟨_, rfl, rfl, left⟩ := first
  obtain ⟨_, eq, rfl, right⟩ := second
  cases eq
  refine ⟨rfl, ?_⟩
  rcases left with l | ⟨x, l⟩ <;> rcases right with r | ⟨y, r⟩
  · exact l.functional r
  · exact absurd l r.not_decrement
  · exact absurd r l.not_decrement
  · obtain ⟨_, _, -, -, first, -⟩ := id l
    obtain ⟨_, _, -, -, second, -⟩ := id r
    cases first.unique second
    exact l.functional r

/-- The three calls and the return of `lean_task_get_own`. -/
def get : Code where
  symbol := "lean_task_get_own"
  function := {
    returnType := object
    callingConvention := Clight.defaultCallingConvention
    parameters := [(cName "t", object)]
    variables := [(cName "r", object)]
    temporaries := [(t1, object)]
    body :=
      .sequence (.sequence
        (Clight.Statement.makeSeq [.call (some t1) (.variable (cName "lean_task_get")
          (.function [object] object Clight.defaultCallingConvention)) [var "t" object]])
        (.assign (var "r" object) (.tempVariable t1 object))) <|
      .sequence (retain (var "r" object)) <|
      .sequence (release (var "t" object)) <|
      returned [] (var "r" object) }
  callees := [coldFunction borrow, inc, coldFunction drop]
  contracts := [borrow, drop]
  dropped := CertiLean.Source.Model.WaitOp.dropped .get

/-- Incrementing the result runs with the reference-count layer in every
stack frame, for both tagged values and pointers. -/
private theorem inc_result {m held : Memory.State} {r : Value}
    {runtime : Runtime.Interface} (layer : RefCountRuntimeLayer.Includes runtime)
    (raised : RunsBeside (Contract.IncrementWord · r ·) m held) :
    ExternalUpdates runtime m (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
      "lean_inc") [r] held .undefined := by
  apply externalUpdates_of_beside raised
  rintro _ _ (⟨w, rfl, odd, rfl⟩ | ⟨b, rfl, changed⟩)
  · exact layer.call (.taggedInc odd)
  · exact layer.call (.heapInc (.inl rfl) changed)

/-- Every permitted call executes all three statements of the Clight body.
The result is already retained when the task loses its reference. -/
theorem updates {program : CheckedProgram} {runtime : Runtime.Interface}
    {ghost : MpzGhost} {m held out : Memory.State} {b : Block} {r : Value}
    (within : get.In program) (layer : RefCountRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf get.contracts runtime ghost)
    (valid : m.validBlock b) (value : Finished m b r)
    (raised : RunsBeside (Contract.IncrementWord · r ·) m held)
    (released : RunsBeside (fun start stop =>
      Contract.DecrementWord start (.pointer b Offset.zero) stop ∨ LastTask b r start stop)
      held out) :
    Updates program runtime m get.function [.pointer b Offset.zero] out r := by
  have casts (memory : Memory.State) :
      (clightModel program runtime).cast r object object memory = some r := by
    rcases raised.runs with ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> rfl
  have dec : ExternalUpdates runtime held drop.external [.pointer b Offset.zero] out .undefined := by
    apply externalUpdates_of_beside released
    intro before after effect
    exact contracts.exact (entry := drop) (.tail _ (.head _))
      ⟨b, rfl, rfl, effect.imp_right (fun last => ⟨r, last⟩)⟩
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .next <|
    .external ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (fun _ kept => ⟨_, contracts.exact (entry := borrow) (.head _)
        ⟨b, rfl, value.beside valid kept, rfl⟩⟩) <| .next <|
    .assign (.tail _ (.head _)) (.pointer _ _) (.temporary (ite_eq_left rfl)) casts <|
    .next <| .sequence <| .sequence <| .next <|
    .externalUpdates ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩
      (.cons (.assigned object_same) casts .nil) (inc_result layer raised) <|
    .next <| .sequence <| .sequence <| .next <|
    .externalUpdates ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by decide +kernel⟩
      (.cons (.other (by decide +kernel) (.first object_same)) (fun _ => rfl) .nil) dec <| .next <|
    .sequence <| .next <| .return (.assigned object_same) casts

end Task
end CertiLean.Tactic.Header.Inline
