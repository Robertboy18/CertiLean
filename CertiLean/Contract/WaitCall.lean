/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.PromiseCall
public import CertiLean.Source.Claim.WaitCall

/-!
# The value of a task that the caller waits for, on LP64

The contracts of `lean_task_get_own` (Lean 4.37.0 lean.h:1637, with `lean_task_get` at object.cpp:1247), `lean_io_wait`
(io.cpp:1661), `lean_io_wait_any` (1665, with `wait_any_check` at object.cpp:977) and `lean_option_get_or_block`
(io.cpp:1858).

A contract is about the moment when the value is there. When a call begins earlier, the first three functions sleep on
the condition variable of the task manager, and other threads act (`Entry.beside`). The last one never returns at `none`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.WaitCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Source.Model (WaitOp)

/-- The task at `t` has the value `r`: its word `m_value` is not null (lean.h:333-337). -/
structure Finished (m : Memory.State) (t : Block) (r : Value) : Prop where
  header : SpecialHeader .task m t
  value : m.load .int64 t 8 = some r
  there : r ≠ .long 0

/-- `wait_any_check` (object.cpp:977-986) finds the value `r`: it walks through the list and stops at the first task
that has a value. The rule is about one memory. A task that the walk has passed can get its value before the walk ends,
and this change comes after the step (docs/TRUST.md, Other threads). -/
inductive First (m : Memory.State) (r : Value) : Value → Prop
  | here {a t : Block} (head : m.load .int64 a 8 = some (.pointer t Offset.zero)) (found : Finished m t r) :
      First m r (.pointer a Offset.zero)
  | later {a t : Block} {tail : Value} (head : m.load .int64 a 8 = some (.pointer t Offset.zero))
      (header : SpecialHeader .task m t) (empty : m.load .int64 t 8 = some (.long 0))
      (next : m.load .int64 a 16 = some tail) (rest : First m r tail) : First m r (.pointer a Offset.zero)

/-- `lean_dec` on the last reference to the task at `t` with the value `r`: `deactivate_task` (object.cpp:1081-1088)
releases the value, and `free_task` (769) frees the block. The task manager has given up its data (`m_imp` is null), so
nothing else is freed. -/
def LastTask (t : Block) (r : Value) (m out : Memory.State) : Prop :=
  ∃ rc dropped, DecRef.CountAt m t Offset.zero rc ∧ (rc.toInt = 1 ∨ rc.toInt = -1) ∧ Finished m t r ∧
    m.load .int64 t 16 = some (.long 0) ∧ DecrementWord m r dropped ∧ dropped.mallocFree t = some out

/-- `lean_inc` on the value and then `lean_dec` on the object at `a`. -/
def Leaves (a : Block) (r : Value) (m out : Memory.State) : Prop :=
  ∃ held, IncrementWord m r held ∧ (DecrementWord held (.pointer a Offset.zero) out ∨ LastTask a r held out)

/-- `lean_task_get_own` and `lean_io_wait` take over the task. -/
def Get (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ t, args = [.pointer t Offset.zero] ∧ Finished m t r ∧ Leaves t r m out

/-- `lean_io_wait_any` borrows the list. -/
def Any (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ l, args = [l] ∧ First m r l ∧ IncrementWord m r out

/-- `lean_option_get_or_block` takes over the object `some r`. -/
def Unwrap (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ a, args = [.pointer a Offset.zero] ∧ m.load .int64 a 8 = some r ∧ Leaves a r m out

/-- Each function takes one object and returns one. -/
def entry (op : WaitOp) : Entry where
  spec := ⟨op.symbol, [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := match op with
    | .get | .wait => Get
    | .any => Any
    | .option => Unwrap

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.WaitCall
