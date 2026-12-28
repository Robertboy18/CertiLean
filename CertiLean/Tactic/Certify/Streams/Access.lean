/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.TableWithin

import all Init.Meta.Defs
import all Init.Prelude

/-!
# The stream of the calling thread

In Lean 4.37.0, `src/runtime/io.cpp:120–140` reads an `object_ref` from thread-local
storage. `to_obj_arg` increments the referenced object and returns the same pointer
(`object_ref.h:44`). The initial pointers refer to persistent streams
(`io.cpp:1899–1904`). A redirected stream may instead have a live reference count.

The table below is for one thread with stable stream bindings. The source and target
will agree on these bindings at entry. Every source read also requires the object
to be present. No condition on its methods is needed to copy the reference.

The ordinary counted tables cannot express a read of an unrelated old root.
`route_reached` states the obstruction and `within` supplies the corresponding
reachability invariant with the thread's streams as additional roots.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- The three separate thread-local stream slots. Their contents can alias. -/
inductive StreamChannel where
  | stdin
  | stdout
  | stderr
  deriving DecidableEq

namespace StreamChannel

/-- The declarations in `Init.System.IO`. -/
def name : StreamChannel → Name
  | .stdin => ``IO.getStdin
  | .stdout => ``IO.getStdout
  | .stderr => ``IO.getStderr

/-- The zero-argument runtime functions in `io.cpp`. -/
def symbol : StreamChannel → String
  | .stdin => "lean_get_stdin"
  | .stdout => "lean_get_stdout"
  | .stderr => "lean_get_stderr"

variable {roots : StreamChannel → Address} {channel : StreamChannel} {args : List Value}
  {state later : State} {result : Value}

/-- Read the thread's current stream and give the caller one reference.
The sole impure argument is the erased world. -/
def Step (roots : StreamChannel → Address) (channel : StreamChannel) (args : List Value)
    (state later : State) (result : Value) : Prop :=
  ∃ world, args = [world] ∧ result = .heap (roots channel) ∧
    Increment (.heap (roots channel)) 1 true false state later

/-- Each name selects exactly one slot. -/
theorem name_inj {x y : StreamChannel} (same : x.name = y.name) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd same (by decide +kernel)

/-- The source table for a single thread with these bindings. -/
def table (roots : StreamChannel → Address) : CallTable StreamChannel where
  name := name
  symbol := symbol
  dropped _ := [true]
  Step := Step roots
  name_inj := name_inj

/-- Every live binding has a step, regardless of the object fields or count. -/
theorem read_iff (world : Value) :
    (∃ later, Step roots channel [world] state later (.heap (roots channel))) ↔
      (state.heap (roots channel)).isSome := by
  constructor
  · rintro ⟨_, _, _, _, inc⟩
    cases inc with
    | heap lookup => exact Option.isSome_iff_exists.mpr ⟨_, lookup⟩
  · intro live
    obtain ⟨_, lookup⟩ := Option.isSome_iff_exists.mp live
    exact ⟨_, world, rfl, rfl, .heap lookup⟩

/-- Reading the thread-local slot preserves all caller locals. -/
theorem Step.reads (step : Step roots channel args state later result) (id : FVarId) :
    later.read id = state.read id := by
  obtain ⟨_, _, _, inc⟩ := step
  exact Increment.preserves_read _ _ _ _ _ _ inc id

/-- A read retains the actual stream, so the reachability argument needs this extra root. -/
theorem Step.stays (step : Step roots channel args state later result) :
    Stays [.heap (roots channel)] state later result := by
  obtain ⟨_, _, rfl, inc⟩ := step
  exact stays_retained List.mem_cons_self inc

/-- A standard counted call returning an old address must reach it from an
argument or from something the allowed interleavings can store. -/
theorem route_reached {externs : Externs} {smallTags : Bool} {f : Name} {a : Address}
    (bounded : state.HeapBelowNext) (old : a < state.next)
    (call : (routePrims externs smallTags).call f args (enter state) later (.heap a)) :
    state.Reaches (fun v => v ∈ args ∨ externs.gives.Stores v) a := by
  have closures : state.ClosuresOf (fun v => v ∈ args ∨ externs.gives.Stores v)
      (fun _ => True) := fun _ _ _ _ _ _ _ _ => trivial
  have reached := (routePrims_stays (fun _ stored => State.Reaches.in (.inr stored))
    call (closures.within bounded) (fun _ member => State.Reaches.in (.inl member))).2
  exact Or.resolve_right reached (Nat.not_le_of_lt old)

/-- Even an arbitrary foreign answer cannot return a preexisting object when
the only impure argument is a tagged world. -/
theorem foreign_fresh {c : ForeignCall} {allowed : List Answer → Answer → Prop}
    {world a : Nat} (bounded : state.HeapBelowNext)
    (call : c.StepWith allowed [.tagged world] (enter state) later (.heap a)) :
    state.next ≤ a := by
  have inside : (enter state).Within (fun b => state.next ≤ b) (fun _ => True) :=
    ⟨fun _ h => h, fun _ _ above lookup =>
      absurd above (Nat.not_le_of_lt (bounded _ _ lookup)), fun _ _ h => nomatch h⟩
  refine (call.stays inside ?_).2
  intro v mem
  rw [List.mem_singleton.mp mem]
  trivial

/-- A source root added by the thread-local bindings. -/
def Root (roots : StreamChannel → Address) (value : Value) : Prop :=
  ∃ channel, value = .heap (roots channel)

/-- The enlarged primitive relation stays within the enlarged set of roots.
Closures reachable from streams may have any code in `N`. -/
theorem within {externs : Externs} {smallTags : Bool} {f : Name}
    {S : Address → Prop} {N : Name → Prop} (streams : ∀ v, Root roots v → v.In S)
    (given : ∀ v, externs.gives.Stores v → v.In S)
    (call : ((routePrims externs smallTags).withTable (table roots)).call f args state later result)
    (inside : state.Within S N) (held : ∀ v ∈ args, v.In S) :
    later.Within S N ∧ result.In S := by
  rcases call with call | ⟨ch, _, step⟩
  · exact routePrims_stays given call inside held
  · refine Step.stays (roots := roots) (channel := ch) step inside ?_
    intro v mem
    exact streams v ⟨ch, List.mem_singleton.mp mem⟩

/-- A caller's callback condition over the enlarged roots covers the actual
`putStr` closure of the stream, even when the stream is absent from its arguments. -/
theorem putStr {caller : Value → Prop} {N : Name → Prop}
    {stream method : HeapObject} {flush read write getLine isTty : Value} {a : Address}
    {code : Name} {arity : Nat} {captured : List Value}
    (callbacks : state.ClosuresOf (fun v => caller v ∨ Root roots v) N)
    (lookup : state.heap (roots channel) = some stream)
    (fields : stream.payload = .constructor [flush, read, write, getLine, .heap a, isTty] [] [])
    (found : state.heap a = some method) (closure : method.payload = .closure code arity captured) :
    N code := by
  refine callbacks (.value (.root (.inr ⟨channel, rfl⟩)) lookup ?_) found closure
  simp [fields, Payload.values]

end StreamChannel

end CertiLean.Source.Model
