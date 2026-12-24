/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Certify.ArrayCallLet

/-!
# The thunk tie under its own premise

`thunkState header value closure` is the source state with one forced thunk object of value
`value` at address 0, and no array or string object. At the empty memory no word is loaded at
offset 8 of any block, so the thunk tie fails there (`thunkTie_not`) and with it the tie of the
array route with the thunk tie under `strings` at a true `strings` (`routeTie_not`). The tie with
the thunk tie under its own premise holds there at a false `thunks` (`gatedRouteTie_holds`).

A program that defines the C function of an operation on strings but not `lean_thunk_get_own`
(`StringsDefined`, `¬ ThunksDefined`) is such a case: the invariant of the claims of its bodies at
`thunks := ThunksDefined program` (`GatedRouteTie.bodiesRefineAt`) holds at this state and the
empty memory in every world, while `RouteTie (StringsDefined program)`, the invariant at
`thunks := StringsDefined program`, does not (`stringOnly_holds`, `stringOnly_routeTie_not`).
-/

namespace CertiLeanTest.Header.ThunkGate

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Certify.ArrayCall
open CertiLean.Tactic.Certify.ThunkCall

/-- The state that allocates one forced thunk object of value `value` in the empty state. -/
def thunkState (header : CertiLean.Runtime.Header) (value : CertiLean.Runtime.Value)
    (closure : Option CertiLean.Runtime.Value) : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocate ⟨header, .thunk (some value) closure⟩).1

/-- Every object of `thunkState` is its forced thunk. -/
theorem thunkState_found {header : CertiLean.Runtime.Header}
    {value : CertiLean.Runtime.Value} {closure : Option CertiLean.Runtime.Value}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    (found : (thunkState header value closure).heap address = some object) :
    object = ⟨header, .thunk (some value) closure⟩ := by
  simp only [thunkState, CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert,
    CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at found
  split at found
  · exact (Option.some.inj found).symm
  · cases found

/-- The empty memory loads no word at offset 8 of any block. -/
theorem empty_load (block : Block) : Memory.empty.load .int64 block 8 = none := rfl

/-- The thunk tie fails at `thunkState` and the empty memory, in every world. -/
theorem thunkTie_not (allocation : BlockAllocation) (header : CertiLean.Runtime.Header)
    (value : CertiLean.Runtime.Value) (closure : Option CertiLean.Runtime.Value) :
    ¬ ThunkTie allocation (thunkState header value closure) Memory.empty := by
  intro tie
  obtain ⟨word, loaded, -⟩ := tie 0 _ value closure
    (CertiLean.Runtime.State.allocate_lookup _ _) rfl
  rw [empty_load] at loaded
  cases loaded

/-- The tie of the array route with the thunk tie under `strings` fails at `thunkState` and the
empty memory at a true `strings`, in every world. -/
theorem routeTie_not {strings : Prop} (holds : strings) (allocation : BlockAllocation)
    (header : CertiLean.Runtime.Header) (value : CertiLean.Runtime.Value)
    (closure : Option CertiLean.Runtime.Value) :
    ¬ RouteTie strings allocation (thunkState header value closure) Memory.empty :=
  fun tie => thunkTie_not allocation header value closure (tie.2 holds).2

/-- The tie of the array route with the thunk tie under its own premise holds at `thunkState` at
a false `thunks`, at every `strings`, in every world and memory: the state has no array or
string object. -/
theorem gatedRouteTie_holds {strings thunks : Prop} (absent : ¬ thunks)
    (allocation : BlockAllocation) (memory : Memory.State) (header : CertiLean.Runtime.Header)
    (value : CertiLean.Runtime.Value) (closure : Option CertiLean.Runtime.Value) :
    GatedRouteTie strings thunks allocation (thunkState header value closure) memory := by
  refine ⟨fun address object size capacity elements found payload => ?_, fun _ => ⟨?_, ?_⟩⟩
  · rw [thunkState_found found] at payload
    cases payload
  · intro address object size capacity length bytes found payload
    rw [thunkState_found found] at payload
    cases payload
  · exact fun present => absurd present absent

/-- In a program that defines `lean_thunk_get_own` no more, the invariant of the claims at
`thunks := ThunksDefined program` holds at `thunkState` and the empty memory in every world. -/
theorem stringOnly_holds {program : CheckedProgram} (noThunk : ¬ ThunksDefined program)
    (allocation : BlockAllocation) (header : CertiLean.Runtime.Header)
    (value : CertiLean.Runtime.Value) (closure : Option CertiLean.Runtime.Value) :
    GatedRouteTie (StringsDefined program) (ThunksDefined program) allocation
      (thunkState header value closure) Memory.empty :=
  gatedRouteTie_holds noThunk allocation Memory.empty header value closure

/-- In a program that defines the C function of an operation on strings, the invariant
`RouteTie (StringsDefined program)` fails at `thunkState` and the empty memory in every world. -/
theorem stringOnly_routeTie_not {program : CheckedProgram} (strings : StringsDefined program)
    (allocation : BlockAllocation) (header : CertiLean.Runtime.Header)
    (value : CertiLean.Runtime.Value) (closure : Option CertiLean.Runtime.Value) :
    ¬ RouteTie (StringsDefined program) allocation (thunkState header value closure)
      Memory.empty :=
  routeTie_not strings allocation header value closure

end CertiLeanTest.Header.ThunkGate
