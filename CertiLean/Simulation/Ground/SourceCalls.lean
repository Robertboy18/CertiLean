/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NumberTrie
public import CertiLean.Program.Ground.NameBodies
public import CertiLean.Program.Ground.NameSource
public import CertiLean.Simulation.Concrete.Call.Module

import all CertiLean.Source.Extern

/-!
# The ground table of a program in its closed source semantics

`groundTable declarations functions` (`Program.Ground.Source`) holds the ground value of every
declaration of `declarations` with no parameter whose body `groundOf?` reads, with the calls
answered by the declarations before it. In the closed source semantics of the program
(`Source.closedCall`: a call of a name of the program runs the body of its declaration), these are
the values that the declarations return:

* `groundTable_lookup`: an entry of the table is a declaration of the list with no parameter and a
  body that `groundOf?` reads, from the empty locals, with the calls answered by entries of the
  table.
* `arraySteps_closedCall`: when the primitive steps have `ArraySteps` and no declaration with a
  body is named `Array.mkEmpty`, `Array.emptyWithCapacity` or `Array.push`, the closed calls have
  `ArraySteps`; `byteArrayMkSteps_closedCall`: when the primitive steps have `ByteArrayMkSteps`
  and no declaration with a body is named `ByteArray.mk`, the closed calls have
  `ByteArrayMkSteps`.
* `groundCalls_closedCall`: when the names of the declarations are distinct and the primitive steps
  answer no call with no argument of a name of the table, every closed call with no argument of a
  name of the table returns its ground value, and every closed call of a function that builds a
  `Name` on ground arguments returns the ground value of `nameCall?` (`GroundCallsIn` at the
  table), for every runtime with the literal and box steps and the byte order of the 64-bit
  little-endian runtime, whose primitive steps have `ArraySteps`, `ByteArrayMkSteps` and
  `NameStepsIn` and no declaration with a body has the name of one of them;
  `groundCalls_closedCall_names`: the same with `NameStepsIn` of the closed calls for
  `NameStepsIn` of the primitive steps and no premise on the names of the functions that build a
  `Name`, and
  `nameStepsIn_closedCall_of_bodies`: the closed calls have `NameStepsIn` when the primitive steps
  have it and every body named after a function that builds a `Name` returns its ground values
  (`NameBodyIn`); `nameStepsIn_closedCall_of_notName`: the same when no declaration with a body is
  named after such a function.
* `nameBodyIn_of_stuck`: a body that is stuck (`stuckCode`) at names with no primitive step and no
  declaration with a body has `NameBodyIn`; `nameBodyIn_of_chain`: the body of a function of
  `mkStrNames` that is the chain of calls of `strOverride` of `nameChainCheck` has `NameBodyIn`
  when the primitive steps have the steps of the `Array` calls and of `ByteArray.mk` and no
  declaration with a body is named after an `Array` extern.
* `groundTable_returns`: every run of the body of a declaration of the table in that closed
  semantics returns a value that is its ground value; `groundTable_returns_names` under the
  premises of `groundCalls_closedCall_names`.
* `groundSource_of_lookup`: at the closed model of the program over the modeled externs, the
  `Array` calls, the calls that build a `Name` and `ByteArray.mk` (`Primitives.closeCallsAt`,
  `Primitives.withArrayCalls`, `Primitives.withNameCalls`, `Primitives.withByteArrayCalls`), where
  the premises on
  the runtime hold, every entry of the table has `GroundSource`; `groundSource_of_lookup_names`
  with `NameStepsIn` of the closed calls for the premise on the names of the functions that build a
  `Name`; `groundSource_of_check` with the premises on the names decided by `groundNamesCheck`:
  the names are distinct, no name of the table is a modeled extern, no declaration with a body is
  named after an `Array` extern, and each declaration with a body named after a function that
  builds a `Name` has a body that `nameBodyCheck` accepts: stuck at names that `noStepCheck`
  accepts, or the chain of `nameChainCheck` for a function of `mkStrNames`.

They hold for every program, declaration and state.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open Lean
open Lean.Compiler.LCNF
open CertiLean.Runtime (Value)

variable {functions : Name → Option (String × Nat)}

/-- `groundTableStep functions table declaration` answers a name as `table` does, or the name is
that of `declaration`, which has no parameter and a body that `groundOf?` reads with the calls
answered by `table`. -/
theorem groundTableStep_lookup {table : List (Name × GroundValue)} {declaration : Decl .impure}
    {name : Name} {ground : GroundValue}
    (found : (groundTableStep functions table declaration).lookup name = some ground) :
    table.lookup name = some ground ∨
      declaration.name = name ∧ declaration.params.isEmpty = true ∧ ∃ body,
        declaration.value = .code body ∧
          groundOf? functions (fun name => table.lookup name) [] body = some ground := by
  unfold groundTableStep at found
  split at found
  · rename_i body value_eq
    split at found
    · rename_i empty
      split at found
      · rename_i entry entry_eq
        rw [List.lookup_cons] at found
        split at found
        · rename_i same
          cases found
          exact .inr ⟨(beq_iff_eq.mp same).symm, empty, body, value_eq, entry_eq⟩
        · exact .inl found
      · exact .inl found
    · exact .inl found
  · exact .inl found

/-- `groundTableStep functions table declaration` answers every name other than that of
`declaration` as `table` does. -/
theorem groundTableStep_lookup_of_ne {table : List (Name × GroundValue)}
    {declaration : Decl .impure} {name : Name} (ne : declaration.name ≠ name) :
    (groundTableStep functions table declaration).lookup name = table.lookup name := by
  unfold groundTableStep
  split
  · split
    · split
      · rw [List.lookup_cons]
        split
        · rename_i same
          exact absurd (beq_iff_eq.mp same).symm ne
        · rfl
      · rfl
    · rfl
  · rfl

/-- The fold of `groundTableStep` over declarations none of which is named `name` answers `name`
as its start does. -/
theorem foldl_groundTableStep_lookup_of_ne {declarations : List (Decl .impure)}
    {table : List (Name × GroundValue)} {name : Name}
    (fresh : ∀ declaration ∈ declarations, declaration.name ≠ name) :
    (declarations.foldl (groundTableStep functions) table).lookup name = table.lookup name := by
  induction declarations generalizing table with
  | nil => rfl
  | cons declaration rest induction =>
      rw [List.foldl_cons,
        @induction _ fun other member => fresh other (List.mem_cons_of_mem _ member),
        groundTableStep_lookup_of_ne (fresh declaration (List.mem_cons_self ..))]

/-- An entry of the fold of `groundTableStep` over declarations with distinct names, from a table
that answers none of their names, is an entry of that table or a declaration of the list with no
parameter and a body that `groundOf?` reads, from the empty locals, with the calls answered by
entries of the fold. -/
theorem foldl_groundTableStep_lookup {declarations : List (Decl .impure)}
    {table : List (Name × GroundValue)}
    (namesNodup : (declarations.map (·.name)).Nodup)
    (fresh : ∀ name ground, table.lookup name = some ground →
      ∀ declaration ∈ declarations, declaration.name ≠ name)
    {name : Name} {ground : GroundValue}
    (found : (declarations.foldl (groundTableStep functions) table).lookup name = some ground) :
    table.lookup name = some ground ∨ ∃ declaration ∈ declarations, declaration.name = name ∧
      declaration.params.isEmpty = true ∧ ∃ body, declaration.value = .code body ∧
        ∃ refs : Name → Option GroundValue,
          (∀ other value, refs other = some value →
            (declarations.foldl (groundTableStep functions) table).lookup other = some value) ∧
          groundOf? functions refs [] body = some ground := by
  induction declarations generalizing table with
  | nil => exact .inl found
  | cons declaration rest induction =>
      rw [List.map_cons, List.nodup_cons] at namesNodup
      have stepFresh : ∀ name ground,
          (groundTableStep functions table declaration).lookup name = some ground →
            ∀ other ∈ rest, other.name ≠ name := by
        intro name ground stepFound other member same
        rcases groundTableStep_lookup stepFound with old | ⟨named, -⟩
        · exact fresh name ground old other (List.mem_cons_of_mem _ member) same
        · exact namesNodup.1 (List.mem_map.mpr ⟨other, member, same.trans named.symm⟩)
      rw [List.foldl_cons] at found ⊢
      rcases @induction _ namesNodup.2 stepFresh found with stepFound | ⟨other, member, rest_eq⟩
      · rcases groundTableStep_lookup stepFound with old | ⟨named, empty, body, value_eq, read⟩
        · exact .inl old
        · refine .inr ⟨declaration, List.mem_cons_self .., named, empty, body, value_eq,
            fun name => table.lookup name, fun other value old => ?_, read⟩
          rw [foldl_groundTableStep_lookup_of_ne fun later member =>
              fresh other value old later (List.mem_cons_of_mem _ member),
            groundTableStep_lookup_of_ne
              (fresh other value old declaration (List.mem_cons_self ..))]
          exact old
      · exact .inr ⟨other, List.mem_cons_of_mem _ member, rest_eq⟩

/-- An entry of `groundTable declarations functions`, for declarations with distinct names, is a
declaration of `declarations` with no parameter and a body that `groundOf?` reads, from the empty
locals, with the calls answered by entries of the table. -/
theorem groundTable_lookup {declarations : List (Decl .impure)}
    (namesNodup : (declarations.map (·.name)).Nodup) {name : Name} {ground : GroundValue}
    (found : (groundTable declarations functions).lookup name = some ground) :
    ∃ declaration ∈ declarations, declaration.name = name ∧ declaration.params.isEmpty = true ∧
      ∃ body, declaration.value = .code body ∧ ∃ refs : Name → Option GroundValue,
        (∀ other value, refs other = some value →
          (groundTable declarations functions).lookup other = some value) ∧
        groundOf? functions refs [] body = some ground :=
  (foldl_groundTableStep_lookup namesNodup (fun _ _ found => by simp [List.lookup] at found)
    found).resolve_left fun found => by simp [List.lookup] at found

/-- Every relation `R` of calls that are closed calls of `P` over `prim` has `ArraySteps` when
`prim` has them and no declaration of `P` with a body is named `Array.mkEmpty`,
`Array.emptyWithCapacity` or `Array.push`: a closed call of such a name is a step of `prim`
(`Source.closedCall_cases`). -/
theorem arraySteps_closedCall {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (arrays : ArraySteps prim)
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayOps.map Source.Model.ArrayOp.name)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (sub : ∀ name values state state' result, R name values state state' result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim Source.Model.enter
        Source.Model.leave name values state state' result) :
    ArraySteps R := by
  intro op member values state state' result call
  rcases Source.closedCall_cases (sub _ _ _ _ _ call) with
    step | ⟨declaration, declarationMember, named, body, value_eq, -⟩
  · exact arrays op member step
  · exact absurd (List.mem_map.mpr ⟨op, member, named.symm⟩)
      (notArray declaration declarationMember body value_eq)

/-- Every relation `R` of calls that are closed calls of `P` over `prim` has `ByteArrayMkSteps`
when `prim` has them and no declaration of `P` with a body is named `ByteArray.mk`: a closed call
of `ByteArray.mk` is a step of `prim` (`Source.closedCall_cases`). -/
theorem byteArrayMkSteps_closedCall {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (bytes : ByteArrayMkSteps prim)
    (notMk : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ≠ ``ByteArray.mk)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (sub : ∀ name values state state' result, R name values state state' result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim Source.Model.enter
        Source.Model.leave name values state state' result) :
    ByteArrayMkSteps R := by
  intro values state state' result call
  rcases Source.closedCall_cases (sub _ _ _ _ _ call) with
    step | ⟨declaration, declarationMember, named, body, value_eq, -⟩
  · exact bytes step
  · exact (notMk declaration declarationMember body value_eq named).elim

/-- No `Array` call of the table has no argument. -/
theorem not_arrayCall_nil {name : Name} {state state' : CertiLean.Runtime.State}
    {result : Value} : ¬ Source.Model.ArrayOp.table.Call name [] state state' result := by
  rintro ⟨op, -, step⟩
  cases op <;>
    simp [Source.Model.ArrayOp.table, Source.Model.ArrayOp.Step, Source.Model.ArrayOp.MemcmpStep]
      at step

/-- `NameBodyIn functions P prim declaration body`: the runs of `body`, the body of `declaration`,
return the ground values of `nameCall?` at the name of `declaration`. For every relation `R` of
calls contained in the closed calls of `P` over `prim` and with `NameStepsIn`, every terminating
run of `body` with the calls answered by `R`, entered from `state` with the parameters of
`declaration` bound to `arguments`, where `nameCall? declaration.name grounds = some ground` and
`arguments` are the ground values `grounds` in a heap that `state` contains and `state` lies below
its next address, returns in the state left by `Source.Model.leave` the locals of `state`, every
object of `state`, a heap below its next address, and a value that is `ground`. -/
def NameBodyIn (functions : Name → Option (String × Nat))
    {primitives : CertiLean.Runtime.Primitives} (P : List (Decl .impure))
    (prim : Source.CallRel (CertiLean.Runtime.model primitives)) (declaration : Decl .impure)
    (body : Code .impure) : Prop :=
  ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
    (∀ name arguments state state' result, R name arguments state state' result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim Source.Model.enter
        Source.Model.leave name arguments state state' result) →
    NameStepsIn functions R →
    ∀ (arguments : List Value) (state entered : CertiLean.Runtime.State) (result : Value)
      (final : CertiLean.Runtime.State),
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entered →
      Exec (CertiLean.Runtime.model { primitives with call := R }) .empty entered body
        (.returned result final) →
      ∀ grounds ground, nameCall? declaration.name grounds = some ground →
        ∀ heap : CertiLean.Runtime.Heap,
          (∀ address object, heap address = some object → state.heap address = some object) →
          SourceFields functions heap arguments grounds → state.HeapBelowNext →
            (Source.Model.leave state final).locals = state.locals ∧
              (∀ address object, state.heap address = some object →
                (Source.Model.leave state final).heap address = some object) ∧
              (Source.Model.leave state final).HeapBelowNext ∧
              SourceGround functions
                (withAllocated heap state.heap (Source.Model.leave state final).heap) result ground

/-- The name steps of the closed calls of `P` over `prim`, when `prim` has `NameStepsIn` and every
body of `P` named after a function of `nameOpNames` has `NameBodyIn`: by induction over the closed
calls, a call of a function that builds a `Name` is a step of `prim` or a run of such a body. -/
theorem nameStepsIn_closedCall_of_bodies {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (names : NameStepsIn functions prim)
    (bodies : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∈ nameOpNames → NameBodyIn functions P prim declaration body) :
    NameStepsIn functions
      (Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        Source.Model.enter Source.Model.leave) := by
  intro name grounds ground found heap state heapSub values state' result fields call below
  refine Source.closedCall_induction (rt := CertiLean.Runtime.model primitives) (P := P)
    (prim := prim) (enter := Source.Model.enter) (leave := Source.Model.leave)
    (T := fun name (arguments : List Value) (state state' : CertiLean.Runtime.State)
        (result : Value) =>
      ∀ grounds ground, nameCall? name grounds = some ground →
        ∀ heap : CertiLean.Runtime.Heap,
          (∀ address object, heap address = some object → state.heap address = some object) →
          SourceFields functions heap arguments grounds → state.HeapBelowNext →
            state'.locals = state.locals ∧
              (∀ address object, state.heap address = some object →
                state'.heap address = some object) ∧
              state'.HeapBelowNext ∧
              SourceGround functions (withAllocated heap state.heap state'.heap) result ground)
    ?_ ?_ call grounds ground found heap heapSub fields below
  · intro name arguments state state' result step grounds ground found heap heapSub fields below
    exact names found heapSub fields step below
  · intro R sub holds declaration member body value_eq arguments state entered result final bound
      run grounds ground found heap heapSub fields below
    have namesR : NameStepsIn functions R := by
      intro name grounds ground found heap state heapSub values state' result fields step below
      exact holds _ _ _ _ _ step grounds ground found heap heapSub fields below
    exact bodies declaration member body value_eq (nameCall?_mem found) R sub namesR arguments
      state entered result final bound run grounds ground found heap heapSub fields below

/-- The name steps of the closed calls of `P` over `prim`, when `prim` has `NameStepsIn` and no
declaration of `P` with a body is named after a function of `nameOpNames`:
`nameStepsIn_closedCall_of_bodies` with no such body. -/
theorem nameStepsIn_closedCall_of_notName {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (names : NameStepsIn functions prim)
    (notName : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ nameOpNames) :
    NameStepsIn functions
      (Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        Source.Model.enter Source.Model.leave) :=
  nameStepsIn_closedCall_of_bodies names fun declaration member body value_eq named =>
    absurd named (notName declaration member body value_eq)

/-- A body with `stuckCode stuck []` has `NameBodyIn` when no call of a function `f` with
`stuck f` is a step of `prim` and no declaration of `P` with a body is named `f`: no closed call of
such a function has a step (`Source.closedCall_cases`), so no run of the body returns
(`stuckCode_not_returned`). It holds for every program, declaration and body. -/
theorem nameBodyIn_of_stuck {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    {stuck : Name → Bool}
    (absent : ∀ name, stuck name = true →
      (∀ values state state' result, ¬ prim name values state state' result) ∧
        ∀ declaration ∈ P, ∀ body, declaration.value = .code body → declaration.name ≠ name)
    {declaration : Decl .impure} {body : Code .impure} (checked : stuckCode stuck [] body = true) :
    NameBodyIn functions P prim declaration body := by
  intro R sub _ arguments state entered result final _ run
  refine (stuckCode_not_returned (fun name called values state state' result call => ?_) run
    (known := []) (fun _ member => nomatch member) (List.Subset.refl _) checked result final
    rfl).elim
  rcases Source.closedCall_cases (sub _ _ _ _ _ call) with
    step | ⟨other, member, named, otherBody, value_eq, -⟩
  · exact (absent name called).1 values state state' result step
  · exact (absent name called).2 other member otherBody value_eq named

/-- The body of a function of `mkStrNames` with `nameChainCheck` on the parameters of its
declaration has `NameBodyIn`, for every runtime `primitives` whose literal and box steps and byte
order are those of the 64-bit little-endian runtime, every relation `prim` with `ArraySteps` and
`ByteArrayMkSteps` and every `P` with no declaration with a body named after an extern of
`groundArrayNames`: from the bound parameters (`bindLocals_holds`), `groundOf?` reads the ground
value of the call from the body (`groundOf?_nameChain`, `nameCall?_of_mkStr`), which every run of
the body returns (`groundOf?_returns_withAllocated`, with the name steps of the calls). It holds
for every program, declaration and body. -/
theorem nameBodyIn_of_chain {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps prim)
    (bytes : ByteArrayMkSteps prim)
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames)
    {declaration : Decl .impure} (member : declaration.name ∈ mkStrNames) {body : Code .impure}
    (checked : nameChainCheck declaration.params.toList body = true) :
    NameBodyIn functions P prim declaration body := by
  intro R sub names arguments state entered result final bound run grounds ground found heap
    heapSub fields below
  obtain ⟨holds, heap_eq, next_eq⟩ := bindLocals_holds (acc := []) (LocalsHold.nil _) bound fields
  obtain ⟨value, final', outcome_eq, valueGround, grows, finalBelow⟩ :=
    groundOf?_returns_withAllocated (primitives := { primitives with call := R })
      literal ⟨boxing.box, boxing.unbox⟩ byteOrder_eq (refs := fun _ => none)
      (groundCallsIn_none names) paps
      (arraySteps_closedCall arrays
        (fun declaration member body value_eq mem =>
          notArray declaration member body value_eq (List.mem_append_left _ mem))
        sub)
      (byteArrayMkSteps_closedCall bytes
        (fun declaration member body value_eq named =>
          notArray declaration member body value_eq
            (List.mem_append_right _ (List.mem_singleton.mpr named)))
        sub) run
      (fun address object lookup => by rw [heap_eq]; exact heapSub address object lookup)
      (fun address object lookup => by
        rw [heap_eq] at lookup
        rw [next_eq]
        exact below address object lookup)
      holds
      (groundOf?_nameChain checked ((bindParams_length_eq_of_some bound).trans fields.length_eq)
        (nameCall?_of_mkStr member found))
  cases outcome_eq
  rw [heap_eq] at valueGround
  exact ⟨rfl, fun address object lookup => grows address object (by rw [heap_eq]; exact lookup),
    finalBelow, valueGround⟩

/-- **The ground values of the closed calls.** For every runtime `primitives` whose literal and box
steps and byte order are those of the 64-bit little-endian runtime, every list `P` of declarations
with distinct names, none with a body named `Array.mkEmpty`, `Array.emptyWithCapacity`,
`Array.push` or `ByteArray.mk`, and every relation `prim` of primitive steps with `ArraySteps` and
`ByteArrayMkSteps` that answers no call with no argument of a name of `groundTable P functions`,
when the closed calls of `P` over `prim` (`Source.closedCall`, entered in the empty locals by
`Source.Model.enter` and returned by `Source.Model.leave`) have `NameStepsIn`, they have
`GroundCallsIn` at `groundTable P functions`: a call with no argument of a name of the table, or of
a function that builds a `Name` on ground arguments, from a state whose heap lies below its next
address, keeps the locals and every object of the heap, keeps the heap below the next address and
returns a value that is its ground value. By induction over the closed calls: the body of the
declaration of the name is read by `groundOf?` with the calls answered by entries of the table
(`groundTable_lookup`), and `groundOf?_returns` gives its value; a call of a function that builds a
`Name`, a step of `prim` or a run of a body of `P`, is a closed call, which `NameStepsIn` covers. -/
theorem groundCalls_closedCall_names {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    (namesNodup : (P.map (·.name)).Nodup)
    (noPrim : ∀ name ground, (groundTable P functions).lookup name = some ground →
      ∀ state state' result, ¬ prim name [] state state' result)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps prim)
    (bytes : ByteArrayMkSteps prim)
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames)
    (names : NameStepsIn functions
      (Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        Source.Model.enter Source.Model.leave)) :
    GroundCallsIn functions
      { primitives with
        call := Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
          Source.Model.enter Source.Model.leave }
      fun name => (groundTable P functions).lookup name := by
  intro name grounds ground found heap state heapSub values state' result fields call
  refine Source.closedCall_induction (rt := CertiLean.Runtime.model primitives) (P := P)
    (prim := prim) (enter := Source.Model.enter) (leave := Source.Model.leave)
    (T := fun name (arguments : List Value) (state state' : CertiLean.Runtime.State)
        (result : Value) =>
      ∀ grounds ground,
        groundCall? (fun name => (groundTable P functions).lookup name) name grounds = some ground →
        ∀ heap : CertiLean.Runtime.Heap,
          (∀ address object, heap address = some object → state.heap address = some object) →
          SourceFields functions heap arguments grounds → state.HeapBelowNext →
            state'.locals = state.locals ∧
              (∀ address object, state.heap address = some object →
                state'.heap address = some object) ∧
              state'.HeapBelowNext ∧
              SourceGround functions (withAllocated heap state.heap state'.heap) result ground)
    ?_ ?_ call grounds ground found heap heapSub fields
  · intro name arguments state state' result step grounds ground found heap heapSub fields below
    cases grounds with
    | nil =>
        cases fields
        exact absurd step (noPrim name ground found state state' result)
    | cons => exact names found heapSub fields (Source.closedCall_prim step) below
  · intro R sub holds declaration member body value_eq arguments state entered result final bound
      run grounds ground found heap heapSub fields below
    rcases grounds with _ | ⟨_, _⟩
    rotate_left
    · exact names found heapSub fields
        (Source.closedCall_body member value_eq bound
          (Source.exec_mono (rt := CertiLean.Runtime.model { primitives with call := R })
            (c := Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
              Source.Model.enter Source.Model.leave) sub run)) below
    cases fields
    simp only [groundCall?] at found
    obtain ⟨other, otherMember, named, empty, otherBody, otherValue, refs, refsSub, read⟩ :=
      groundTable_lookup namesNodup found
    obtain rfl := Source.eq_of_mem_of_name_eq namesNodup otherMember member named
    rw [value_eq] at otherValue
    cases otherValue
    rw [Array.isEmpty_iff] at empty
    rw [empty] at bound
    obtain rfl : entered = Source.Model.enter state := (Option.some.inj bound).symm
    have run' :
        Exec (CertiLean.Runtime.model { primitives with call := R }) .empty
          (Source.Model.enter state) body (.returned result final) := run
    have calls :
        GroundCallsIn functions { primitives with call := R }
          fun name => (groundTable P functions).lookup name := by
      intro name grounds ground found heap state heapSub values state' result fields step below
      exact holds _ _ _ _ _ step grounds ground found heap heapSub fields below
    obtain ⟨value, final', outcome_eq, valueGround, grows, finalBelow⟩ :=
      groundOf?_returns_withAllocated (primitives := { primitives with call := R }) literal
        ⟨boxing.box, boxing.unbox⟩ byteOrder_eq (GroundCallsIn.mono calls refsSub) paps
        (arraySteps_closedCall arrays
          (fun declaration member body value_eq mem =>
            notArray declaration member body value_eq (List.mem_append_left _ mem)) sub)
        (byteArrayMkSteps_closedCall bytes
          (fun declaration member body value_eq named =>
            notArray declaration member body value_eq
              (List.mem_append_right _ (List.mem_singleton.mpr named))) sub)
        run' (heap := fun _ => none)
        (fun _ _ found => by cases found) below (LocalsHold.nil _) read
    cases outcome_eq
    exact ⟨rfl, grows, finalBelow,
      valueGround.mono (withAllocated_sub (fun _ _ found => by cases found)
        (fun _ _ lookup => lookup) grows)⟩

/-- `groundCalls_closedCall_names` with the name steps of `nameStepsIn_closedCall_of_notName`. -/
theorem groundCalls_closedCall {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    (namesNodup : (P.map (·.name)).Nodup)
    (noPrim : ∀ name ground, (groundTable P functions).lookup name = some ground →
      ∀ state state' result, ¬ prim name [] state state' result)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps prim)
    (bytes : ByteArrayMkSteps prim) (names : NameStepsIn functions prim)
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames)
    (notName : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ nameOpNames) :
    GroundCallsIn functions
      { primitives with
        call := Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
          Source.Model.enter Source.Model.leave }
      fun name => (groundTable P functions).lookup name :=
  groundCalls_closedCall_names literal boxing byteOrder_eq namesNodup noPrim paps arrays bytes
    notArray (nameStepsIn_closedCall_of_notName names notName)

/-- **The value of a ground declaration in the closed semantics.** Under the premises of
`groundCalls_closedCall_names`, every run of the body of a declaration of `P` to which
`groundTable P functions` gives the ground value `ground`, from a state whose heap lies below its
next address, returns a value that is `ground` in its final heap, which keeps every object of the
state and lies below its next address. -/
theorem groundTable_returns_names {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    (namesNodup : (P.map (·.name)).Nodup)
    (noPrim : ∀ name ground, (groundTable P functions).lookup name = some ground →
      ∀ state state' result, ¬ prim name [] state state' result)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps prim)
    (bytes : ByteArrayMkSteps prim)
    (names : NameStepsIn functions
      (Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        Source.Model.enter Source.Model.leave))
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames)
    {declaration : Decl .impure} (member : declaration ∈ P) {body : Code .impure}
    (value_eq : declaration.value = .code body) {ground : GroundValue}
    (found : (groundTable P functions).lookup declaration.name = some ground) {joins : JoinEnv}
    {state : CertiLean.Runtime.State}
    {outcome : ExecResult (CertiLean.Runtime.model
      { primitives with
        call := Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
          Source.Model.enter Source.Model.leave })}
    (run :
      Exec (CertiLean.Runtime.model
        { primitives with
          call := Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
            Source.Model.enter Source.Model.leave }) joins state body outcome)
    (below : state.HeapBelowNext) :
    ∃ (value : Value) (final : CertiLean.Runtime.State),
      outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
        (∀ address object, state.heap address = some object →
          final.heap address = some object) ∧ final.HeapBelowNext := by
  obtain ⟨other, otherMember, named, -, otherBody, otherValue, refs, refsSub, read⟩ :=
    groundTable_lookup namesNodup found
  obtain rfl := Source.eq_of_mem_of_name_eq namesNodup otherMember member named
  rw [value_eq] at otherValue
  cases otherValue
  exact groundOf?_returns
    (primitives :=
      { primitives with
        call := Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
          Source.Model.enter Source.Model.leave })
    literal ⟨boxing.box, boxing.unbox⟩ byteOrder_eq
    (GroundCallsIn.mono
      (groundCalls_closedCall_names literal boxing byteOrder_eq namesNodup noPrim paps arrays
        bytes notArray names)
      refsSub) paps
    (arraySteps_closedCall arrays
      (fun declaration member body value_eq mem =>
        notArray declaration member body value_eq (List.mem_append_left _ mem))
      fun _ _ _ _ _ call => call)
    (byteArrayMkSteps_closedCall bytes
      (fun declaration member body value_eq named =>
        notArray declaration member body value_eq
          (List.mem_append_right _ (List.mem_singleton.mpr named)))
      fun _ _ _ _ _ call => call) run below
    (LocalsHold.nil _) read

/-- `groundTable_returns_names` with the name steps of `nameStepsIn_closedCall_of_notName`: under
the premises of `groundCalls_closedCall`, every run of the body of a declaration of the table
returns its ground value. -/
theorem groundTable_returns {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    (namesNodup : (P.map (·.name)).Nodup)
    (noPrim : ∀ name ground, (groundTable P functions).lookup name = some ground →
      ∀ state state' result, ¬ prim name [] state state' result)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps prim)
    (bytes : ByteArrayMkSteps prim) (names : NameStepsIn functions prim)
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames)
    (notName : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ nameOpNames)
    {declaration : Decl .impure} (member : declaration ∈ P) {body : Code .impure}
    (value_eq : declaration.value = .code body) {ground : GroundValue}
    (found : (groundTable P functions).lookup declaration.name = some ground) {joins : JoinEnv}
    {state : CertiLean.Runtime.State}
    {outcome : ExecResult (CertiLean.Runtime.model
      { primitives with
        call := Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
          Source.Model.enter Source.Model.leave })}
    (run :
      Exec (CertiLean.Runtime.model
        { primitives with
          call := Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
            Source.Model.enter Source.Model.leave }) joins state body outcome)
    (below : state.HeapBelowNext) :
    ∃ (value : Value) (final : CertiLean.Runtime.State),
      outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
        (∀ address object, state.heap address = some object →
          final.heap address = some object) ∧ final.HeapBelowNext :=
  groundTable_returns_names literal boxing byteOrder_eq namesNodup noPrim paps arrays bytes
    (nameStepsIn_closedCall_of_notName names notName) notArray member value_eq found run below

/-- `FunctionsAgree functions globals`: `globals` gives every function to which `functions` gives a
C name and an arity that arity. -/
def FunctionsAgree (functions : Name → Option (String × Nat)) (globals : GlobalInfo) : Prop :=
  ∀ function cFunction arity, functions function = some (cFunction, arity) →
    globals.functionArity function = some arity

/-- The concrete partial application at `globals` has `GroundPaps` for `functions` when `globals`
agrees with `functions`: it allocates the closure at the arity of `globals`
(`closurePartialApply_iff`). -/
theorem groundPaps_closurePartialApply {globals : GlobalInfo}
    (agree : FunctionsAgree functions globals) :
    GroundPaps functions (CertiLean.Runtime.closurePartialApply globals) := by
  intro function cFunction arity fixedArgs state state' result found step
  obtain ⟨n, arity_eq, -, -, rfl, rfl⟩ := CertiLean.Runtime.closurePartialApply_iff.mp step
  obtain rfl : n = arity := Option.some.inj (arity_eq.symm.trans (agree _ _ _ found))
  exact ⟨rfl, rfl⟩

/-- `GroundSource globals P name ground functions`: when `globals` gives every function to which
`functions` gives a C name and an arity that arity (`FunctionsAgree functions globals`; `functions`
maps the function of each closure of `ground` to its C name and arity, so for a closure value the
guarantee holds only at globals that agree with those arities, and with the default
`fun _ => none` the premise holds at every `globals`), a declaration of `P` named `name` has a
body, and every run of that body in the closed model
`Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.closeCallsAt globals P` of `P`
over the modeled externs, the `Array` calls, the calls that build a `Name` and `ByteArray.mk`, from
a state whose heap lies below its
next address, returns a value that is `ground` in its final heap, which keeps every object of the
state and lies below its next address. -/
def GroundSource (globals : GlobalInfo) (P : List (Decl .impure)) (name : Name)
    (ground : GroundValue) (functions : Name → Option (String × Nat) := fun _ => none) : Prop :=
  FunctionsAgree functions globals →
  ∃ declaration ∈ P, declaration.name = name ∧ ∃ body, declaration.value = .code body ∧
    ∀ {joins : JoinEnv} {state : CertiLean.Runtime.State}
      {outcome :
        ExecResult
          (CertiLean.Runtime.model
            (Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.closeCallsAt globals
              P))},
      Exec (CertiLean.Runtime.model
          (Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.closeCallsAt globals
            P))
          joins state body outcome →
        state.HeapBelowNext →
          ∃ (value : Value) (final : CertiLean.Runtime.State),
            outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
              (∀ address object, state.heap address = some object →
                final.heap address = some object) ∧ final.HeapBelowNext

/-- A closed call of `P` over the calls of `p` with the partial applications of `globals`
(`p.closeCallsAt globals P`) is a closed call of `P` over the calls of `p.withByteArrayCalls`,
which are those of `p` and the steps of `ByteArray.mk`. -/
theorem closedCallAt_withByteArrayCalls {p : CertiLean.Runtime.Primitives}
    {globals : GlobalInfo} {P : List (Decl .impure)} {f : Name} {vs : List Value}
    {s s' : CertiLean.Runtime.State} {r : Value}
    (call : (CertiLean.Runtime.model (p.closeCallsAt globals P)).call f vs s s' r) :
    (CertiLean.Runtime.model (p.withByteArrayCalls.closeCallsAt globals P)).call f vs s s' r :=
  fun R prim body => call R (fun f vs s s' r step => prim f vs s s' r (.inl step))
    fun declaration member code value_eq vs s s₀ r s₁ bind exec =>
      body declaration member code value_eq vs s s₀ r s₁
        ((Source.bindParams_withCall (rt := CertiLean.Runtime.model (p.withPartialApply globals))
          (p.withByteArrayCalls.withPartialApply globals).call _ _ _).trans bind) exec

/-- **`GroundSource` without the step of `ByteArray.mk`.** `GroundSource globals P name ground
functions` gives its guarantee also for every run in the closed model
`Source.Model.prims.withArrayCalls.withNameCalls.closeCallsAt globals P` of `P` over the modeled
externs, the `Array` calls and the calls that build a `Name`, with no step of `ByteArray.mk`: when
`globals` agrees with `functions`, a declaration of `P` named `name` has a body, and every run of
that body in that model, from a state whose heap lies below its next address, returns a value that
is `ground` in its final heap, which keeps every object of the state and lies below its next
address. Such a run is a run of the model of `GroundSource` with the same result
(`Source.exec_mono`, `closedCallAt_withByteArrayCalls`). -/
theorem GroundSource.withoutByteArrayCalls {globals : GlobalInfo} {P : List (Decl .impure)}
    {name : Name} {ground : GroundValue} {functions : Name → Option (String × Nat)}
    (source : GroundSource globals P name ground functions) :
    FunctionsAgree functions globals →
    ∃ declaration ∈ P, declaration.name = name ∧ ∃ body, declaration.value = .code body ∧
      ∀ {joins : JoinEnv} {state : CertiLean.Runtime.State}
        {outcome : ExecResult (CertiLean.Runtime.model
          (Source.Model.prims.withArrayCalls.withNameCalls.closeCallsAt globals P))},
        Exec (CertiLean.Runtime.model
            (Source.Model.prims.withArrayCalls.withNameCalls.closeCallsAt globals P))
            joins state body outcome →
          state.HeapBelowNext →
            ∃ (value : Value) (final : CertiLean.Runtime.State),
              outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
                (∀ address object, state.heap address = some object →
                  final.heap address = some object) ∧ final.HeapBelowNext := by
  intro agree
  obtain ⟨declaration, member, named, body, value_eq, runs⟩ := source agree
  refine ⟨declaration, member, named, body, value_eq, fun {joins state outcome} run below => ?_⟩
  obtain ⟨value, final, returned, rest⟩ :=
    runs (Source.exec_mono (fun _ _ _ _ _ call => closedCallAt_withByteArrayCalls call) run) below
  cases outcome with
  | returned v s =>
      cases returned
      exact ⟨_, _, rfl, rest⟩
  | unreachable s => cases returned

/-- **The ground table in the closed model over the modeled externs, with the name steps of its
closed calls.** When the names of `P` are distinct, no name of `groundTable P functions` is a
modeled extern, no declaration of `P` with a body is named `Array.mkEmpty`,
`Array.emptyWithCapacity`, `Array.push` or `ByteArray.mk`, and the closed calls of `P` over the
modeled externs at `globals` have `NameStepsIn`, every entry `(name, ground)` of
`groundTable P functions` has `GroundSource globals P name ground functions`:
`groundTable_returns_names` at that closed model. -/
theorem groundSource_of_lookup_names {P : List (Decl .impure)}
    (namesNodup : (P.map (·.name)).Nodup)
    (notPrim : ∀ entry ∈ groundTable P functions, entry.1 ∉ Source.primNames)
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames) {name : Name}
    {ground : GroundValue} (found : (groundTable P functions).lookup name = some ground)
    (globals : GlobalInfo)
    (names : NameStepsIn functions
      (Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.withPartialApply
            globals))
        P Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.call
        Source.Model.enter Source.Model.leave)) :
    GroundSource globals P name ground functions := by
  obtain ⟨declaration, member, named, -, body, value_eq, -⟩ := groundTable_lookup namesNodup found
  subst named
  refine fun agree => ⟨declaration, member, rfl, body, value_eq, fun run below => ?_⟩
  exact groundTable_returns_names
    (primitives :=
      Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.withPartialApply globals)
    (prim := Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.call)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ rfl
    namesNodup
    (fun name ground found _ _ _ step => by
      rcases step with ((step | step) | step) | ⟨-, step⟩
      · obtain ⟨before, after, table_eq, -⟩ := List.lookup_eq_some_iff.mp found
        exact notPrim (name, ground) (table_eq ▸ List.mem_append_right _ (List.mem_cons_self ..))
          (Source.Model.Prim.mem_primNames step)
      · exact not_arrayCall_nil step
      · exact not_nameCall_nil step
      · obtain ⟨_, _, _, _, _, values_eq, -⟩ := step
        cases values_eq)
    (groundPaps_closurePartialApply agree) arraySteps_withByteArrayCalls_prims
    byteArrayMkSteps_withByteArrayCalls_prims names notArray member value_eq found run below

/-- **The ground table in the closed model over the modeled externs.** When the names of `P` are
distinct, no name of `groundTable P functions` is a modeled extern and no declaration of `P` with a
body is named `Array.mkEmpty`, `Array.emptyWithCapacity`, `Array.push`, `ByteArray.mk` or after a
function of `nameOpNames`, every entry `(name, ground)` of `groundTable P functions` has
`GroundSource globals P name ground functions` for every `globals`:
`groundSource_of_lookup_names` (`groundTable_returns_names`) at
`Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.closeCallsAt globals P`, whose
literal and box steps and byte order are those of the 64-bit little-endian runtime, whose `Array`
calls are their steps (`arraySteps_withByteArrayCalls_prims`), whose `ByteArray.mk` is its step
(`byteArrayMkSteps_withByteArrayCalls_prims`) and whose calls that build a `Name` return their
ground values (`nameStepsIn_withByteArrayCalls_prims`, then `nameStepsIn_closedCall_of_notName`). -/
theorem groundSource_of_lookup {P : List (Decl .impure)} (namesNodup : (P.map (·.name)).Nodup)
    (notPrim : ∀ entry ∈ groundTable P functions, entry.1 ∉ Source.primNames)
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames)
    (notName : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ nameOpNames) {name : Name}
    {ground : GroundValue} (found : (groundTable P functions).lookup name = some ground)
    (globals : GlobalInfo) : GroundSource globals P name ground functions :=
  groundSource_of_lookup_names namesNodup notPrim notArray found globals
    (nameStepsIn_closedCall_of_notName
      (primitives :=
        Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.withPartialApply globals)
      nameStepsIn_withByteArrayCalls_prims notName)

section Names

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq

set_option backward.match.sparseCases false in
/-- The equality of two names, the string components compared by their UTF-8 bytes from the last
byte (`Utf8.Name.bytesEq` compares them from the first byte). The names of the declarations of a
recording share their prefix, so two different ones differ near the end. -/
def nameReversedBytesEq : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str left leftString, .str right rightString =>
      decide ((Utf8.bytes leftString).reverse = (Utf8.bytes rightString).reverse) &&
        nameReversedBytesEq left right
  | .num left leftNumber, .num right rightNumber =>
      decide (leftNumber = rightNumber) && nameReversedBytesEq left right
  | _, _ => false

/-- `nameReversedBytesEq` decides the equality of names. -/
theorem nameReversedBytesEq_iff {left right : Name} :
    nameReversedBytesEq left right = true ↔ left = right := by
  induction left generalizing right <;> cases right <;>
    simp_all [nameReversedBytesEq, Utf8.bytes_inj, and_comm]

/-- The decidable equality of names by `nameReversedBytesEq`. -/
@[instance_reducible]
def nameReversedBytesDecEq : DecidableEq Name := fun left right =>
  decidable_of_iff (nameReversedBytesEq left right = true) nameReversedBytesEq_iff

/-- Whether the names of `names` are distinct: at once when their numbers `Name.index` are distinct
(`KeyTrie.nodupCheck`), by comparing every two names by `nameReversedBytesEq` otherwise. -/
def namesNodupCheck (names : List Name) : Bool :=
  KeyTrie.nodupCheck (names.map Name.index) ||
    @decide names.Nodup (@List.nodupDecidable Name nameReversedBytesDecEq names)

/-- `namesNodupCheck` decides `List.Nodup`. -/
theorem namesNodupCheck_iff {names : List Name} : namesNodupCheck names = true ↔ names.Nodup := by
  unfold namesNodupCheck
  rw [Bool.or_eq_true,
    @decide_eq_true_iff _ (@List.nodupDecidable Name nameReversedBytesDecEq names)]
  exact ⟨fun checked => checked.elim (fun numbers => List.Pairwise.of_map Name.index
    (fun _ _ differ same => differ (congrArg Name.index same))
    (of_decide_eq_true ((KeyTrie.nodupCheck_eq_decide _).symm.trans numbers))) id,
    Or.inr⟩

/-- The first UTF-8 byte of the last string component of a name, `none` when the last component is
a number or there is none. -/
def nameLastHead? : Name → Option UInt8
  | .str _ s => (Utf8.bytes s).head?
  | _ => none

/-- The values of `nameLastHead?` on the names of `Source.primNames`. -/
def primHeads : List (Option UInt8) :=
  [some 97, some 115, some 109, some 100, some 98, some 111, some 116, some 110, some 101, some 108,
    some 120, some 99, some 103]

/-- Every name of `Source.primNames` has its `nameLastHead?` in `primHeads`. -/
theorem primHeads_complete : ∀ name ∈ Source.primNames, nameLastHead? name ∈ primHeads := by
  decide +kernel

/-- Whether `name` is no name of `Source.primNames`: at once when `nameLastHead? name` is not in
`primHeads`, by comparing `name` with every name of `Source.primNames` otherwise. -/
def notPrimCheck (name : Name) : Bool :=
  !(primHeads.contains (nameLastHead? name)) || decide (name ∉ Source.primNames)

/-- `notPrimCheck` decides `name ∉ Source.primNames`. -/
theorem notPrimCheck_iff {name : Name} : notPrimCheck name = true ↔ name ∉ Source.primNames := by
  unfold notPrimCheck
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff]
  constructor
  · rintro (fresh | notMember)
    · intro member
      have found := List.contains_iff_mem.mpr (primHeads_complete name member)
      rw [fresh] at found
      exact Bool.false_ne_true found
    · exact notMember
  · exact Or.inr

/-- Whether no call of `name` has a step in the closed model of `P` over the modeled externs, the
`Array` calls, the calls that build a `Name` and `ByteArray.mk`: `name` is no modeled extern
(`notPrimCheck`), no name of the `Array` table or of `nameOpNames` and not `ByteArray.mk`, and no
declaration of `P` with a body has it (`nameReversedBytesEq`). -/
def noStepCheck (P : List (Decl .impure)) (name : Name) : Bool :=
  notPrimCheck name &&
    decide (name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name ∧
      name ∉ nameOpNames ∧ name ≠ ``ByteArray.mk) &&
    P.all fun declaration =>
      match declaration.value with
      | .code _ => !nameReversedBytesEq declaration.name name
      | .extern _ => true

/-- A name with `noStepCheck P` has no step of
`Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls` and no declaration of `P`
with a body has it. -/
theorem noStepCheck_absent {P : List (Decl .impure)} {name : Name}
    (checked : noStepCheck P name = true) :
    (∀ values state state' result,
      ¬ Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.call name values state
        state' result) ∧
      ∀ declaration ∈ P, ∀ body, declaration.value = .code body → declaration.name ≠ name := by
  simp only [noStepCheck, Bool.and_eq_true, notPrimCheck_iff, decide_eq_true_eq,
    List.all_eq_true] at checked
  obtain ⟨⟨prim, array, notName, notMk⟩, bodies⟩ := checked
  refine ⟨fun values state state' result step => ?_,
    fun declaration member body value_eq same => ?_⟩
  · rcases step with (step | step) | ⟨same, -⟩
    · exact Source.Model.not_call_withArrayCalls_prims prim array step
    · exact notName (NameCall.mem step)
    · exact notMk same
  · have named := bodies declaration member
    simp only [value_eq, Bool.not_eq_true'] at named
    rw [nameReversedBytesEq_iff.mpr same] at named
    cases named

/-- Whether the body `body` of `declaration` returns the ground values of `nameCall?` at its name,
by one of two reads: every path of `body` reaches a call of a function with `noStepCheck P`
(`stuckCode`), or `declaration` is a function of `mkStrNames` whose body builds the name of its
strings from the anonymous name (`nameChainCheck`). -/
def nameBodyCheck (P : List (Decl .impure)) (declaration : Decl .impure) (body : Code .impure) :
    Bool :=
  stuckCode (noStepCheck P) [] body ||
    (decide (declaration.name ∈ mkStrNames) && nameChainCheck declaration.params.toList body)

/-- Whether the names of `P` are distinct, no name of `groundTable P functions` is a modeled extern,
no declaration of `P` with a body is named after an extern of `groundArrayNames`, and the body of
every declaration of `P` named after a function of `nameOpNames` passes `nameBodyCheck`, with the
names compared by their UTF-8 bytes. It compares every two names of `P` from the last byte of each
component (`namesNodupCheck`), every name of the table whose last component starts with a byte of
`primHeads` with the names of `Source.primNames` (`notPrimCheck`), and the name of every
declaration of `P` with a body with the four names of `groundArrayNames` and the ten of
`nameOpNames` (`Utf8.Name.bytesDecEq`). -/
def groundNamesCheck (P : List (Decl .impure))
    (functions : Name → Option (String × Nat) := fun _ => none) : Bool :=
  namesNodupCheck (P.map (·.name)) &&
    (groundTable P functions).all (fun entry => notPrimCheck entry.1) &&
    P.all fun declaration =>
      match declaration.value with
      | .code body => decide (declaration.name ∉ groundArrayNames) &&
          (decide (declaration.name ∉ nameOpNames) || nameBodyCheck P declaration body)
      | .extern _ => true

end Names

/-- `groundSource_of_lookup_names` with its premises on the names decided by `groundNamesCheck`:
for every `P` with `groundNamesCheck P functions = true`, every entry `(name, ground)` of
`groundTable P functions` has `GroundSource globals P name ground functions` for every `globals`.
The closed calls of `P` have the name steps (`nameStepsIn_closedCall_of_bodies`): the body of a
declaration named after a function of `nameOpNames` has `NameBodyIn` by `nameBodyIn_of_stuck`
(with `noStepCheck_absent`) or `nameBodyIn_of_chain`. -/
theorem groundSource_of_check {P : List (Decl .impure)} {name : Name} {ground : GroundValue}
    (check : groundNamesCheck P functions = true)
    (found : (groundTable P functions).lookup name = some ground)
    (globals : GlobalInfo) : GroundSource globals P name ground functions := by
  simp only [groundNamesCheck, Bool.and_eq_true, List.all_eq_true, namesNodupCheck_iff,
    notPrimCheck_iff] at check
  have bodies : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames ∧
        (declaration.name ∉ nameOpNames ∨ nameBodyCheck P declaration body = true) := by
    intro declaration member body value_eq
    have names := check.2 declaration member
    simpa only [value_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using names
  intro agree
  refine groundSource_of_lookup_names check.1.1 check.1.2
    (fun declaration member body value_eq => (bodies declaration member body value_eq).1) found
    globals (nameStepsIn_closedCall_of_bodies
      (primitives :=
        Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.withPartialApply globals)
      nameStepsIn_withByteArrayCalls_prims fun declaration member body value_eq named => ?_) agree
  rcases (bodies declaration member body value_eq).2 with notName | checked
  · exact absurd named notName
  · simp only [nameBodyCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
    rcases checked with stuck | ⟨mkStr, chain⟩
    · exact nameBodyIn_of_stuck (fun _ called => noStepCheck_absent called) stuck
    · exact nameBodyIn_of_chain (fun _ _ _ _ evaluation => evaluation)
        ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ rfl
        (groundPaps_closurePartialApply agree) arraySteps_withByteArrayCalls_prims
        byteArrayMkSteps_withByteArrayCalls_prims
        (fun declaration member body value_eq => (bodies declaration member body value_eq).1)
        mkStr chain

end CertiLean.EmitC.ToClight
