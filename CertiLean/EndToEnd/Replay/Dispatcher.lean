/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Runtime.DispatcherExternals
public import CertiLean.EndToEnd.Replay.Completeness
public import CertiLean.EndToEnd.Replay.RefCount

import all CertiLean.Contract.ReplayHeap

/-!
# Replay completeness for statically checked dispatcher calls

Reuse the call graph, callee and external-signature checks from certification.
The checker needs no execution-specific runtime assumptions in this fragment.
-/

public section

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.RuntimeRefinement

local notation "ctx" => LP64ClightContext.context

/-- The two scalar-test calls supply exactly the parity checks replay needs. -/
theorem heap_scalar_complete (p : CheckedProgram) (fuel : Nat) {r : Runtime.Interface}
    {ef vs m} {t : r.Trace} {v m'} (call : IsScalarRuntimeLayer.Call r ef vs m t v m') :
    (heap p fuel ef vs m).isSome = true := by
  cases call with
  | tagged odd => simp only [heap, odd, ↓reduceDIte]; rfl
  | heap even => simp only [heap, even, ↓reduceDIte]; rfl

/-- UInt32 boxing is immediate on LP64. The allocating calls have distinct externals. -/
theorem heap_box_complete (p : CheckedProgram) (fuel : Nat) {r : Runtime.Interface}
    {ef vs m} {t : r.Trace} {v m'} (ext : ef = ScalarBoxing.boxExternal ctx .uint32)
    (call : ScalarBoxingRuntimeLayer.Call r ef vs m t v m') :
    (heap p fuel ef vs m).isSome = true := by
  cases call with
  | uint32 _ args _ _ _ => rw [args, ext]; rfl
  | allocating he _ _ _ _ =>
    rw [ext] at he
    cases ‹AllocatingBoxedScalar› <;> simp only [AllocatingBoxedScalar.boxingType] at he <;>
      exact absurd he (by decide)

/-- The allocation contract witnesses each intermediate memory and the packed
header word needed to replay the two stores. -/
theorem allocCtor_complete {m m' : Memory.State} {tag fields size words : Nat}
    (h : ConstructorAllocationMemory m m' tag fields words size) :
    allocCtor m tag fields size words = some ⟨m', h⟩ := by
  obtain ⟨rc, rcStore, carrier, read, write⟩ := id h
  simp only [allocCtor, Option.attach_eq_some _ ⟨_, rcStore⟩, Option.bind_eq_bind,
    Option.bind_some, Option.attach_eq_some _ ⟨_, read⟩, Option.attach_eq_some _ ⟨_, write⟩]
  rfl

/-- Constructor calls consume no release fuel. The ABI passes a single total
scalar byte count, so allocation reconstructs the same block even when the
source separates machine words from other scalar fields. -/
theorem heap_constructor_complete {base : Runtime.Interface} {p : CheckedProgram}
    {ef : Clight.ExternalFunction} {vs : List Value} {m m' : Memory.State}
    {t : base.Trace} {v : Value} (fuel : Nat)
    (h : ConstructorRuntimeLayer.Call base p dispatcherIds ef vs m t v m') :
    (heap p fuel ef vs m).isSome = true := by
  cases h with
  | allocation tagFit fieldsFit sizeFit ext args trace result transition =>
    rename_i tag fields words size
    subst ef vs
    have tagLt : tag < UInt32.size := Nat.lt_of_le_of_lt tagFit (by decide)
    have fieldsLt : fields < UInt32.size := Nat.lt_trans fieldsFit (by decide)
    have sizeLt : constructorScalarBytes words size < UInt32.size := Nat.lt_trans sizeFit (by decide)
    have allocation : ConstructorAllocationMemory m m' tag fields 0
        (constructorScalarBytes words size) := by
      obtain ⟨rc, store, packed⟩ := transition
      refine ⟨rc, ?_, packed⟩
      simpa [constructorAllocationBytes, constructorScalarBytes] using store
    rw [← UInt32.toNat_ofNat_of_lt' sizeLt, ← UInt32.toNat_ofNat_of_lt' fieldsLt,
      ← UInt32.toNat_ofNat_of_lt' tagLt] at allocation
    have fit : (UInt32.ofNat tag).toNat ≤ RuntimeLimits.lean64.maxCtorTag ∧
        (UInt32.ofNat fields).toNat < RuntimeLimits.lean64.maxCtorFields ∧
        constructorScalarBytes 0 (UInt32.ofNat (constructorScalarBytes words size)).toNat <
          RuntimeLimits.lean64.maxCtorScalarBytes := by
      rw [UInt32.toNat_ofNat_of_lt' tagLt, UInt32.toNat_ofNat_of_lt' fieldsLt,
        UInt32.toNat_ofNat_of_lt' sizeLt]
      exact ⟨tagFit, fieldsFit, by simpa [constructorScalarBytes] using sizeFit⟩
    simp only [heap, constructorScalarSizeValue, constructorNaturalValue, dite_true,
      dite_eq_left fit, allocCtor_complete allocation, Option.bind_eq_bind, Option.bind_some]
    rfl
  | setter fit ext args trace result assignment =>
    rename_i b i a
    subst ef vs
    unfold Memory.assign at assignment
    rw [← UInt32.toNat_ofNat_of_lt' fit] at assignment
    simp only [heap, constructorNaturalValue, dite_true,
      Option.attach_eq_some _ ⟨_, assignment⟩, Option.bind_eq_bind, Option.bind_some]
    rfl

/-- All runtime signatures admitted by the dispatcher's closed-call check
are covered. Extra bignum signatures can occur syntactically, but cannot
contribute a transition in this particular runtime. -/
theorem heap_dispatcher_complete {p : CheckedProgram} {ef vs m t v m'}
    (allowed : GeneratedRuntime.Payload ef ∨ ReleaseExternal ef ∨ BignumExternal ef)
    (call : (dispatcher p).externalCall ef vs m t v m') :
    ∃ bound, ∀ n ≥ bound, (heap p n ef vs m).isSome = true := by
  rcases allowed with payload | released | big
  · rcases GeneratedRuntime.call_cases (program := p) (ids := dispatcherIds)
      excludesOn_empty payload call with ctor | box | scalar | rc
    · exact ⟨0, fun n _ => heap_constructor_complete n ctor⟩
    · exact ⟨0, fun n _ => heap_box_complete p n
        (GeneratedRuntime.scalarBoxing_external payload box) box⟩
    · exact ⟨0, fun n _ => heap_scalar_complete p n scalar⟩
    · exact heap_refCount_complete p rc
  · exact heap_refCount_complete p (refCountCall_of_dispatcher_release released call)
  · exact absurd call (not_externalCall_dispatcher_of_bignum big)

/-- Every operation selected by numeric dispatch replays its deterministic rule,
including the final memory after releasing a consumed integer. -/
theorem numericOperation_complete {ef op} (found : numericOperation ef = some op) :
    op.Complete :=
  numericOperation_complete_of_release release_complete found

open CertiLean.Source.Claim

/-- A closed graph and a complete checker for its external calls suffice
for replay of every terminating execution, independent of the runtime layer. -/
theorem rounds_iff_closedGraph {p : CheckedProgram} {functions : List Clight.Ident}
    {allowed : List Clight.ExternalFunction} {id : Clight.Ident}
    {f : Clight.Function} {args : List Value} {m : Memory.State} {v : Value}
    {r : Runtime.Interface} (handlers : Nat → Handler r)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck p functions = true)
    (checked : calledExternalsCheck p functions allowed = true)
    (member : id ∈ functions) (entry : entry? p id = some f)
    (complete : ∀ ef ∈ allowed, ∀ vs m t v m', r.externalCall ef vs m t v m' →
      ∃ bound, ∀ n ≥ bound, (handlers n ef vs m).isSome = true) :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (handlers n) id args n = some (f, v)) ↔
    (clightSystem p r f).Run ⟨args, m, .stop⟩ v := by
  have defined : DefinedFunctions p functions f := by
    refine ⟨id, member, lookup_of_lookupKey ?_⟩
    unfold entry? at entry
    split at entry <;> cases entry
    assumption
  rw [rounds_iff entry]
  exact ⟨And.right, fun path =>
    ⟨EventuallyCovered.of_callsClosedCheck names closed checked defined complete path, path⟩⟩

/-- A checkable signature set for the literal runtime, admitting numeric
operations including allocating big-number calls and the heap dispatcher. -/
def numericSignature (ef : Clight.ExternalFunction) : Bool :=
  numericOrHeap ef && ((numericOperation ef).isSome || decide (ef ∈ dispatcherExternals))

/-- Every allowed numeric signature has a complete literal handler, including
the ordinary heap fallback when the numeric table has no entry. -/
private theorem numeric_complete {p : CheckedProgram} {ef vs m t v m'}
    (supported : numericSignature ef = true)
    (call : (literalRuntime p).externalCall ef vs m t v m') :
    ∃ bound, ∀ n ≥ bound, (literals p n ef vs m).isSome = true := by
  have ⟨selected, valid⟩ := Bool.and_eq_true_iff.mp (supported)
  refine literals_complete_of_numeric selected (fun _ h => numericOperation_complete h) ?_ call
  intro absent step
  have present : ef ∈ dispatcherExternals := by simpa only
    [absent, Option.isSome_none, Bool.false_or, decide_eq_true_eq] using valid
  exact heap_dispatcher_complete
    ((payloadRelease_of_mem_dispatcherExternals ef present).imp_right Or.inl) step

/-- Numeric operations can execute here, unlike in the bare dispatcher.
Every selected operation checks the same result and final memory as its rule. -/
theorem numeric_rounds_iff_run {p : CheckedProgram} {functions : List Clight.Ident}
    {allowed : List Clight.ExternalFunction} {id : Clight.Ident}
    {f : Clight.Function} {args : List Value} {m : Memory.State} {v : Value}
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck p functions = true)
    (checked : calledExternalsCheck p functions allowed = true)
    (supported : allowed.all numericSignature = true)
    (member : id ∈ functions) (entry : entry? p id = some f) :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (literals p n) id args n = some (f, v)) ↔
    (clightSystem p (literalRuntime p) f).Run ⟨args, m, .stop⟩ v := by
  apply rounds_iff_closedGraph (literals p) names closed checked member entry
  intro ef mem vs m t v m' call
  exact numeric_complete (List.all_eq_true.mp supported ef mem) call

/-- For a source-certified decision in the numeric fragment, every
sufficiently large replay agrees with the source, including false answers. -/
theorem numeric_decision_iff {p : CheckedProgram} {functions : List Clight.Ident}
    {allowed : List Clight.ExternalFunction} {id : Clight.Ident}
    {f : Clight.Function} {args : List Value} {m : Memory.State}
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck p functions = true)
    (checked : calledExternalsCheck p functions allowed = true)
    (supported : allowed.all numericSignature = true)
    (member : id ∈ functions) (entry : entry? p id = some f)
    {out : Bool → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → Bool} {goal : Prop} [Decidable goal]
    (total : TotalCorrect (clightSystem p (literalRuntime p) f)
      (inputsAt p (literalRuntime p) args (some m)) (clightOutputs p (literalRuntime p) out inj) spec)
    (decision : spec () = decide goal) (answer : Bool) :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (literals p n) id args n = some (f, out answer)) ↔
      decide goal = answer := by
  rw [numeric_rounds_iff_run names closed checked supported member entry,
    run_decision_iff total decision]

/-- The cached checker uses application and initializer layers. Exclude signatures
that these layers intercept before reusing the literal semantics. -/
def cachedNumericSignature (ef : Clight.ExternalFunction) : Bool :=
  ordinarySignature ef && numericSignature ef

/-- The cached checker used by the tactic eventually recognizes exactly the
terminating runs of every closed program in this signature fragment. -/
theorem Stack.numeric_iff_run {p : CheckedProgram} {functions : List Clight.Ident}
    {allowed : List Clight.ExternalFunction} {id : Clight.Ident}
    {f : Clight.Function} {args : List Value} {m : Memory.State} {v : Value}
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck p functions = true)
    (checked : calledExternalsCheck p functions allowed = true)
    (supported : allowed.all cachedNumericSignature = true)
    (member : id ∈ functions) (entry : entry? p id = some f) :
    (∃ bound, ∀ n ≥ bound, Stack.check (some m) p id args n = some (f, v)) ↔
    (clightSystem p (applicationRuntime p) f).Run ⟨args, m, .stop⟩ v := by
  rw [Stack.check_iff entry, ← rounds_iff (handlers := applications p) entry]
  apply rounds_iff_closedGraph (applications p) names closed checked member entry
  intro ef mem vs m t v m' call
  obtain ⟨ordinary, numeric⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp supported ef mem)
  exact applications_complete_of_ordinary ordinary (fun _ => numeric_complete numeric) call

/-- For a source-certified decision in the cached numeric fragment, every
sufficiently large replay agrees with the source, including false answers. -/
theorem Stack.numeric_decision_iff {p : CheckedProgram} {functions : List Clight.Ident}
    {allowed : List Clight.ExternalFunction} {id : Clight.Ident}
    {f : Clight.Function} {args : List Value} {m : Memory.State}
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck p functions = true)
    (checked : calledExternalsCheck p functions allowed = true)
    (supported : allowed.all cachedNumericSignature = true)
    (member : id ∈ functions) (entry : entry? p id = some f)
    {out : Bool → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → Bool} {goal : Prop} [Decidable goal]
    (total : TotalCorrect (clightSystem p (applicationRuntime p) f)
      (inputsAt p (applicationRuntime p) args (some m)) (clightOutputs p (applicationRuntime p) out inj) spec)
    (decision : spec () = decide goal) (answer : Bool) :
    (∃ bound, ∀ n ≥ bound, Stack.check (some m) p id args n = some (f, out answer)) ↔
      decide goal = answer := by
  rw [Stack.numeric_iff_run names closed checked supported member entry,
    run_decision_iff total decision]

section CallGraph
variable {p : CheckedProgram} {functions : List Clight.Ident} {id : Clight.Ident}
    {f : Clight.Function} {args : List Value} {m : Memory.State}
    {bignums : List Clight.ExternalFunction}
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck p functions = true)
    (checked : calledExternalsCheck p functions (dispatcherExternals ++ bignums) = true)
    (supported : bignums.all bignumExternal = true)
    (member : id ∈ functions) (entry : entry? p id = some f)
include names closed checked supported member entry

/-- For every checked call graph in the dispatcher fragment, the actual
batched checker succeeds at all sufficiently large budgets exactly for
the results of Clight execution. The graph checks are those generated by
`Certify.Calls.layeredTotal` and are independent of the
arguments, entry memory, path length and return value. -/
theorem heap_rounds_iff_run {v : Value} :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (heap p n) id args n = some (f, v)) ↔
    (clightSystem p (dispatcher p) f).Run ⟨args, m, .stop⟩ v := by
  exact rounds_iff_closedGraph (heap p) names closed checked member entry
    (fun ef mem _ _ _ _ _ call =>
      heap_dispatcher_complete (functional_of_mem_dispatcherAllowed supported ef mem) call)

/-- A source-certified closed decision in the checked graph fragment requires
no per-execution replay proof and no additional runtime coverage premise. -/
theorem heap_decision_iff {out : Bool → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → Bool} {goal : Prop} [Decidable goal]
    (total : TotalCorrect (clightSystem p (dispatcher p) f)
      (inputsAt p (dispatcher p) args (some m)) (clightOutputs p (dispatcher p) out inj) spec)
    (decision : spec () = decide goal) (answer : Bool) :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (heap p n) id args n = some (f, out answer)) ↔
      decide goal = answer := by
  rw [heap_rounds_iff_run names closed checked supported member entry,
    run_decision_iff total decision]

end CallGraph

end CertiLean.EndToEnd.Replay
