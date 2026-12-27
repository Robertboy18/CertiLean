/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Runtime.CalledExternalsKey
public import CertiLean.EndToEnd.Claim.ImmediateCall
public import CertiLean.EndToEnd.Evaluation.ObjectIndex
public import CertiLean.Simulation.Dispatcher
public import CertiLean.Source.Claim.ClosedCall

/-!
# Total correctness of generated constructor indices

The discriminant is the observable part of an input. Both the immediate and
the allocated representation are covered, with arbitrary payloads, other heap
objects, ignored arguments, and call continuations. The result is a tagged Nat.
-/

@[expose] public section

namespace CertiLean.EmitC.ObjectIndexTarget
open CompCert.V318 Concrete Concrete.Runtime Concrete.Laws EndToEnd Source.Claim

/-- Internal functions reachable from the caller. Only the adapted scalar test is external. -/
def functions (caller : Clight.Ident) : List Clight.Ident :=
  [caller, symbol, headerIds.objectTag, ident "lean_box", headerIds.unbox, headerIds.pointerTag]

/-- The call-closure and determinism obligations for a total-correctness proof at the dispatcher. -/
def CallGraph (program : CheckedProgram) (fn : Clight.Function) : Prop :=
  ∃ S E callee, ClightSemantics.ExternalCallsClosed (clightModel program (dispatcher program))
      (Clight1FunctionEntry program (dispatcher program)) S E callee ∧
    ClightSemantics.ExternalsFunctional (clightModel program (dispatcher program)) E ∧ S fn

/-- Closing a caller under a list of internal functions and the scalar
test supplies determinism for every call reachable from that caller. -/
theorem callGraphOfChecks {program : CheckedProgram} {caller : Clight.Ident} {fn : Clight.Function}
    {callees : List Clight.Ident} (names : (program.input.definitions.map Prod.fst).Nodup)
    (entry : lookupKey caller.toNat program.input.definitions = some (.function (.internal fn)))
    (closed : callsClosedCheckKey program (caller :: callees) = true)
    (checked : calledExternalsCheckKey program (caller :: callees) [AdaptedHeader.isScalar] = true) :
    CallGraph program fn := by
  refine ⟨_, _, _, externalCallsClosed_of_callsClosedCheck names
    (callsClosedCheck_of_key closed), ?_, caller, List.mem_cons_self, lookup_of_lookupKey entry⟩
  intro external _ _ _ _ _ _ _ _ called left right
  have scalar := List.mem_singleton.mp
    (mem_of_calledExternalsCheck (calledExternalsCheck_of_key checked) called)
  exact externalsFunctional_dispatcher program program
    (.inr (.inr (.inr (.inl scalar)))) left right

/-- The caller and the object-tag helpers form a closed graph whose only external call is
functional. Other functions in the translation unit need no closure or determinism proof. -/
theorem callGraph {program : CheckedProgram} {caller : Clight.Ident} {fn : Clight.Function}
    (bindings : Bindings program)
    (entry : lookupKey caller.toNat program.input.definitions = some (.function (.internal fn)))
    (closed : callsClosedCheckKey program (functions caller) = true)
    (checked : calledExternalsCheckKey program (functions caller) [AdaptedHeader.isScalar] = true) :
    CallGraph program fn := by
  obtain ⟨_, _, slice⟩ := bindings.header
  exact callGraphOfChecks slice.objectTag.namesNodup entry closed checked

end CertiLean.EmitC.ObjectIndexTarget

namespace CertiLean.EndToEnd.ObjectIndex

open CompCert.V318 Concrete EmitC Source.Claim ObjectIndexTarget

/-- A member of a translation unit with unique symbol names is also its keyed lookup. -/
theorem lookupKey_of_member {name : Clight.Ident} {entry : Clight.GlobDef}
    {defs : List (Clight.Ident × Clight.GlobDef)}
    (unique : (defs.map Prod.fst).Nodup) (member : (name, entry) ∈ defs) :
    lookupKey name.toNat defs = some entry := by
  rw [lookupKey_toNat]
  induction defs with
  | nil => cases member
  | cons head tail ih =>
    obtain ⟨key, value⟩ := head
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp member with eq | mem
    · cases eq
      simp [List.lookup]
    · have diff : name ≠ key := fun eq => unique.1 (eq ▸ List.mem_map_of_mem mem)
      have ne : (name == key) = false := by simpa using diff
      simp [List.lookup, ne, ih unique.2 mem]

/-- Recover the caller and wrapper from the checked lowering, without evaluating a fresh
lookup of the caller or repeating the header assembly proof. -/
theorem Prepared.callGraph {recording root} (prepared : Prepared recording root)
    (checks : Lookups prepared.evaluation.lowered prepared.symbol prepared.entryFunction)
    (closed : callsClosedCheckKey prepared.entryProgram (functions prepared.symbol) = true)
    (checked : calledExternalsCheckKey prepared.entryProgram (functions prepared.symbol)
      [AdaptedHeader.isScalar] = true) :
    CallGraph prepared.entryProgram prepared.entryFunction := by
  have bindings := linkedBindings prepared.linked (evaluate_valid prepared.evaluated)
    (List.mem_of_find?_eq_some checks.wrapper_eq)
  obtain ⟨_, _, slice⟩ := bindings.header
  exact ObjectIndexTarget.callGraph bindings (lookupKey_of_member slice.objectTag.namesNodup
    (Program.assemble_loweredDefinition_mem _ _ _ _ _ _
      (List.mem_of_find?_eq_some checks.caller_eq) prepared.linked.assemble_eq)) closed checked

end CertiLean.EndToEnd.ObjectIndex
namespace CertiLean.EmitC.ObjectIndexTarget
open CompCert.V318 Concrete Concrete.Runtime Concrete.Laws EndToEnd Source.Claim
/-- A constructor discriminant, independent of payloads. A tagged constant
and a constructor header can both represent the same discriminant. -/
structure Discriminant where
  index : Nat
  fits : index < UInt32.size

/-- Relate a Lean constructor to any represented object with its discriminant.
The prefix is arbitrary because the generated caller never reads it. -/
def inputs {A : Type} (program : CheckedProgram) (layout : Layout)
    (shape : A → Discriminant) : Inputs A (ClightCall program (dispatcher program)) where
  Rep a x := ∃ (front : List Value) (v : Value), ∃ reserved allocation state source,
    x.arguments = front ++ [v] ∧ layout.ignored.length = front.length ∧
    AllocationStateRelation headerIds.projection reserved allocation state x.memory ∧
    BlockAllocation.ValueRelation allocation source v ∧
    Source.Model.objectTag? state source = some (shape a).index
  covers a := by
    -- Every possible discriminant has a concrete, immediate representative.
    let n := (shape a).index
    let front := List.replicate layout.ignored.length (Value.long 1)
    have fit := (shape a).fits
    have small : ImageValue.WellFormed 0 (.tagged n) := by
      change (shape a).index < 2^63
      exact Nat.lt_trans fit (by decide)
    obtain ⟨allocation, world, values⟩ :=
      HeapImage.exists_stateRelation headerIds.projection [] (by trivial) Memory.empty
    refine ⟨⟨front ++ [.long (taggedWord n)], _, .stop⟩,
      front, _, _, allocation, _, _, rfl, (List.length_replicate ..).symm,
      world, values (.tagged n) small, ?_⟩
    exact ite_eq_left fit

/-- All executions return the safe index. The encoding is derived separately
from the source constructors, and the object read uses the actual caller memory. -/
theorem total {A : Type} {program : CheckedProgram} {layout : Layout} {fn : Clight.Function}
    (bindings : Bindings program) (matched : layout.Matches fn)
    (graph : CallGraph program fn)
    {shape : A → Discriminant} {spec : A → Nat}
    (agree : ∀ a, (shape a).index = spec a) :
    TotalCorrect (clightSystem program (dispatcher program) fn)
      ((inputs program layout shape).atCalls fun _ _ h => h)
      (clightValueOutputs program (dispatcher program) (MemRep.nat.holds Memory.empty)
        (MemRep.nat.functional Memory.empty)) spec := by
  obtain ⟨S, E, callee, closed, functional, member⟩ := graph
  apply (clightSystem_projection program (dispatcher program) fn).totalCorrect
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed functional
      member hx.2) ?_
  rintro a x ⟨⟨front, v, reserved, allocation, state, source, args, arity, world, related, read⟩, hk⟩
  rw [agree] at read
  obtain ⟨tagged, final, _, traces, steps⟩ := framed
    (dataRuntimeIncludes_dispatcher program).isScalar bindings matched world related read front arity
  have run := steps .stop
  rw [← args] at run
  exact ⟨(_, final), clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) run,
    holds_of_valueRelation_tagged tagged⟩

end CertiLean.EmitC.ObjectIndexTarget

namespace CertiLean.EndToEnd.ObjectIndex
open CompCert.V318 Concrete EmitC Source.Claim ObjectIndexTarget

/-- Reuse the selected row and linked header when transferring the source
discriminant proof to a concrete function in the generated program. -/
theorem Prepared.total {recording root} (prepared : Prepared recording root)
    (checks : Lookups prepared.evaluation.lowered prepared.symbol prepared.entryFunction)
    {layout : Layout} (matched : layout.Matches prepared.entryFunction)
    (graph : CallGraph prepared.entryProgram prepared.entryFunction)
    (A : Type) (shape : A → Discriminant) (spec : A → Nat)
    (agree : ∀ a, (shape a).index = spec a) :
    TotalCorrect (clightSystem prepared.entryProgram (dispatcher prepared.entryProgram)
      prepared.entryFunction)
      ((inputs prepared.entryProgram layout shape).atCalls fun _ _ h => h)
      (clightValueOutputs prepared.entryProgram (dispatcher prepared.entryProgram)
        (MemRep.nat.holds Memory.empty) (MemRep.nat.functional Memory.empty)) spec :=
  ObjectIndexTarget.total (linkedBindings prepared.linked (evaluate_valid prepared.evaluated)
    (List.mem_of_find?_eq_some checks.wrapper_eq)) matched graph agree

end CertiLean.EndToEnd.ObjectIndex
