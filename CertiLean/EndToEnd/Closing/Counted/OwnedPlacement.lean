/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Closure.RootsReached
public import CertiLean.EndToEnd.Closing.Counted.Placement

/-!
# Owned arguments in counted placements

The caller can build more than constructor and closure trees. It can interleave
other objects whose target representation only needs a count. These objects
may be passed through unkept parameters. A saturated one may also be owned
or captured, since releasing it never examines the payload.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- An opaque allocation adds no constructor or closure edges. It may join
the roots any number of times if its count is saturated. -/
theorem ArgumentsReady.allocateOpaque {s : State} {roots extra : List Value} {closures : Bool}
    {obj : HeapObject} (ready : ArgumentsReady roots s closures)
    (other : ∀ xs ws bs, obj.payload ≠ .constructor xs ws bs)
    (data : ∀ f arity xs, obj.payload ≠ .closure f arity xs)
    (count : obj.header.references.SingleOrStuck)
    (added : ∀ v ∈ extra, v = .heap s.next ∧ obj.header.references = .stuck) :
    ArgumentsReady (extra ++ roots) (s.allocate obj).1 closures := by
  obtain ⟨release, below, single, fields⟩ := ready
  have noRefs (a : Address) : obj.payload.refsTo a = 0 := by
    cases h : obj.payload <;> first | rfl | exact (other _ _ _ h).elim | exact (data _ _ _ h).elim
  have old {a o} (lookup : (s.allocate obj).1.heap a = some o) :
      (a = s.next ∧ o = obj) ∨ s.heap a = some o := by
    by_cases eq : a = s.next
    · subst a
      rw [State.allocate_lookup] at lookup
      exact .inl ⟨rfl, (Option.some.inj lookup).symm⟩
    exact .inr ((s.allocate_preserves_lookup obj a eq).symm.trans lookup)
  refine ⟨?_, fun a o h => ?_, fun a o h => ?_,
    fields.allocate fun a named => by rw [noRefs] at named; exact (Nat.lt_irrefl _ named).elim⟩
  · intro a reached
    have prior : (a = s.next ∧ obj.header.references = .stuck) ∨ Reaches s roots a := by
      induction reached with
      | root member =>
        rcases List.mem_append.mp member with more | prior
        · exact .inl ⟨Value.heap.inj (added _ more).1, (added _ more).2⟩
        exact .inr (.root prior)
      | field _ lookup held payload member ih =>
        rcases old lookup with ⟨-, rfl⟩ | prior
        · exact (other _ _ _ payload).elim
        exact .inr (.field (ih.resolve_left fun h => (Nat.ne_of_lt (below _ _ prior)) h.1)
          prior held payload member)
      | closureField _ lookup held payload member ih =>
        rcases old lookup with ⟨-, rfl⟩ | prior
        · exact (data _ _ _ payload).elim
        exact .inr (.closureField (ih.resolve_left fun h => (Nat.ne_of_lt (below _ _ prior)) h.1)
          prior held payload member)
      | element _ _ _ held => cases held
    rcases prior with ⟨rfl, stuck⟩ | prior
    · exact ⟨obj, State.allocate_lookup _ _, .inr (.inl stuck)⟩
    obtain ⟨o, lookup, safe⟩ := release a prior
    have ne := Nat.ne_of_lt (below _ _ lookup)
    have absent : Value.heap a ∉ extra := fun h => ne (Value.heap.inj (added _ h).1)
    refine ⟨o, (s.allocate_preserves_lookup obj a ne).trans lookup, ?_⟩
    rwa [State.heapRefs_allocate, noRefs, Nat.add_zero, List.count_append,
      List.count_eq_zero_of_not_mem absent, Nat.zero_add]
  · rcases old h with ⟨rfl, -⟩ | h
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (below _ _ h)
  · rcases old h with ⟨-, rfl⟩ | h
    · exact count
    exact single _ _ h

end CertiLean.Runtime

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Source construction history of the kept arguments. The pointer list tracks
ownership, independently of where the objects are placed in the target. Each
new constructor or closure consumes its fields. An opaque allocation outside
the kept arguments may have a single-threaded count with room for increments. -/
inductive OwnedLayout (closures : Bool) (room : Nat) :
    CertiLean.Runtime.State → List SourceValue → Prop
  | roots {program code w s m vs}
      (built : ClosureRootsReached program code closures w s m vs) :
      OwnedLayout closures room s vs
  | scalar {s vs v} (before : OwnedLayout closures room s vs)
      (scalar : ∀ a, v ≠ CertiLean.Runtime.Value.heap a) :
      OwnedLayout closures room s (v :: vs)
  | sub {s vs ws} (before : OwnedLayout closures room s vs)
      (fewer : ∀ v, ws.count v ≤ vs.count v) :
      OwnedLayout closures room s ws
  | push {s vs extra obj rc} (before : OwnedLayout closures room s vs)
      (object : OpaqueObject obj rc)
      (count : obj.header.references = .stuck ∨
        ∃ n, obj.header.references = .singleThreaded n ∧ n + room < 2 ^ 31)
      (added : ∀ v ∈ extra, v = CertiLean.Runtime.Value.heap s.next ∧ obj.header.references = .stuck) :
      OwnedLayout closures room (s.allocate obj).1 (extra ++ vs)
  | construct {s fields rest info} (before : OwnedLayout closures room s (fields ++ rest)) :
      OwnedLayout closures room (s.allocateConstructor info fields).1 (.heap s.next :: rest)
  | capture {s fixed rest f arity} (before : OwnedLayout closures room s (fixed ++ rest))
      (enabled : closures = true) (fit : fixed.length < 2 ^ 16) :
      OwnedLayout closures room (s.allocateClosure f arity fixed).1 (.heap s.next :: rest)

/-- A new count with room preserves the bound at every address. -/
private theorem fitAllocate {s : CertiLean.Runtime.State} {obj : CertiLean.Runtime.HeapObject}
    {room : Nat} (fits : CountsFit room s) (fresh : obj.header.references.IncrementFits room) :
    CountsFit room (s.allocate obj).1 := by
  intro a o h
  by_cases eq : a = s.next
  · subst a
    rw [CertiLean.Runtime.State.allocate_lookup] at h
    cases h
    exact fresh
  rw [s.allocate_preserves_lookup _ _ eq] at h
  exact fits _ _ h

/-- Root accounting and headroom follow from the same construction, including
when opaque allocations occur between a closure and its captures. -/
theorem OwnedLayout.ready {closures : Bool} {room : Nat} {s : CertiLean.Runtime.State}
    {vs : List SourceValue} (built : OwnedLayout closures room s vs) (small : 1 + room < 2 ^ 31) :
    CertiLean.Runtime.ArgumentsReady vs s closures ∧ CountsFit room s := by
  induction built with
  | roots built => exact ⟨built.argumentsReady, built.entry.countsFit small⟩
  | scalar _ scalar ih =>
    exact ⟨⟨ih.1.1.append_unnamed (extra := [_])
      fun a h => scalar a (List.mem_singleton.mp h).symm, ih.1.2⟩, ih.2⟩
  | sub _ fewer ih => exact ⟨⟨ih.1.1.sub fewer, ih.1.2⟩, ih.2⟩
  | push _ obj count added ih =>
    refine ⟨ih.1.allocateOpaque obj.other obj.data ?_ added, fitAllocate ih.2 ?_⟩
    · exact count.imp id fun ⟨n, eq, _⟩ => ⟨n, eq⟩
    · rcases count with eq | ⟨n, eq, bound⟩
      · rw [eq]; trivial
      rw [eq]
      exact bound
  | construct _ ih => exact ⟨ih.1.allocateConstructor, fitAllocate ih.2 small⟩
  | capture _ enabled fit ih =>
    subst enabled
    exact ⟨ih.1.allocateClosure fit, fitAllocate ih.2 small⟩

/-- The original general call and a call from each counted placement with the
same source state as the construction of the kept roots. The tag, sharing,
typing and execution conditions on the source call are unchanged. -/
def OwnedPlacedRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo) (P : List (Decl .impure))
    (fn : Clight.Function) (decl : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure : SourceValue → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop) : Prop :=
  ModuleEntryClosureOwnedRefinesAt program runtime ids globals P fn decl body code keep tagged
    shared room closures applyClosure ∧
  ∀ arguments state entry result final,
    (∀ v ∈ keptArguments tagged decl.params.toList arguments, ObjectTagDiscriminant state v) →
    CertiLean.Runtime.SharedValues (keptArguments shared decl.params.toList arguments) state →
    ParametersTyped decl.params.toList arguments →
    bindParams (CertiLean.Runtime.model
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      decl.params.toList arguments (Source.Model.enter state) = some entry →
    Exec (CertiLean.Runtime.model
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entry body (.returned result final) →
    OwnedLayout closures room state (keptArguments keep decl.params.toList arguments) →
    ∀ w m targets, CountedPlacement program code w state m →
      w.ArgumentsRelation (nonvoidEntries decl.params.toList arguments) targets →
      ArgumentsCasted program runtime m (fn.parameters.map Prod.snd) targets →
      ∀ caller locals temps continuation temporary,
        ClightCallReturns program runtime ids (fun _ => False) (fun _ => False)
          fn targets caller locals temps continuation temporary m w
          (GeneratedValueType · decl.type) (Source.Model.leave state final) result

/-- Placement supplies the memory relation, counts and closure blocks. The
source history supplies the release invariant and room for increments. -/
theorem ModuleEntryClosureOwnedRefinesAt.placed
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {P : List (Decl .impure)}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure} {code : Name → Value}
    {keep tagged shared : Param .impure → Bool} {room : Nat} {closures : Bool}
    {applyClosure : SourceValue → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    (runs : ModuleEntryClosureOwnedRefinesAt program runtime ids globals P fn decl body code
      keep tagged shared room closures applyClosure) (small : 1 + room < 2 ^ 31) :
    OwnedPlacedRuns program runtime ids globals P fn decl body code keep tagged shared room
      closures applyClosure := by
  refine ⟨runs, ?_⟩
  intro args state entry result final tags sharing typed bound exec built w m targets placed
    related casted caller locals temps continuation temporary
  obtain ⟨ready, fits⟩ := built.ready small
  obtain ⟨relation, counts, blocks⟩ := placed.ready ids
  obtain ⟨v, mem, world, traces, steps, extension, frame, final, -, value, type⟩ :=
    runs args state entry result final ready fits tags sharing typed bound exec
      (fun _ => False) w m targets caller locals temps continuation temporary relation
      ⟨counts, blocks⟩ (fun _ => False.elim) related casted
  exact ⟨v, mem, world, traces, steps, extension, frame, final, value, type⟩

end CertiLean.EndToEnd
