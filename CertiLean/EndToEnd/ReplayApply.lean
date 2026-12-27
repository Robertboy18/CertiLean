/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation
public import CertiLean.EndToEnd.ReplayFrames
public import CertiLean.EndToEnd.ReplayLiteral
public import CertiLean.EndToEnd.ReplayMark
public import CertiLean.Simulation.Concrete.Body.Once.Cold

import all CertiLean.EndToEnd.ReplayLiteral

/-! # Saturated closure calls in closed replay

Check the callee in the base runtime, as required by the closure application layer.
The replay proves uniqueness of the returned memory along the executed path. This
avoids a global closure condition on every function of the same Clight type. -/

public section

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Source.Claim

variable {p : CheckedProgram}

variable {base : Runtime.Interface}
local notation "M" => clightModel p base
local notation "Path" => Steps M (Laws.Clight1FunctionEntry p base)

private structure Returned (q : State M) (out : Value × Memory.State) : Prop where
  steps : ∃ ts, Path q ts (.returning out.1 .stop out.2)
  unique : ∀ {ts v m}, Path q ts (.returning v .stop m) → v = out.1 ∧ m = out.2

/-- A return at `stop` has no successor, so its only completed path has length zero. -/
private theorem finished (v : Value) (m : Memory.State) :
    Returned (p := p) (base := base) (.returning v .stop m) (v, m) := by
  refine ⟨⟨[], .refl _⟩, ?_⟩
  intro ts w m' steps
  cases steps with
  | refl => exact ⟨rfl, rfl⟩
  | cons step => exact absurd step Step.not_returning_stop

/-- Prepend one checked step. Every competing path must take the same first step
before the uniqueness argument for the remaining path applies. -/
private theorem advance {q q' : State M} {out} (step : Next q q') (rest : Returned q' out) :
    Returned q out := by
  obtain ⟨t, h⟩ := step.step
  obtain ⟨ts, tail⟩ := rest.steps
  refine ⟨⟨_, .cons h tail⟩, ?_⟩
  intro _ _ _ steps
  cases steps with
  | refl => exact absurd h Step.not_returning_stop
  | cons other run => cases step.unique other; exact rest.unique run

/-- Spend one round at a time, just as in rounds. Skipping administrative
transitions preserves both existence and uniqueness of the completed path. -/
private def execute (handler : Handler base) : Nat → (q : State M) →
    Option { out // Returned q out }
  | _, .returning v .stop m => some ⟨(v, m), finished v m⟩
  | 0, _ => none
  | n+1, q => do
    let ⟨q', h⟩ ← next handler (expose q)
    let ⟨out, rest⟩ ← execute handler n q'
    return ⟨out, of_expose (P := fun s => Returned s out) advance (advance h rest)⟩

private def retain (m : Memory.State) : (xs : List Value) →
    Option { m' // FixedIncrements m xs m' }
  | [] => some ⟨m, .nil⟩
  | .long w :: xs => do
    if odd : w % 2 = 1 then
      let ⟨m', rest⟩ ← retain m xs
      return ⟨m', .scalar odd rest⟩
    else none
  | .pointer b o :: xs => do
    if z : o = Offset.zero then
      let ⟨mid, inc⟩ ← increment m b 1
      let ⟨m', rest⟩ ← retain mid xs
      return ⟨m', by subst o; exact .object inc rest⟩
    else none
  | _ => none

private abbrev Arity := ClosureApplicationHeaderClight.FixedArity

/-- Return the fixed arity if the argument count and the closure entry point agree. -/
def application? (ef : Clight.ExternalFunction) (vs : List Value) :
    Option ClosureApplicationHeaderClight.FixedArity := do
  let n := vs.length - 1
  if h : 0 < n ∧ n ≤ RuntimeHeaderClight.closureMaxArgs then
    let a : Arity := ⟨n, h.1, h.2⟩
    if ef = applyExternal LP64ClightContext.context a then some a else none
  else none

private def layer (p : CheckedProgram) (base : Runtime.Interface) : Runtime.Interface where
  Trace := base.Trace
  emptyTrace := base.emptyTrace
  externalCall ef vs m t v m' := match application? ef vs with
    | some _ => Call p base ef vs m t v m'
    | none => base.externalCall ef vs m t v m'

private structure Ready (p : CheckedProgram) (base : Runtime.Interface) (m : Memory.State) (b : Block) (xs : List Value)
    (rc : UInt32) (n : Nat) (fixed : List Value) (callee : Value) (f : Clight.Function) : Prop where
  fit : n + xs.length ≤ RuntimeHeaderClight.closureMaxArgs
  count : m.load .int32 b 0 = some (.int rc)
  tag : ClosureTagRead m b
  arity : m.load .int16Unsigned b 16 = some (halfwordValue (n + xs.length))
  size : m.load .int16Unsigned b 18 = some (halfwordValue n)
  read : m.load .int64 b 8 = some callee
  loads : closureArgumentLoads m b 0 n = some fixed
  lookup : (clightModel p base).findFunction callee = some (.internal f)
  ty : functionType f = calleeFunctionType (n + xs.length)

/-- What `lean_apply_n` does to a closure of count `rc` before the call: it frees the block at the
count 1, and otherwise increments the fixed arguments and releases the closure. -/
private def Prepared (m : Memory.State) (b : Block) (rc : UInt32) (fixed : List Value)
    (mid : Memory.State) : Prop :=
  if rc = 1 then m.mallocFree b = some mid else
    ∃ more, FixedIncrements m fixed more ∧ DecRefRuntimeLayer.Release more b mid

/-- The reference count selects exactly one ownership branch. The closure is freed or released
before the call, and the checked callee fixes the returned value and memory. -/
private theorem effect {ef m b xs rc n fixed callee f mid v final}
    (silent : ∀ t : base.Trace, t = base.emptyTrace)
    (a : Arity) (ext : ef = applyExternal LP64ClightContext.context a)
    (key : application? ef (.pointer b Offset.zero :: xs) = some a)
    (len : xs.length = a.value) (h : Ready p base m b xs rc n fixed callee f)
    (run : Returned (p := p) (base := base) (.calling (.internal f) (fixed ++ xs) .stop mid)
      (v, final))
    (before : Prepared m b rc fixed mid) :
    Effect (layer p base) ef (.pointer b Offset.zero :: xs) m (v, final) := by
  obtain ⟨fit, count, tag, arity, size, read, loads, lookup, ty⟩ := h
  obtain ⟨ts, path⟩ := run.steps
  refine ⟨⟨base.emptyTrace, ?_⟩, ?_⟩
  · simp only [layer, key]
    by_cases one : rc = 1
    · unfold Prepared at before
      rw [ite_eq_left one] at before
      subst rc
      exact .exclusive ext rfl len
        ⟨⟨len ▸ a.positive, fit⟩, b, fixed, rfl, count, tag, arity, size, read, loads, rfl⟩
        ⟨b, rfl, before⟩ lookup (by rw [← len]; exact ty) path (fun t _ => silent t) rfl
    · unfold Prepared at before
      rw [ite_eq_right one] at before
      obtain ⟨more, inc, drop⟩ := before
      exact .shared ext rfl len (by rw [← len]; exact fit) count one tag
        (by rw [← len]; exact arity) size read loads inc drop lookup
        (by rw [← len]; exact ty) path (fun t _ => silent t) rfl
  · intro t w m' other
    suffices ∀ {trace : base.Trace},
        Call p base ef (.pointer b Offset.zero :: xs) m trace w m' →
          w = v ∧ m' = final from this (trace := t) (by
            simpa only [layer, key] using other)
    clear other t
    intro trace call'
    cases call' with
    | exclusive _ args length call free find type steps _ _ =>
      cases args
      obtain ⟨_, block, captures, eq, count', _, _, _, read', loads', rfl⟩ := call
      cases eq
      cases count.symm.trans count'
      unfold Prepared at before
      rw [ite_eq_left rfl] at before
      obtain ⟨_, eq, freed⟩ := free
      cases eq
      cases before.symm.trans freed
      cases read.symm.trans read'
      cases lookup.symm.trans find
      rw [← length] at type
      cases fixedCount_eq_of_calleeType ty type
      cases loads.symm.trans loads'
      exact run.unique steps
    | shared _ args length _ count' ne _ _ _ read' loads' inc drop find type steps _ _ =>
      cases args
      cases count.symm.trans count'
      unfold Prepared at before
      rw [ite_eq_right ne] at before
      obtain ⟨_, inc', drop'⟩ := before
      cases read.symm.trans read'
      cases lookup.symm.trans find
      rw [← length] at type
      cases fixedCount_eq_of_calleeType ty type
      cases loads.symm.trans loads'
      cases inc'.functional inc
      cases drop'.functional drop
      exact run.unique steps

private def prepare (fuel : Nat) (m : Memory.State) (b : Block) (rc : UInt32)
    (fixed : List Value) : Option { mid // Prepared m b rc fixed mid } := do
  if one : rc = 1 then
    let ⟨mid, freed⟩ ← (m.mallocFree b).attach
    return ⟨mid, by simpa only [Prepared, one, ↓reduceIte] using freed⟩
  else
    let ⟨more, inc⟩ ← retain m fixed
    let ⟨mid, drop⟩ ← release fuel more b
    return ⟨mid, by simpa only [Prepared, one, ↓reduceIte] using ⟨more, inc, drop⟩⟩

/-- Each nested application evaluates its callee in the preceding runtime, down to
literal and heap operations. The bound limits the nesting of external applications. -/
private def tier (p : CheckedProgram) : Nat → Runtime.Interface
  | 0 => literalRuntime p
  | n+1 => layer p (tier p n)

/-- Each closure layer inherits the trace type and empty trace of its base. -/
private theorem silentTier (p : CheckedProgram) (n : Nat) :
    ∀ t : (tier p n).Trace, t = (tier p n).emptyTrace := by
  induction n with
  | zero => intro t; rfl
  | succ n ih => exact ih

/-- An ordinary external has exactly the same behavior at every closure depth.
Check its signature once and lift the resulting effect through all layers. -/
private theorem ordinary {ef vs m out} (key : application? ef vs = none)
    (call : Effect (literalRuntime p) ef vs m out) (n : Nat) :
    Effect (tier p n) ef vs m out := by
  induction n with
  | zero => exact call
  | succ n ih =>
    change Effect (layer p (tier p n)) ef vs m out
    refine ⟨?_, ?_⟩
    · obtain ⟨t, h⟩ := ih.call
      exact ⟨t, by simpa only [layer, key] using h⟩
    · intro t v m' h
      exact ih.unique (t := t) (by simpa only [layer, key] using h)

/-- Ordinary tagged calls retain the dispatcher semantics at each application depth. -/
private theorem scalarTier (p : CheckedProgram) (n : Nat) : Stack.ScalarTest (tier p n) := by
  constructor
  · intro w m m' t v odd h
    have claim : (dispatcher p).externalCall AdaptedHeader.isScalar [.long w] m () (.int 1) m :=
      externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inl (.tagged odd)))))
    have effect : Effect (literalRuntime p) AdaptedHeader.isScalar [.long w] m (.int 1, m) :=
      ⟨⟨(), claim⟩, fun other => (externalsFunctional_dispatcher_payloadRelease p p
        (.inl (.inr (.inr (.inr (.inl rfl))))) other claim).2⟩
    exact ((ordinary rfl effect n).unique h).2.symm
  · intro w m m' t v odd h
    have claim : (dispatcher p).externalCall Stack.decExternal [.long w] m () .undefined m :=
      externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr (.taggedDec odd))))))
    have effect : Effect (literalRuntime p) Stack.decExternal [.long w] m (.undefined, m) :=
      ⟨⟨(), claim⟩, fun other => (externalsFunctional_dispatcher_payloadRelease p p
        (.inr (.inl rfl)) other claim).2⟩
    exact ((ordinary rfl effect n).unique h).2.symm

/-- Reuse proven caller rows inside a closure without changing the charge of one
round per exposed statement. The returned path still uses the original model. -/
private def executeClosure (ops : Stack.ScalarTest base) (handler : Handler base) :
    Nat → (q : State M) → Stack.Frames q.memory → Option { out // Returned q out }
  | _, .returning v .stop m, _ => some ⟨(v, m), finished v m⟩
  | 0, _, _ => none
  | n+1, q, frames => do
    let ⟨q', h⟩ ← next handler (expose q)
    let cursor := Stack.reuse ops q frames q' h
    let ⟨out, rest⟩ ← executeClosure ops handler n cursor.state cursor.frames
    return ⟨out, of_expose (P := fun s => Returned s out) advance
      (advance h (cursor.exactState ▸ rest))⟩

private def applyLayer (p : CheckedProgram) (fuel nLayers : Nat)
    (handler : Handler (tier p nLayers)) : Handler (tier p (nLayers+1)) :=
  fun ef vs m => do
  match key : application? ef vs with
  | none =>
    let ⟨out, call⟩ ← literals p fuel ef vs m
    return ⟨out, ordinary key call (nLayers+1)⟩
  | some a =>
    match args : vs with
    | .pointer b o :: xs =>
      let ⟨.int rc, count⟩ ← (m.load .int32 b 0).attach | none
      let ⟨.int carrier, header⟩ ← (m.load .int32 b 4).attach | none
      let ⟨.int k, size⟩ ← (m.load .int16Unsigned b 18).attach | none
      let n := k.toNat
      if h : o = Offset.zero ∧ ef = applyExternal LP64ClightContext.context a ∧
          xs.length = a.value ∧ n + xs.length ≤ RuntimeHeaderClight.closureMaxArgs ∧
          Memory.extractBitfield .i32 .unsigned 24 8 carrier = UInt32.ofNat closureTag ∧
          m.load .int16Unsigned b 16 = some (halfwordValue (n + xs.length)) ∧
          Value.int k = halfwordValue n then
        let ⟨callee, read⟩ ← (m.load .int64 b 8).attach
        let ⟨fixed, loads⟩ ← (closureArgumentLoads m b 0 n).attach
        let ⟨.internal f, find⟩ ← ((clightModel p (tier p nLayers)).findFunction callee).attach | none
        if ty : typeBeq (functionType f) (calleeFunctionType (n + xs.length)) then
          let ⟨mid, before⟩ ← prepare fuel m b rc fixed
          let ⟨(v, final), run⟩ ← executeClosure (p := p) (scalarTier p nLayers) handler fuel
            (.calling (.internal f) (fixed ++ xs) .stop mid) .empty
          return ⟨(v, final), by
            obtain ⟨rfl, ext, len, fit, tag, arity, eq⟩ := h
            subst vs
            exact effect (silentTier p nLayers) a ext key len
              ⟨fit, count, ⟨carrier, header, tag⟩, arity, by rw [size, eq], read, loads, find,
                eq_of_typeBeq ty⟩
              run before⟩
        else none
      else none
    | _ => none

private def handlers (p : CheckedProgram) (fuel : Nat) : (n : Nat) → Handler (tier p n)
  | 0 => literals p fuel
  | n+1 => applyLayer p fuel n (handlers p fuel n)

/-- The external signature of the object initializer. -/
def onceExternal : Clight.ExternalFunction :=
  let spec := RuntimeHeaderClight.onceColdSpec LP64ClightContext.context
  ToClight.externalFunction LP64ClightContext.context spec.name
    (ToClight.externalSignature spec.arguments spec.result Clight.defaultCallingConvention)

/-- A call of the initializer at the stop continuation in the preceding layer. -/
private def initializeAt (p : CheckedProgram) (base : Runtime.Interface)
    (init : Value) (m m' : Memory.State) (v : Value) : Prop :=
  ∃ f ts, (clightModel p base).findFunction init = some (.internal f) ∧
    Steps (clightModel p base) (Laws.Clight1FunctionEntry p base)
      (.calling (.internal f) [] .stop m) ts (.returning v .stop m')

/-- No scalar initializer has the name of the object initializer. -/
private theorem notScalar {name chunk} (path : (name, chunk) ∈ scalarColdPaths)
    (named : RuntimeRefinement.NamedExternal LP64ClightContext.context name onceExternal) :
    False := by
  obtain ⟨kind, eq⟩ := List.mem_map.mp path |>.imp fun _ h => h.2
  cases eq
  obtain ⟨sig, eq⟩ := named
  have ne : kind.onceColdName ≠ "lean_obj_once_cold" := by cases kind <;> decide
  apply ne
  cases kind <;> exact (Clight.ExternalFunction.external.inj eq).1.symm

private def onceLayer (p : CheckedProgram) (base : Runtime.Interface) : Runtime.Interface where
  Trace := base.Trace
  emptyTrace := base.emptyTrace
  externalCall ef vs m t v m' := if ef = onceExternal then
    OnceColdRuntimeLayer.Call base p.input (initializeAt p base) ef vs m t v m'
    else base.externalCall ef vs m t v m'

/-- The locked cell reads zero, ruling out a warm call. The initializer’s
unique return fixes the value published before the cell is unlocked. -/
private theorem coldEffectAfterMark {slot cell init m locked initialized stored marked published final v result f}
    (unlocked : OnceCellUnlocked m cell)
    (lock : m.store .int32 cell 4 (.int 1) = some locked)
    (zero : locked.load .int32 cell 0 = some (.int 0))
    (lookup : (clightModel p base).findFunction init = some (.internal f))
    (run : Returned (p := p) (base := base) (.calling (.internal f) [] .stop locked) (v, initialized))
    (write : initialized.store .int64 slot 0 v = some stored)
    (mark : MarkPersistentMemoryRun p.input [v] stored [] marked)
    (publish : marked.store .int32 cell 0 (.int 1) = some published)
    (unlock : published.store .int32 cell 4 (.int 0) = some final)
    (read : final.load .int64 slot 0 = some result) :
    Effect (onceLayer p base) onceExternal
      [.pointer slot Offset.zero, .pointer cell Offset.zero, init] m (result, final) := by
  refine ⟨⟨base.emptyTrace, ?_⟩, ?_⟩
  · simp only [onceLayer, ite_true]
    obtain ⟨ts, steps⟩ := run.steps
    exact .cold ⟨_, rfl⟩ unlocked lock zero ⟨f, ts, lookup, steps⟩ write mark publish unlock read
  · intro t w out h
    suffices ∀ {tr : base.Trace}, OnceColdRuntimeLayer.Call base p.input (initializeAt p base)
        onceExternal [.pointer slot Offset.zero, .pointer cell Offset.zero, init] m tr w out →
        w = result ∧ out = final from this (tr := t) (by simpa only [onceLayer, ite_true] using h)
    clear h t
    intro tr call
    cases call with
    | scalarCold path named | scalarWarm path named => exact (notScalar path named).elim
    | warm _ _ lock' one => cases lock.symm.trans lock'; cases zero.symm.trans one
    | cold _ _ lock' _ init' write' mark' pub' unlock' read' =>
      cases lock.symm.trans lock'
      obtain ⟨_, _, found, steps⟩ := init'
      cases lookup.symm.trans found
      obtain ⟨rfl, rfl⟩ := run.unique steps
      cases write.symm.trans write'
      cases mark.deterministic mark'
      cases publish.symm.trans pub'
      cases unlock.symm.trans unlock'
      exact ⟨Option.some.inj (read'.symm.trans read), rfl⟩

/-- The locked cell reads zero, ruling out a warm call. The initializer’s
unique return fixes the value published before the cell is unlocked. -/
private theorem coldEffect {slot cell init m locked initialized stored published final v result f}
    (unlocked : OnceCellUnlocked m cell)
    (lock : m.store .int32 cell 4 (.int 1) = some locked)
    (zero : locked.load .int32 cell 0 = some (.int 0))
    (lookup : (clightModel p base).findFunction init = some (.internal f))
    (run : Returned (p := p) (base := base) (.calling (.internal f) [] .stop locked) (v, initialized))
    (write : initialized.store .int64 slot 0 v = some stored)
    (mark : MarkPersistentMemoryRun p.input [v] stored [] stored)
    (publish : stored.store .int32 cell 0 (.int 1) = some published)
    (unlock : published.store .int32 cell 4 (.int 0) = some final)
    (read : final.load .int64 slot 0 = some result) :
    Effect (onceLayer p base) onceExternal
      [.pointer slot Offset.zero, .pointer cell Offset.zero, init] m (result, final) := by
  exact coldEffectAfterMark unlocked lock zero lookup run write mark publish unlock read

/-- A second reader can acquire the lock after another reader has published.
State one rules out a second initialization. The slot is read after unlocking. -/
private theorem warmEffect {slot cell init m locked final result}
    (unlocked : OnceCellUnlocked m cell)
    (lock : m.store .int32 cell 4 (.int 1) = some locked)
    (one : locked.load .int32 cell 0 = some (.int 1))
    (unlock : locked.store .int32 cell 4 (.int 0) = some final)
    (read : final.load .int64 slot 0 = some result) :
    Effect (onceLayer p base) onceExternal
      [.pointer slot Offset.zero, .pointer cell Offset.zero, init] m (result, final) := by
  refine ⟨⟨base.emptyTrace, ?_⟩, ?_⟩
  · simp only [onceLayer, ite_true]
    exact .warm ⟨_, rfl⟩ unlocked lock one unlock read
  · intro t w out h
    suffices ∀ {tr : base.Trace}, OnceColdRuntimeLayer.Call base p.input (initializeAt p base)
        onceExternal [.pointer slot Offset.zero, .pointer cell Offset.zero, init] m tr w out →
        w = result ∧ out = final from this (tr := t) (by simpa only [onceLayer, ite_true] using h)
    clear h t
    intro tr call
    cases call with
    | scalarCold path named | scalarWarm path named => exact (notScalar path named).elim
    | cold _ _ lock' zero => cases lock.symm.trans lock'; cases one.symm.trans zero
    | warm _ _ lock' _ unlock' read' =>
      cases lock.symm.trans lock'
      cases unlock.symm.trans unlock'
      exact ⟨Option.some.inj (read'.symm.trans read), rfl⟩

/-- A tagged scalar or an already persistent object requires no change to its count. -/
private def markLeaf (p : CheckedProgram) (m : Memory.State) (v : Value) :
    Option (PLift (MarkPersistentMemoryRun p.input [v] m [] m)) := do
  match h : v with
  | .long w =>
    if odd : w.toNat % 2 = 1 then
      return ⟨by rw [h]; exact .tail (.scalar odd) (.refl _ _)⟩
    else none
  | .pointer b o =>
    if ok : o = Offset.zero ∧ m.load .int32 b 0 = some (.int 0) then
      return ⟨by rw [h, ok.1]; exact .tail (.persistent ok.2) (.refl _ _)⟩
    else none
  | _ => none

private def onceHandler (p : CheckedProgram) (fuel : Nat) (handler : Handler base) :
    Handler (onceLayer p base) := fun ef vs m => do
  if ext : ef = onceExternal then
    match args : vs with
    | [.pointer slot s, .pointer cell c, init] =>
      if ok : s = Offset.zero ∧ c = Offset.zero ∧ m.load .int32 cell 4 = some (.int 0) ∧
          m.validAccess .int32 cell 4 .writable = true then
        let ⟨locked, lock⟩ ← (m.store .int32 cell 4 (.int 1)).attach
        if zero : locked.load .int32 cell 0 = some (.int 0) then
          let ⟨.internal f, found⟩ ← ((clightModel p base).findFunction init).attach | none
          let ⟨(v, initialized), run⟩ ← execute (p := p) handler fuel
            (.calling (.internal f) [] .stop locked)
          let ⟨stored, write⟩ ← (initialized.store .int64 slot 0 v).attach
          let ⟨marked, mark⟩ ← markWorklist p.input fuel stored [v]
          let ⟨published, pub⟩ ← (marked.store .int32 cell 0 (.int 1)).attach
          let ⟨final, unlock⟩ ← (published.store .int32 cell 4 (.int 0)).attach
          let ⟨result, read⟩ ← (final.load .int64 slot 0).attach
          return ⟨(result, final), by
            rw [ext, args, ok.1, ok.2.1]
            exact coldEffectAfterMark ok.2.2 lock zero found run write mark pub unlock read⟩
        else if one : locked.load .int32 cell 0 = some (.int 1) then
          let ⟨final, unlock⟩ ← (locked.store .int32 cell 4 (.int 0)).attach
          let ⟨result, read⟩ ← (final.load .int64 slot 0).attach
          return ⟨(result, final), by
            rw [ext, args, ok.1, ok.2.1]
            exact warmEffect ok.2.2 lock one unlock read⟩
        else none
      else none
    | _ => none
  else
    let ⟨out, call⟩ ← handler ef vs m
    return ⟨out, by
      refine ⟨?_, ?_⟩
      · obtain ⟨t, h⟩ := call.call
        exact ⟨t, by simpa only [onceLayer, ext, ↓reduceIte] using h⟩
      · intro t v m' h
        exact call.unique (t := t) (by simpa only [onceLayer, ext, ↓reduceIte] using h)⟩

/-- An initializer may read another cell. Each such call checks the initializer
in the preceding runtime, with literal operations and closure calls at the base. -/
private def onceTier (p : CheckedProgram) : Nat → Runtime.Interface
  | 0 => tier p 8
  | n + 1 => onceLayer p (onceTier p n)

/-- Ordinary calls skip all the once layers. The proof lifts their effect without
asking the kernel to dispatch the same request at each depth. -/
private theorem notOnce {ef vs m out} (other : ef ≠ onceExternal)
    (effect : Effect (tier p 8) ef vs m out) (n : Nat) :
    Effect (onceTier p n) ef vs m out := by
  induction n with
  | zero => exact effect
  | succ n ih =>
    change Effect (onceLayer p (onceTier p n)) ef vs m out
    refine ⟨?_, ?_⟩
    · obtain ⟨t, h⟩ := ih.call
      exact ⟨t, by simpa only [onceLayer, other, ↓reduceIte] using h⟩
    · intro t v m' h
      exact ih.unique (t := t) (by simpa only [onceLayer, other, ↓reduceIte] using h)

private def onceHandlers (p : CheckedProgram) (fuel : Nat) : (n : Nat) → Handler (onceTier p n)
  | 0 => handlers p fuel 8
  | n + 1 => fun ef vs m => do
    if other : ef = onceExternal then
      onceHandler p fuel (onceHandlers p fuel n) ef vs m
    else
      let ⟨out, effect⟩ ← handlers p fuel 8 ef vs m
      return ⟨out, notOnce other effect (n+1)⟩

/--
The runtime of closed replay with closures and object initializers: eight
`lean_obj_once_cold` layers, each running the initializer in the layer below when the cell is not
yet initialized and otherwise reading the slot, over eight layers of the fixed-arity closure
calls `lean_apply_1` to `lean_apply_16`, each running the callee in the layer below, over
`literalRuntime p`. Initializer and closure calls nest at most eight deep each.
-/
def applicationRuntime (p : CheckedProgram) : Runtime.Interface := onceTier p 8

/-- Initializer layers forward the two tagged operations unchanged, so the
same frame optimizations apply at the root and inside closure replay. -/
theorem applicationScalarTest (p : CheckedProgram) :
    Stack.ScalarTest (applicationRuntime p) := by
  constructor
  · intro w m m' t v odd h
    exact (scalarTier p 8).read odd h
  · intro w m m' t v odd h
    exact (scalarTier p 8).drop odd h

/--
The handler of `applicationRuntime p`: a `lean_obj_once_cold` call runs the initializer when its
cell is not yet initialized (and otherwise reads the slot), a call of `lean_apply_1` to
`lean_apply_16` runs the callee, each for at most `fuel` rounds, and every other call is answered
by `literals p fuel`.
-/
def applications (p : CheckedProgram) (fuel : Nat) : Handler (applicationRuntime p) :=
  onceHandlers p fuel 8

/-- Replay the direct object initializers other than the root. Linking adds imported
dependencies after the root, so prepare their slots too before calling the root.
This specifies the start memory for a standalone call, not execution of the module guard.
Only a tagged result or a value already marked persistent may be installed. Import calls
and module guards are outside this claim. The resulting memory occurs in both theorems. -/
def localStart (p : CheckedProgram) (e : Evaluation) (id : Clight.Ident) (fuel : Nat) :
    Option Memory.State := do
  let mut m ← Global.initialMemory p.input
  let mut found := false
  let mut changed := false
  for section' in e.sections.initialization.sections do
    for stmt in section'.statements do
      if let .assign (.global slot ty) (.call (.global init _) [] _) := stmt then
        let key := LP64ClightContext.sourceIdentifier init
        if key = id then
          found := true
          continue
        let .pointer .leanObject := ty | none
        let some block := (Global.ofProgram p.input).findSymbol
          (LP64ClightContext.sourceIdentifier slot) | none
        let f ← entry? p key
        guard f.parameters.isEmpty
        let ⟨(v, out), _⟩ ← execute (p := p) (applications p fuel) fuel
          (.calling (.internal f) [] .stop m)
        m ← out.store .int64 block 0 v
        let _ ← markLeaf p m v
        changed := true
  guard (found && changed)
  return m

/-- The application and initialization layers forward ordinary calls directly
to literal replay, keeping the same memory and runtime budget. -/
theorem applications_of_literals {p : CheckedProgram} {fuel ef vs m}
    (ordinary : application? ef vs = none) (notOnce : ef ≠ onceExternal)
    (ok : (literals p fuel ef vs m).isSome = true) :
    (applications p fuel ef vs m).isSome = true := by
  obtain ⟨out, found⟩ := Option.isSome_iff_exists.mp ok
  rw [applications, onceHandlers]
  dsimp only
  erw [dite_eq_right notOnce]
  rw [handlers, applyLayer]
  dsimp only
  split <;> rename_i eq <;> rw [ordinary] at eq <;> cases eq
  rw [found]
  rfl

/-- An external delegated to literal replay for every possible argument list.
Check the finite family of fixed-arity closure entry points once per signature. -/
def ordinarySignature (ef : Clight.ExternalFunction) : Bool :=
  decide (ef ≠ onceExternal) &&
    (List.range (RuntimeHeaderClight.closureMaxArgs + 1)).all fun n =>
      if h : 0 < n ∧ n ≤ RuntimeHeaderClight.closureMaxArgs then
        decide (ef ≠ applyExternal LP64ClightContext.context ⟨n, h.1, h.2⟩)
      else true

/-- Removing the initializer and closure layers preserves an ordinary call.
Completeness at the base therefore suffices for the cached replay handler. -/
theorem applications_complete_of_ordinary {ef vs m t v m'}
    (ok : ordinarySignature ef = true)
    (baseCheck : ∀ tr, (literalRuntime p).externalCall ef vs m tr v m' →
      ∃ bound, ∀ n ≥ bound, (literals p n ef vs m).isSome = true)
    (call : (applicationRuntime p).externalCall ef vs m t v m') :
    ∃ bound, ∀ n ≥ bound, (applications p n ef vs m).isSome = true := by
  obtain ⟨other, all⟩ := Bool.and_eq_true_iff.mp ok
  have notInit : ef ≠ onceExternal := of_decide_eq_true other
  have key : application? ef vs = none := by
    unfold application?
    dsimp only
    split
    · rename_i h
      have test := List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.lt_succ_of_le h.2))
      rw [dite_eq_left h] at test
      rw [ite_eq_right (of_decide_eq_true test)]
    · rfl
  have init : ∀ n, ∀ tr, (onceTier p n).externalCall ef vs m tr v m' →
      ∃ tr, (tier p 8).externalCall ef vs m tr v m' := by
    intro n
    induction n with
    | zero => exact fun tr h => ⟨tr, h⟩
    | succ n ih =>
      intro tr h
      exact ih tr (by simpa only [onceTier, onceLayer, notInit, ↓reduceIte] using h)
  have app : ∀ n, ∀ tr, (tier p n).externalCall ef vs m tr v m' →
      ∃ tr, (literalRuntime p).externalCall ef vs m tr v m' := by
    intro n
    induction n with
    | zero => exact fun tr h => ⟨tr, h⟩
    | succ n ih =>
      intro tr h
      exact ih tr (by simpa only [tier, layer, key] using h)
  obtain ⟨tr, step⟩ := init 8 t call
  obtain ⟨tr, step⟩ := app 8 tr step
  obtain ⟨bound, check⟩ := baseCheck tr step
  exact ⟨bound, fun n large => applications_of_literals key notInit (check n large)⟩

end CertiLean.EndToEnd.Replay
