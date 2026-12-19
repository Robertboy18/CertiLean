/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.ReplayLiteral
import CertiLean.EndToEnd.ReplayMark
import CertiLean.EndToEnd.Evaluation
import CertiLean.Simulation.Concrete.Body.OnceCold

/-! # Saturated closure calls in closed replay

Check the callee in the base runtime, as required by the closure application layer.
The replay proves uniqueness of the returned memory along the executed path. This
avoids a global closure condition on every function of the same Clight type. -/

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

private def application? (ef : Clight.ExternalFunction) (vs : List Value) : Option Arity := do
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

/-- Subtract the supplied arguments from the function type’s arity to recover
the number of arguments stored in the closure. -/
private theorem fixedEq {i j n : Nat} {f : Clight.Function}
    (ty : functionType f = calleeFunctionType (i + n))
    (ty' : functionType f = calleeFunctionType (j + n)) : i = j := by
  have h := congrArg (fun t : Clight.CType => match t with
    | .function params _ _ => params.length
    | _ => 0) (ty.symm.trans ty')
  simpa only [calleeFunctionType, List.length_replicate, Nat.add_right_cancel_iff] using h

private structure Ready (p : CheckedProgram) (base : Runtime.Interface) (m : Memory.State) (b : Block) (xs : List Value)
    (rc : UInt32) (n : Nat) (fixed : List Value) (callee : Value) (f : Clight.Function) : Prop where
  fit : n + xs.length ≤ RuntimeHeaderClight.closureMaxArgs
  count : m.load .int32 b 0 = some (.int rc)
  arity : m.load .int16Unsigned b 16 = some (halfwordValue (n + xs.length))
  size : m.load .int16Unsigned b 18 = some (halfwordValue n)
  read : m.load .int64 b 8 = some callee
  loads : closureArgumentLoads m b 0 n = some fixed
  lookup : (clightModel p base).findFunction callee = some (.internal f)
  ty : functionType f = calleeFunctionType (n + xs.length)

/-- The reference count selects exactly one ownership branch. The checked
callee fixes the returned value and memory before the closure is freed or released. -/
private theorem effect {ef m b xs rc n fixed callee f mid v ret final}
    (silent : ∀ t : base.Trace, t = base.emptyTrace)
    (a : Arity) (ext : ef = applyExternal LP64ClightContext.context a)
    (key : application? ef (.pointer b Offset.zero :: xs) = some a)
    (len : xs.length = a.value) (h : Ready p base m b xs rc n fixed callee f)
    (run : Returned (p := p) (base := base) (.calling (.internal f) (fixed ++ xs) .stop mid) (v, ret))
    (before : if rc = 1 then mid = m else FixedIncrements m fixed mid)
    (after : if rc = 1 then ret.mallocFree b = some final else DecRefRuntimeLayer.Release ret b final) :
    Effect (layer p base) ef (.pointer b Offset.zero :: xs) m (v, final) := by
  obtain ⟨fit, count, arity, size, read, loads, lookup, ty⟩ := h
  obtain ⟨ts, path⟩ := run.steps
  refine ⟨⟨base.emptyTrace, ?_⟩, ?_⟩
  · simp only [layer, key]
    by_cases one : rc = 1
    · rw [ite_eq_left one] at before after
      subst mid rc
      exact .exclusive ext rfl len
        ⟨⟨len ▸ a.positive, fit⟩, b, fixed, rfl, count, arity, size, read, loads, rfl⟩
        lookup (by rw [← len]; exact ty) path (fun t _ => silent t) rfl ⟨b, rfl, after⟩
    · rw [ite_eq_right one] at before after
      exact .shared ext rfl len (by rw [← len]; exact fit) count one
        (by rw [← len]; exact arity) size read loads before lookup (by rw [← len]; exact ty)
        path (fun t _ => silent t) rfl after
  · intro t w m' other
    suffices ∀ {trace : base.Trace},
        Call p base ef (.pointer b Offset.zero :: xs) m trace w m' →
          w = v ∧ m' = final from this (trace := t) (by
            simpa only [layer, key] using other)
    clear other t
    intro trace call'
    cases call' with
    | exclusive _ args length call find type steps _ _ free =>
      cases args
      obtain ⟨_, block, captures, eq, count', _, _, read', loads', rfl⟩ := call
      cases eq
      cases count.symm.trans count'
      rw [ite_eq_left rfl] at before after
      subst mid
      cases read.symm.trans read'
      cases lookup.symm.trans find
      rw [← length] at type
      cases fixedEq ty type
      cases loads.symm.trans loads'
      obtain ⟨rfl, rfl⟩ := run.unique steps
      obtain ⟨_, eq, freed⟩ := free
      cases eq
      exact ⟨rfl, Option.some.inj (freed.symm.trans after)⟩
    | shared _ args length _ count' ne _ _ read' loads' inc find type steps _ _ drop =>
      cases args
      cases count.symm.trans count'
      rw [ite_eq_right ne] at before after
      cases read.symm.trans read'
      cases lookup.symm.trans find
      rw [← length] at type
      cases fixedEq ty type
      cases loads.symm.trans loads'
      cases before.functional inc
      obtain ⟨rfl, rfl⟩ := run.unique steps
      exact ⟨rfl, drop.functional after⟩

private def prepare (m : Memory.State) (rc : UInt32) (fixed : List Value) :
    Option { mid // if rc = 1 then mid = m else FixedIncrements m fixed mid } := do
  if one : rc = 1 then return ⟨m, by simp [one]⟩
  else
    let ⟨mid, inc⟩ ← retain m fixed
    return ⟨mid, by simpa only [one, ↓reduceIte] using inc⟩

private def finish (fuel : Nat) (m : Memory.State) (b : Block) (rc : UInt32) :
    Option { final // if rc = 1 then m.mallocFree b = some final else
      DecRefRuntimeLayer.Release m b final } := do
  if one : rc = 1 then
    let ⟨final, freed⟩ ← (m.mallocFree b).attach
    return ⟨final, by simpa only [one, ↓reduceIte] using freed⟩
  else
    let ⟨final, drop⟩ ← release fuel m b
    return ⟨final, by simpa only [one, ↓reduceIte] using drop⟩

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
      let ⟨.int k, size⟩ ← (m.load .int16Unsigned b 18).attach | none
      let n := k.toNat
      if h : o = Offset.zero ∧ ef = applyExternal LP64ClightContext.context a ∧
          xs.length = a.value ∧ n + xs.length ≤ RuntimeHeaderClight.closureMaxArgs ∧
          m.load .int16Unsigned b 16 = some (halfwordValue (n + xs.length)) ∧
          Value.int k = halfwordValue n then
        let ⟨callee, read⟩ ← (m.load .int64 b 8).attach
        let ⟨fixed, loads⟩ ← (closureArgumentLoads m b 0 n).attach
        let ⟨.internal f, find⟩ ← ((clightModel p (tier p nLayers)).findFunction callee).attach | none
        if ty : typeBeq (functionType f) (calleeFunctionType (n + xs.length)) then
          let ⟨mid, inc⟩ ← prepare m rc fixed
          let ⟨(v, ret), run⟩ ← execute (p := p) handler fuel
            (.calling (.internal f) (fixed ++ xs) .stop mid)
          let ⟨final, drop⟩ ← finish fuel ret b rc
          return ⟨(v, final), by
            obtain ⟨rfl, ext, len, fit, arity, eq⟩ := h
            subst vs
            exact effect (silentTier p nLayers) a ext key len
              ⟨fit, count, arity, by rw [size, eq], read, loads, find, eq_of_typeBeq ty⟩
              run inc drop⟩
        else none
      else none
    | _ => none

private def handlers (p : CheckedProgram) (fuel : Nat) : (n : Nat) → Handler (tier p n)
  | 0 => literals p fuel
  | n+1 => applyLayer p fuel n (handlers p fuel n)

private def onceExternal :=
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

def applicationRuntime (p : CheckedProgram) := onceTier p 8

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

end CertiLean.EndToEnd.Replay
