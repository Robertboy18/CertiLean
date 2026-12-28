/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.ThunkRun

/-!
# A caller allocating its own unit thunk

Only the actual pattern of an erased capture, the call on the original
millisecond argument and the return of that call passes the source check.
Its source run allocates the closure, then releases it in the exclusive
application. The fresh address remains spent in the final state.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Thunk

open CertiLean.Runtime (State)

variable {input : Closing.Input}

/-- The caller uses the checked unit thunk for all closure applications
and retains the ordinary runtime tables. -/
noncomputable def primitivesAt (value : Name → SourceValue) (file : CheckedTable.File input)
    (callback : Name) (gives : Source.Model.ForeignAnswers) :=
  let apply := MatchedApplyClosure (calls callback)
  (file.source (table apply) value apply gives).closeCallsAt
    file.globals file.declarations

/-- The default has no effect when the file has no stored values. -/
noncomputable def primitives (file : CheckedTable.File input) (callback : Name)
    (gives : Source.Model.ForeignAnswers) :=
  primitivesAt (fun _ => .tagged 0) file callback gives

/-- An actual typed terminating source run on every millisecond value and
every object argument supplied at the erased world position. -/
def SleepReturnsAt (value : Name → SourceValue) (file : CheckedTable.File input)
    (member : Closing.Input) (callback : Name) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (ms : UInt32) (world : SourceValue), world.IsObject →
    ∀ s : State, ∃ entry final,
      let rt := CertiLean.Runtime.model (primitivesAt value file callback gives)
      let args : List SourceValue := [.scalar (.uint32 ms), world]
      member.function.parameters.map Prod.snd = [RuntimeHeaderClight.uint32Type] ∧
        nonvoidEntries member.declaration.params.toList args = [.scalar (.uint32 ms)] ∧
        ParametersTyped member.declaration.params.toList args ∧
        bindParams rt member.declaration.params.toList args (Source.Model.enter s) = some entry ∧
        Exec rt .empty entry member.code (.returned (.tagged 0) final) ∧
        final.next = s.next + 1 ∧ final.heap s.next = none

/-- Specialize the caller to an empty static table. -/
def SleepReturns (file : CheckedTable.File input) (member : Closing.Input) (callback : Name) : Prop :=
  SleepReturnsAt (fun _ => .tagged 0) file member callback

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- Both writes before the call leave the millisecond argument intact. -/
def distinct (ms world fn : FVarId) :=
  !(ms.name == world.name) && !(ms.name == fn.name)

/-- The fresh closure is exclusive, with the actual erased fixed argument.
The debug call consumes it before invoking its function on boxed unit. -/
private theorem invoke (value : Name → SourceValue) (file : CheckedTable.File input) (callback : Name)
    (gives : Source.Model.ForeignAnswers) (ms : UInt32) (s : State) (fn : FVarId) :
    let ready := (s.allocateClosure callback 2 [.tagged 0]).1.write fn (.heap s.next)
    (primitivesAt value file callback gives).call ``dbgSleep
      [.tagged 0, .scalar (.uint32 ms), .heap s.next] ready
      (ready.eraseObject s.next) (.tagged 0) := by
  intro ready R primitive _
  refine primitive _ _ _ _ _ (.inr ⟨.sleep, rfl, ?_⟩)
  refine ⟨.sleepFor ms, .tagged 0, .heap s.next, rfl, rfl, .inl ?_⟩
  exact ⟨s.next, _, callback, [.tagged 0], rfl,
    s.allocateClosure_lookup callback 2 [.tagged 0], rfl, rfl, by decide, by decide,
    rfl, rfl, rfl, rfl⟩

/-- Evaluate the original caller. The erased argument and the duration
have different destinations, and the host invocation receives both the
unchanged duration and the newly allocated closure. -/
theorem sleepReturnsAt (file : CheckedTable.File input) (member : Closing.Input)
    (callback : Name) (p q : Param .impure) (build host : LetDecl .impure)
    (params : member.declaration.params.toList = [p, q])
    (duration : p.type = (CertiLean.Runtime.Scalar.uint32 0).impureType)
    (object : Direct.ofImpureType q.type = .ok .leanObjectPointer)
    (present : p.type.isVoid = false)
    (erased : q.type.isVoid = true)
    (target : member.function.parameters.map Prod.snd = [RuntimeHeaderClight.uint32Type])
    (body : member.code = .let build (.let host (.return host.fvarId)))
    (pap : build.value = .pap callback #[.erased])
    (call : host.value = .fap ``dbgSleep #[.erased, .fvar p.fvarId, .fvar build.fvarId])
    (separate : distinct p.fvarId q.fvarId build.fvarId = true)
    (arity : file.globals.functionArity callback = some 2) :
    ∀ value : Name → SourceValue, SleepReturnsAt value file member callback := by
  rw [distinct, EmitC.Utf8.Name.bytesBEq_eq] at separate
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at separate
  intro value gives ms world isObject s
  let entry := ((Source.Model.enter s).write p.fvarId (.scalar (.uint32 ms))).write q.fvarId world
  let created := (entry.allocateClosure callback 2 [.tagged 0]).1
  let ready := created.write build.fvarId (.heap entry.next)
  let freed := ready.eraseObject entry.next
  refine ⟨entry, freed.write host.fvarId (.tagged 0), ?_⟩
  dsimp only
  rw [params, body]
  refine ⟨target, ?_, .cons ?_ (.cons (.of_isObject isObject object) .nil), rfl, ?_, rfl, ?_⟩
  · simp [nonvoidEntries, presentEntries, present, erased]
  · rw [duration]
    exact .scalar (.uint32 ms)
  · refine Exec.letStep (state' := created) (value := CertiLean.Runtime.Value.heap entry.next) ?_
      (.letStep (state' := freed) (value := CertiLean.Runtime.Value.tagged 0) ?_ (.return ?_))
    · rw [pap]
      refine .partialApply (.cons .erased .nil) ?_
      exact ⟨2, arity, Nat.lt_succ_self 1, rfl, fun _ found => by
        obtain rfl := List.mem_singleton.mp found
        trivial⟩
    · rw [call]
      refine .fullApply (.cons .erased (.cons (.fvar ?_) (.cons (.fvar ?_) .nil)))
        (invoke value file callback gives ms entry build.fvarId)
      · change ready.read p.fvarId = some (.scalar (.uint32 ms))
        unfold ready
        rw [State.read_write_of_name_ne _ _ _ _ separate.2]
        change entry.read p.fvarId = some (.scalar (.uint32 ms))
        unfold entry
        rw [State.read_write_of_name_ne _ _ _ _ separate.1]
        simp [State.read_write]
      · change ready.read build.fvarId = some (.heap entry.next)
        simp [ready, State.read_write]
    · change (freed.write host.fvarId (.tagged 0)).read host.fvarId = some (.tagged 0)
      simp [State.read_write]
  · change (ready.heap.erase entry.next) entry.next = none
    simp [CertiLean.Runtime.Heap.erase]

/-- Specialize the same execution to a file without stored terms. -/
theorem sleepReturns (file : CheckedTable.File input) (member : Closing.Input)
    (callback : Name) (p q : Param .impure) (build host : LetDecl .impure)
    (params : member.declaration.params.toList = [p, q])
    (duration : p.type = (CertiLean.Runtime.Scalar.uint32 0).impureType)
    (object : Direct.ofImpureType q.type = .ok .leanObjectPointer)
    (present : p.type.isVoid = false)
    (erased : q.type.isVoid = true)
    (target : member.function.parameters.map Prod.snd = [RuntimeHeaderClight.uint32Type])
    (body : member.code = .let build (.let host (.return host.fvarId)))
    (pap : build.value = .pap callback #[.erased])
    (call : host.value = .fap ``dbgSleep #[.erased, .fvar p.fvarId, .fvar build.fvarId])
    (separate : distinct p.fvarId q.fvarId build.fvarId = true)
    (arity : file.globals.functionArity callback = some 2) :
    SleepReturns file member callback :=
  sleepReturnsAt file member callback p q build host params duration object present erased
    target body pap call separate arity _

end Thunk

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
