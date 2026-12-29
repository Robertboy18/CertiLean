/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.TagImage
import all CertiLean.Tactic.Certify.Route.ScalarPath

/-! # Nested tests over a covered caller image

The path is selected by the source constructors. Replay that exact
path in the impure body and check its terminal literal. Neither a tag
test nor a projection invokes another declaration.
-/

@[expose] public section
namespace CertiLean.EndToEnd.TagImage
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight
open CertiLean.Source.Claim
open CertiLean.Runtime (Scalar State Heap)
open Closing Closing.Input

/-- Check the projected field and its parent local before selecting
the continuation. -/
def next? (x : FVarId) (slot : Nat) : Code .impure → Option (FVarId × Code .impure)
  | .let l tail => do
    let .oproj i y := l.value | none
    guard (i = slot ∧ y.name = x.name)
    return (l.fvarId, tail)
  | _ => none

/-- The returned literal reached with the tags on this source path. -/
def result? : Path → FVarId → Code .impure → Option Scalar
  | .last info, x, code => (Field.selected? x info.cidx code).bind Field.literal?
  | .child info slot tail, x, code => do
    let body ← Field.selected? x info.cidx code
    let (y, rest) ← next? x slot body
    result? tail y rest

private theorem select {x code tag body s v}
    (found : State.read s x = some v) (observed : tag? s.heap v = some tag)
    (small : tag < 2 ^ 32) (selected : Field.selected? x tag code = some body)
    {p : Runtime.Primitives} {r}
    (run : Exec (Runtime.model p) .empty s body r) :
    Exec (Runtime.model p) .empty s code r := by
  have actual : v.caseTag? s = some tag := by
    cases v <;> first | exact observed | cases observed
  unfold Field.selected? at selected
  split at selected <;> try contradiction
  rename_i c
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at selected
  obtain ⟨_, same, arm⟩ := selected
  unfold guard at same
  split at same <;> try contradiction
  rename_i equal
  have discr : c.discr = x := congrArg FVarId.mk equal
  rw [← discr] at found
  exact .cases found (Runtime.Value.readTag?_of_caseTag? actual (fun _ => small)) arm run

private theorem project {x code slot y tail s v w}
    (found : State.read s x = some v) (observed : field? s.heap slot v = some w)
    (step : next? x slot code = some (y, tail))
    {p : Runtime.Primitives} {r}
    (run : Exec (Runtime.model p) .empty (s.write y w) tail r) :
    Exec (Runtime.model p) .empty s code r := by
  unfold next? at step
  split at step <;> try contradiction
  rename_i l rest
  split at step <;> try contradiction
  rename_i i z proj
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at step
  obtain ⟨_, same, eq⟩ := step
  unfold guard at same
  split at same <;> try contradiction
  rename_i equal
  obtain ⟨rfl, name⟩ := equal
  have eqId : z = x := congrArg FVarId.mk name
  subst z
  cases eq
  unfold field? at observed
  split at observed <;> try contradiction
  rename_i address
  obtain ⟨obj, get, payload⟩ := Option.bind_eq_some_iff.mp observed
  split at payload <;> try contradiction
  rename_i fields words data h
  refine Exec.letStep (rt := Runtime.model p) (state' := s) (value := w) ?_ run
  rw [proj]
  exact .objectProjection found (.constructor get h payload)

private theorem literal {body scalar} (s : State) (p : Runtime.Primitives)
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (ok : Field.literal? body = some scalar) :
    ∃ t, Exec (Runtime.model p) .empty s body (.returned (.scalar scalar) t) := by
  unfold Field.literal? at ok
  split at ok <;> try contradiction
  rename_i l y
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, sameId, last⟩ := ok
  split at last <;> try contradiction
  rename_i k rhs
  unfold guard at sameId
  split at sameId <;> try contradiction
  rename_i eq
  have result : y = l.fvarId := congrArg FVarId.mk eq
  subst y
  have evaluated : EvalLet (Runtime.model p) s l.type l.value s (.scalar scalar) := by
    rw [rhs]
    refine .literal ?_
    change p.literal _ _ _ _
    rw [lit]
    exact Field.constantExec last s
  exact ⟨_, .letStep evaluated (.return (Source.Model.read_write_same ..))⟩

/-- Every selected tag fits the machine's 32-bit tag read. -/
def bounded : Path → Bool
  | .last info => decide (info.cidx < 2 ^ 32)
  | .child info _ more => decide (info.cidx < 2 ^ 32) && bounded more

theorem run {path x code scalar s v}
    (found : State.read s x = some v) (seen : reads s.heap path v = true)
    (boundedTags : bounded path = true) (checked : result? path x code = some scalar)
    (p : Runtime.Primitives) (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64) :
    ∃ t, Exec (Runtime.model p) .empty s code (.returned (.scalar scalar) t) := by
  induction path generalizing x s v code with
  | last info =>
    obtain ⟨body, selected, value⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨t, term⟩ := literal s p lit value
    exact ⟨t, select found (beq_iff_eq.mp seen) (of_decide_eq_true boundedTags) selected term⟩
  | child info slot tail ih =>
    simp only [bounded, Bool.and_eq_true, decide_eq_true_eq] at boundedTags
    simp only [reads, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at seen
    obtain ⟨tag, w, field, child⟩ := seen
    simp only [result?, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨body, selected, ⟨y, rest⟩, step, check⟩ := checked
    obtain ⟨t, ran⟩ := ih (Source.Model.read_write_same s y w) child boundedTags.2 check
    exact ⟨t, select found tag boundedTags.1 selected (project found field step ran)⟩

/-- All generated entry points certified here consume one object and
return the scalar computed by a complete nested switch. -/
theorem total (i : Input) (graph : Mixed.Closed i) (inline : i.inlineClosure = true)
    {p : Runtime.Primitives} {P : List (Decl .impure)} {cost : Nat}
    (runs : CoveredCasesEntryRefines (i.headerProgram inline) (i.headerRuntime inline)
      Field.ids p P i.declaration i.function cost)
    (room : 1 + (0 + cost) < 2 ^ 31) (member : i.declaration ∈ P)
    (body : i.declaration.value = .code i.code)
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (parameter : Param .impure) (params : i.declaration.params.toList = [parameter])
    (source : Direct.ofImpureType parameter.type = .ok .leanObjectPointer)
    (target : i.function.parameters.map Prod.snd =
      [InitializationHeaderClight.objectPointerType LP64ClightContext.context])
    {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (result : B) (path : Path) (ok : valid path = true) (fits : bounded path = true)
    (checked : result? path parameter.fvarId i.code = some (enc result)) :
    TotalCorrect (clightSystem i.program i.treeRuntime i.function)
      ((inputs i path ok).atCalls fun _ _ h => h)
      (clightOutputs i.program i.treeRuntime (fun b => scalarValue (enc b)) inj)
      (fun _ => result) := by
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have entry : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightSystem_deterministic_of_externalCallsClosed closed
      (graph.functional Field.ids) entry hx.2) ?_
  rintro _ ⟨args, memory, continuation⟩ ⟨⟨image, v, initial, represented, rfl, rfl⟩, atCall⟩
  let input : ImageArguments := ⟨image, [v], represented.complete,
    fun w mem => by cases List.mem_singleton.mp mem; exact represented.root⟩
  have typed : ParametersTyped i.declaration.params.toList input.sources := by
    rw [params]
    exact .cons (v.generatedValueType_source _ source) .nil
  have casted : ArgumentsCasted i.program i.treeRuntime (image.target initial).1
      (i.function.parameters.map Prod.snd) (input.targets initial) := by
    rw [target]
    exact .cons (image.cast_target _ _ represented.root) .nil
  have refinement : CoveredCasesEntryRefines i.program i.treeRuntime Field.ids p P
      i.declaration i.function cost := by
    unfold Closing.Input.treeRuntime
    rw [i.program_eq_headerProgram inline]
    exact runs
  obtain ⟨_, _, post⟩ := refinement input initial room typed
    (fun n h => represented.fits n (List.mem_singleton.mp h).symm)
    represented.small represented.unshared casted
  let s := image.source
  let first := (Source.Model.enter s).write parameter.fvarId v.source
  let call := Source.closedCall (rt := Runtime.model p) P p.call
    Source.Model.enter Source.Model.leave
  have bind : bindParams (Runtime.model p) i.declaration.params.toList input.sources
      (Source.Model.enter s) = some first := by rw [params]; rfl
  have found : first.read parameter.fvarId = some v.source := Source.Model.read_write_same ..
  obtain ⟨t, done⟩ := run found represented.read fits checked { p with call := call } lit
  have closedCall : call i.declaration.name input.sources s (Source.Model.leave s t)
      (.scalar (enc result)) :=
    Source.closedCall_body (rt := Runtime.model p) member body bind done
  obtain ⟨value, finalMemory, _, traces, steps, _, related⟩ :=
    post closedCall (continuation := .stop) trivial
  exact ⟨value, clightSystem_ends_of_externalCallsSteps closed atCall
    (.internal (.calling (continuation := .stop) entry
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) steps,
    related.eq_scalarValue⟩

end CertiLean.EndToEnd.TagImage
