/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ShapedTest
public import CertiLean.Tactic.Certify.Route.Dispatch
import all CertiLean.Tactic.Certify.Route.ShapedTest
import all CertiLean.Tactic.Certify.Route.FieldSwitch
import all CertiLean.Tactic.Certify.Route.TagRun
import all CertiLean.EndToEnd.Claim.Retained.Traversal
import all CertiLean.EndToEnd.Claim.Constructor

/-! # Shaped switches that return immediate objects

A branch constructs an immediate, returns a natural literal, or
returns its input when that input itself is the exact immediate.
An observed header alone never justifies the last case.
-/

@[expose] public section
namespace CertiLean.EndToEnd.ImmediateTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (State)
open CertiLean.Simulation.Concrete.Heap
open Closing Closing.Input ProjectTest

def literal? : Code .impure → Option Image
  | .let d (.return y) => do
    let .lit (.nat n) := d.value | none
    guard (y.name = d.fvarId.name)
    guard (n < Runtime.smallNatBound RuntimeLimits.lean64)
    return .tagged n
  | _ => none

def same? (x : FVarId) : Path → Code .impure → Option Image
  | .byte b, .return y => if x.name = y.name then some (.tagged b.toNat) else none
  | _, _ => none

/-- Traversal starts with no object operands. Its return is checked
against the source decoder just as for an ordinary fresh result. -/
@[no_expose] def fresh? (body : Code .impure) : Option Image := do
  let .done i ← Traversal.walk true (fun _ => none) 2 body | none
  return i

def arm? (x : FVarId) (path : Path) (body : Code .impure) : Option Image :=
  match literal? body with
  | some i => some i
  | none =>
    match same? x path body with
    | some i => some i
    | none => fresh? body

def tag? : Path → Option Nat
  | .last info => some info.cidx
  | .byte b => some b.toNat
  | _ => none

def result? (x : FVarId) (path : Path) (code : Code .impure) : Option Image := do
  arm? x path (← Field.selected? x (← tag? path) code)

variable {x : FVarId} {path : Path} {s : State} {v : SourceValue}
  {p : Runtime.Primitives} {i : Image} {body : Code .impure}

private theorem litRun (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (ok : literal? body = some i) :
    ∃ w t n, Exec (Runtime.model p) .empty s body (.returned w t) ∧ Image.read? n t w = some i := by
  unfold literal? at ok
  split at ok <;> try contradiction
  rename_i d y
  split at ok <;> try contradiction
  rename_i n rhs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨_, same, _, fits, rfl⟩ := ok
  unfold guard at same fits
  split at same <;> try contradiction
  split at fits <;> try contradiction
  rename_i eq small
  have equal : y = d.fvarId := congrArg FVarId.mk eq
  subst y
  have step : EvalLet (Runtime.model p) s d.type d.value s (.tagged n) := by
    rw [rhs]
    apply EvalLet.literal
    change p.literal _ _ _ _
    rw [lit]
    exact .natImmediate small
  exact ⟨_, _, 1, .letStep step (.return (Source.Model.read_write_same ..)), rfl⟩

private theorem sameRun (lookup : s.read x = some v) (read : reads s.heap path v = true)
    (ok : same? x path body = some i) :
    ∃ w t n, Exec (Runtime.model p) .empty s body (.returned w t) ∧ Image.read? n t w = some i := by
  unfold same? at ok
  split at ok <;> try contradiction
  rename_i b y
  split at ok <;> try contradiction
  rename_i eq
  have equal : x = y := congrArg FVarId.mk eq
  subst y
  cases ok
  cases v <;> try contradiction
  rename_i n
  have same : n = b.toNat := beq_iff_eq.mp read
  subst n
  exact ⟨_, _, 1, .return lookup, rfl⟩

private theorem armRun (lookup : s.read x = some v) (read : reads s.heap path v = true)
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (ok : arm? x path body = some i) :
    ∃ w t n, Exec (Runtime.model p) .empty s body (.returned w t) ∧ Image.read? n t w = some i := by
  unfold arm? at ok
  split at ok
  · rename_i image literal
    cases ok
    exact litRun lit literal
  · split at ok
    · rename_i image same
      cases ok
      exact sameRun lookup read same
    · obtain ⟨exit, step, done⟩ := Option.bind_eq_some_iff.mp ok
      cases exit <;> try contradiction
      cases done
      exact Traversal.walk_exec (by simp [Traversal.Reads]) step rfl

theorem run (lookup : s.read x = some v) (read : reads s.heap path v = true)
    (small : TagImage.bounded path.layout = true)
    (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (ok : result? x path body = some i) :
    ∃ w t n, Exec (Runtime.model p) .empty s body (.returned w t) ∧ Image.read? n t w = some i := by
  simp only [result?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨tag, found, branch, selected, rest⟩ := ok
  obtain ⟨w, t, n, exec, value⟩ := armRun lookup read lit rest
  refine ⟨w, t, n, TagImage.select lookup ?_ ?_ selected exec, value⟩
  · cases path <;> try contradiction
    · cases found
      exact beq_iff_eq.mp read
    · cases found
      cases v <;> try contradiction
      exact congrArg some (beq_iff_eq.mp read)
  · cases path <;> try contradiction
    · cases found
      exact of_decide_eq_true small
    · cases found
      exact of_decide_eq_true small

universe u

/-- Each terminal object has a verified decoder. Read exactly its image in
the final Clight memory and use decoder uniqueness for the converse. -/
theorem total (input : Input) (graph : Mixed.Closed input)
    (ctx : ShapeContext) (fields : ClaimContext) (inline : input.inlineClosure = true)
    (members : List (Decl .impure))
    (runs : ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Field.ids Source.Model.prims ctx fields members input.function input.declaration input.code)
    (ps : List (Param .impure)) (last : Param .impure) (slots : Mixed.Slots)
    (frame : Field.Frame input ctx fields ps last slots)
    {A : Type u} {a : A} (out : ObjectArgument a) (result : A) (agree : a = result)
    (path : Path) (ok : ready ctx fields last.fvarId path = true)
    (checked : result? last.fvarId path input.code = some out.image) :
    let machine := clightMemorySystem input.program input.treeRuntime input.function
    let calls := (shapedInputs input path frame ok).atCalls fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n im, Image.Holds Field.ids n y.2 im y.1 ∧ out.rep b im) ↔ b = result := by
  have closed := externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
    (runtime := input.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions input.program (input.identifier :: input.treeHelpers) input.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  have loaded : ScalarShapedCallRefines input.program input.treeRuntime Field.ids Source.Model.prims
      ctx fields members input.function input.declaration input.code := by
    unfold Closing.Input.treeRuntime
    rw [input.program_eq_headerProgram inline]
    exact runs
  let machine := clightMemorySystem input.program input.treeRuntime input.function
  let calls := (shapedInputs input path frame ok).atCalls fun _ _ h => h
  let encoding := Closing.Input.TreeCheck.fixedImage out.image
  have correct : TotalCorrect machine calls
      ((MemRep.image Field.ids encoding).outputs input.program input.treeRuntime) (fun _ => ()) := by
    refine ReturnsCorrectly.totalCorrect
      (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed
        (graph.functional Field.ids) member hx.2) ?_
    rintro _ call ⟨⟨s, front, v, reserved, a, len, read, shape, claimed, typed, relation, scalar,
      valid, args, casts⟩, hk⟩
    obtain ⟨first, bound, found, heap, shapes, fieldsOk⟩ := Field.prepare frame.ignored len
      (Source.Model.prims.closeCalls members) (Source.Model.enter s) last v
    change first.heap = s.heap at heap
    rw [← heap] at read
    rw [← frame.params] at bound shapes fieldsOk
    have fits : TagImage.bounded path.layout = true :=
      (Bool.and_eq_true_iff.mp (ready_sound ok).1).2
    obtain ⟨w, t, n, exec, value⟩ :=
      run (p := Source.Model.prims.closeCalls members) found read fits rfl checked
    obtain ⟨target, final, extended, traces, steps, _, _, after, valueRel, _⟩ :=
      loaded (front ++ [v]) s first t w typed (shapes shape) (fieldsOk claimed) bound exec
        reserved a call.memory call.arguments input.function (ClightSemantics.emptyLocalEnvironment _)
        (fun _ => none) .stop .one relation scalar valid args casts
    obtain ⟨_, returned⟩ := steps.returning_of_callReturn
    have finalRead : Image.read? n (Source.Model.leave s t) w = some out.image :=
      (congrFun (Image.read?_heap_eq (s := t) (t := Source.Model.leave s t) rfl n) w).trans value
    exact ⟨(target, final), clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
      n, Image.holds_of_read after n w out.image target finalRead valueRel⟩
  refine ⟨correct.2, ?_⟩
  intro z hz y hy b
  obtain ⟨n, held⟩ := correct.1 () z hz y hy
  constructor
  · rintro ⟨_, _, seen, represented⟩
    exact (out.unique held seen represented).trans agree
  · rintro rfl
    exact ⟨_, _, held, agree ▸ out.given⟩

end CertiLean.EndToEnd.ImmediateTest
