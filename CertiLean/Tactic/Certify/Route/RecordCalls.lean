/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.RecordProgram
import all CertiLean.EndToEnd.Claim.Constructor

/-! # Counted shaped calls returning a represented object

The branch proof reads the image from the actual final source state.
The counted refinement transfers that image to the returned Clight
word and final memory, where the selected decoder determines the
unique source result.
-/

@[expose] public section
namespace CertiLean.EndToEnd.RecordTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Simulation.Concrete.Heap
open Closing Closing.Input

universe u

/-- The root and scalar arguments determine both the caller and the
selected source equation. The output decoder belongs to this branch. -/
theorem total (i : Input) (graph : Mixed.Closed i) (ctx : ShapeContext)
    (inline : i.inlineClosure = true)
    (runs : CountedScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline)
      Field.ids Source.Model.prims ctx i.function i.declaration i.code)
    (r : Root) (xs : List UInt8) (x : Param .impure) (ps : List (Param .impure))
    (frame : Frame i ctx r xs x ps) (sig : Mixed.signature i (slots xs))
    {A : Type u} {a : A} (out : ObjectArgument a) (result : A) (agree : a = result)
    (fuel : Nat) (checked : check r out.image fuel (locals x ps xs) i.code) :
    let machine := clightMemorySystem i.program i.treeRuntime i.function
    let calls := (inputs i ctx r xs x ps frame sig).atCalls fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n im, Image.Holds Field.ids n y.2 im y.1 ∧ out.rep b im) ↔ b = result := by
  have loaded : CountedScalarShapedCallRefines i.program i.treeRuntime Field.ids
      Source.Model.prims ctx i.function i.declaration i.code := by
    unfold Closing.Input.treeRuntime
    rw [i.program_eq_headerProgram inline]
    exact runs
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  let machine := clightMemorySystem i.program i.treeRuntime i.function
  let calls := (inputs i ctx r xs x ps frame sig).atCalls fun _ _ h => h
  let encoding := Closing.Input.TreeCheck.fixedImage out.image
  have correct : TotalCorrect machine calls
      ((MemRep.image Field.ids encoding).outputs i.program i.treeRuntime) (fun _ => ()) := by
    refine ReturnsCorrectly.totalCorrect
      (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed
        (graph.functional Field.ids) member hx.2) ?_
    rintro _ call ⟨⟨s, v, reserved, a, seen, shape, typed, rel, counts, scalar, valid, args, cast⟩, hk⟩
    obtain ⟨entry, w, t, n, bound, exec, read⟩ :=
      frame.executes seen checked (Source.Model.prims.closeCalls [i.declaration])
    obtain ⟨target, final, extended, traces, steps, _, _, after, _, value, _⟩ :=
      loaded _ s entry t w typed (frame.shaped (s := s) shape) bound exec
        reserved a call.memory call.arguments rel counts valid scalar args cast
    have finalRead : Image.read? n (Source.Model.leave s t) w = some out.image :=
      (congrFun (Image.read?_heap_eq (s := t) (t := Source.Model.leave s t) rfl n) w).trans read
    exact ⟨(target, final), clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) steps,
      n, Image.holds_of_read after n w out.image target finalRead value⟩
  refine ⟨correct.2, ?_⟩
  intro z hz y hy b
  obtain ⟨n, held⟩ := correct.1 () z hz y hy
  constructor
  · rintro ⟨_, _, seen, represented⟩
    exact (out.unique held seen represented).trans agree
  · rintro rfl
    exact ⟨_, _, held, agree ▸ out.given⟩

end CertiLean.EndToEnd.RecordTest
