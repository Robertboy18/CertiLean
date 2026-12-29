/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CallArguments
public import CertiLean.EndToEnd.Claim.Widen
public import CertiLean.EndToEnd.Evaluation.HeaderFunction
public import CertiLean.Program.WordBoundary

/-!
# Widening a word in a compiled wrapper

A Lean function returning a subtype or a bit vector can compile to one call
of the conversion to a natural number. Check the wrapper and its dependencies
in the actual translation unit. Read the result in the final memory so that
the proof works for both tagged values and allocated integers.
-/

@[expose] public section

namespace CertiLean.EmitC.WidenCall

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline Tactic.Header.Inline.Numbers
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement DirectCall

variable {k : Source.ScalarKind} {p : CheckedProgram} {rt : Interface}
  {l : Layout} {i : Closing.Input} {x : Clight.Ident}

/-- Check the C parameter, the whole wrapper, its target and all the code
used by the conversion, including any large integer helper. -/
structure Checked (i : Closing.Input) (l : Layout) (x : Clight.Ident)
    (k : Source.ScalarKind) (slots : Option (Slots 1) := none) : Prop where
  shape : l.Check object [wordType k] [.variable x (wordType k)] i.function
  param : match slots with
    | none => l.parameters = [(x, wordType k)]
    | some s => l.parameters.length = s.arity ∧
      s.positions.map (fun i => l.parameters[i]?) = [some (x, wordType k)]
  callee : l.callee = LP64ClightContext.sourceIdentifier (ToNat.code k).symbol
  defines : (ToNat.code k).definitions ⊆ i.program.input.definitions
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: (ToNat.code k).internal) = true

/-- A word survives the parameter binding and its read for the header call. -/
private theorem read {locals temps body m xs} (w : k.Word)
    (entry : FunctionEntry1 (clightModel p rt) (allocator p rt)
      i.function xs m locals temps body)
    (member : ParameterValueMember (model := clightModel p rt) x (wordType k)
      (Header.scalarValue k w) i.function.parameters xs) :
    EvalExprList (clightModel p rt) locals temps body
      [.variable x (wordType k)] [wordType k] [Header.scalarValue k w] := by
  have cast : CastedValue (clightModel p rt) (wordType k) (Header.scalarValue k w) := by
    intro mem
    cases word_casted k w p rt mem with | cons h => exact h
  have pass : ByValueType (wordType k) := by cases k <;> constructor
  obtain ⟨_, found, load⟩ := entry.parameterDereference (Laws.assignmentSeparation p rt)
    (Memory.functionEntry_localBlocksInjective p rt entry) member
    ((Laws.byValueAssignment p rt).byValueReadback pass cast)
  exact .cons (.lvalue (.local found) load) (cast body) .nil

/-- The same program and runtime provide all the header facts at any
address frontier reached by entering the wrapper. -/
private theorem setting {slots} (ok : Checked i l x k slots) (m : Memory.State) :
    Setting (ToNat.code k) i.program (chosenBase i.program MpzGhost.ofExtent)
      Program.GeneratedMainInlineHeader.identifiers.projection MpzGhost.ofExtent m := by
  have within : (ToNat.code k).In i.program := {
    nodup := i.programCertificate.definitionNamesNodup
    defines := ok.defines
    offsets := by cases k <;> exact fun _ h => nomatch h
    sizes := by cases k <;> exact fun _ h => nomatch h }
  have route := RouteRuntime.chosen i.program (externs := .none) rfl
    (asked := (ToNat.code k).contracts) (known := by
      intro e h
      cases k
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact Closing.initializerContracts_subset
          (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h)))
  exact ⟨within, extent.framed, (route.layers _).data, route.contracts _,
    fun later _ => Contract.ofExtent_satisfiable later⟩

/-- Attach the declaration from `lean.h` if the emitted file only contains
the inline body. Existing entries still have to match the checked header. -/
noncomputable def withAllocator (i : Closing.Input) (file : i.whole = i.file) : Closing.Input :=
  i.withHeaderFunction file (LP64ClightContext.sourceIdentifier "lean_big_uint64_to_nat")
    (RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (WordBoundary.bigSpec LP64ClightContext.context))

/-- The wrapper runs on a raw word in any initial memory. Every return
in the checked program represents `result` in the final memory. -/
def Computes {B : Type} (i : Closing.Input) (k : Source.ScalarKind) (w : k.Word)
    (view : B → Nat) (inj : Function.Injective view) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    (clightCallInputs i.program rt fun _ : Unit => [Header.scalarValue k w])
    ((projected (output nat MpzGhost.ofExtent) view inj).outputs i.program rt)
    (fun _ => result)

/-- Select the actual word operand from the full parameter list. Parameters
not read by the conversion do not constrain the result. -/
private theorem returns {B : Type} {slots} (ok : Checked i l x k slots) (w : k.Word)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (agree : view result = k.wordToNat w)
    (call : ClightCall i.program (chosenBase i.program MpzGhost.ofExtent))
    (length : l.parameters.length = call.arguments.length)
    (member : ((x, wordType k), Header.scalarValue k w) ∈ l.parameters.zip call.arguments) :
    Numbers.Returns i.program (chosenBase i.program MpzGhost.ofExtent)
      i.function call.arguments call.memory (projected (output nat MpzGhost.ofExtent) view inj) result := by
  have defined : (l.callee, .function (.internal (ToNat.code k).function)) ∈
      i.program.input.definitions := by
    rw [ok.callee]
    exact ok.defines List.mem_cons_self
  have abi : fundefType (.internal (ToNat.code k).function) =
      .function [wordType k] object Clight.defaultCallingConvention := by cases k <;> rfl
  obtain ⟨final, v, _, output, tr, steps⟩ := DirectCall.executesWith (m := call.memory)
    (rt := chosenBase i.program MpzGhost.ofExtent) (owned := fun _ => False)
    (out := fun mem val => MpzGhost.ofExtent.natOf mem val = some (view result))
    ok.shape (.pointer _ _) i.programCertificate.definitionNamesNodup defined abi
    length (fun entry => read w entry (by
      rw [ok.shape.1]
      exact parameterValueMember_of_mem_zip
        (model := clightModel i.program (chosenBase i.program MpzGhost.ofExtent)) member))
    (fun _ h => h.elim) (by
      intro body enter
      obtain ⟨v, exit, kept, returned, steps⟩ := ToNat.returned k (setting ok body) w
      rw [agree]
      exact ⟨exit, v, kept.outside _, NatArithBig.castedValue_of_natOf
        Program.GeneratedMainInlineHeader.identifiers returned.1,
        fun _ h => (returned.leaves extent.framed enter h).1, steps⟩)
  exact ⟨v, final, tr, output, steps⟩

/-- Every execution of the wrapper returns the source result as long as
its injective natural number projection is the unsigned value of the input.
No bound on that number beyond the width of the input is required. -/
theorem total {B : Type} (ok : Checked i l x k) (w : k.Word)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (agree : view result = k.wordToNat w) :
    Computes i k w view inj result := by
  refine DirectCall.total ok.member ok.closed
    (clightInputs i.program _ fun _ : Unit => [Header.scalarValue k w])
    (fun _ _ h => h) (projected (output nat MpzGhost.ofExtent) view inj) result ?_
  intro call eq
  change call.arguments = [Header.scalarValue k w] at eq
  apply returns ok w view inj result agree
  · rw [eq, show l.parameters = _ from ok.param]
    rfl
  · rw [eq, show l.parameters = _ from ok.param]
    exact List.mem_cons_self

/-- Supply one word in a chosen slot. The other positions may contain
arbitrary words, including the arguments that stand for erased proofs. -/
noncomputable def inputs (i : Closing.Input) (s : Slots 1) (k : Source.ScalarKind) (w : k.Word) :=
  s.inputs i.program (chosenBase i.program MpzGhost.ofExtent)
    (fun _ vs => vs = [Header.scalarValue k w]) ⟨Memory.empty, [_], rfl, rfl⟩

/-- Widening is independent of the number and position of unused parameters. -/
theorem totalAt {B : Type} {s : Slots 1} (ok : Checked i l x k (some s)) (w : k.Word)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (agree : view result = k.wordToNat w) :
    let rt := chosenBase i.program MpzGhost.ofExtent
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i s k w).atCalls fun _ _ h => h)
      ((projected (output nat MpzGhost.ofExtent) view inj).outputs i.program rt)
      (fun _ => result) := by
  refine DirectCall.total ok.member ok.closed (inputs i s k w)
    (fun _ _ h => h) (projected (output nat MpzGhost.ofExtent) view inj) result ?_
  rintro call ⟨_, select, rfl⟩
  refine returns ok w view inj result agree call (ok.param.1.trans select.1) ?_
  have params := ok.param.2
  have args := select.2
  cases h : s.positions with
  | nil => simp [h] at params
  | cons j js =>
    simp only [h, List.map_cons, List.cons.injEq] at params args
    obtain ⟨hp, ep⟩ := List.getElem?_eq_some_iff.mp params.1
    obtain ⟨hv, ev⟩ := List.getElem?_eq_some_iff.mp args.1
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip]; omega, by simp [ep, ev]⟩

end CertiLean.EmitC.WidenCall
