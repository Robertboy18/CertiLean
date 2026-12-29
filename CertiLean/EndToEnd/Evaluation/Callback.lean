/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CallbackArguments
public import CertiLean.EndToEnd.Evaluation.RetainedCall
public import CertiLean.Simulation.Concrete.Layers.ClosureApplication

/-! # Passing a call through to a function parameter

The operand at the head of the call is the closure. The rest are the operands in the
order the C body supplies them. Check the external symbol, its signature and the
entire wrapper before composing with the closure's contract.
-/

@[expose] public section

namespace CertiLean.EmitC.Callback

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open ClosureApplicationHeaderClight ClosureApplicationRuntimeLayer
open DirectCall

local notation "ctx" => LP64ClightContext.context

/-- The entry and the call to `lean_apply_n`, including the operand permutation. -/
structure Checked (i : Closing.Input) (l : Layout) (ops : List Operand) (hs : List Borrow)
    (n : FixedArity) (flags : List Bool) (s : Slots (flags.count false + 1)) : Prop where
  shape : l.CheckPrepared object (ops.map fun _ => object) (terms ops) (setup (boxes ops).reverse)
    ((boxes ops).reverse.map fun t => (t, object)) (hs.map (Borrow.statement (live ops))) i.function
  updates : hs.all (Borrow.valid i) = true
  slots : s.Matches l
  order : l.operands = live ops
  erasedSlots : mask ops = false :: flags
  count : flags.length = n.value
  unshadowed : boxId ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  symbol : l.callee = LP64ClightContext.sourceIdentifier (fixedSpec ctx n).name
  called : lookupKey l.callee.toNat i.program.input.definitions =
    some (.function (.external (applyExternal ctx n) (ops.map fun _ => object) object
      Clight.defaultCallingConvention))
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program [i.identifier, boxId] = true
  targets : calledExternalsCheckKey i.program [i.identifier, boxId]
    (applyExternal ctx n :: hs.map Borrow.external) = true

universe u v w z

variable {A : Sort u} {B : A → Sort v} {p : CheckedProgram}
         {rt : Interface} {hs : List Borrow} {n : FixedArity} {flags : List Bool} {f : (a : A) → B a}

/-- What it means for a runtime to implement a supplied function. The argument
relation describes the closure and the words *in application order*. It can
mention the heap, aliasing and the caller's ownership rights. The decoder
uses the result type, final memory and word alone. It must give the same
answer for any two inputs with the same result type.

The application primitive is required to be deterministic. Its contract
is independent of the caller, its body and the positions of its variables. -/
structure Implements (p : CheckedProgram) (rt : Interface) (n : FixedArity) (flags : List Bool)
    (f : (a : A) → B a) where
  arguments : A → Memory.State → Value → List Value → Prop
  holds : {T : Sort v} → Memory.State → T → Value → Prop
  unique : ∀ {T : Sort v} m (b b' : T) v, holds m b v → holds m b' v → b = b'
  deterministic : ExternalsFunctional (clightModel p rt) (· = applyExternal ctx n)
  casted : ∀ a m c vs, arguments a m c vs →
    ∀ v ∈ c :: vs, CastedValue (clightModel p rt) object v
  runs : ∀ a m c vs, arguments a m c vs → ∀ body, m.PreservesExistingBlocks body →
    ∃ tr v exit, rt.externalCall (applyExternal ctx n) (c :: expand flags vs) body tr v exit ∧
      body.PreservesBlocksOutside m.validBlock exit ∧
      CastedValue (clightModel p rt) object v ∧
      ∀ final, Leaves m body exit final → holds final (f a) v

/-- The reference-count layer is needed only for borrowed operands. -/
def Supports (p : CheckedProgram) (rt : Interface) (hs : List Borrow) : Prop :=
  (hs ≠ [] → RefCountRuntimeLayer.Includes rt) ∧
    ExternalsFunctional (clightModel p rt) (· ∈ hs.map Borrow.external)

/-- The invocation in question has an encoding. This does not require a
finite machine to encode all elements of an arbitrary Lean type. -/
def Implements.Accepts (cb : Implements p rt n flags f) (hs : List Borrow) (a : A) : Prop :=
  ∃ m c vs after, flags.count false = vs.length ∧
    Retained (c :: vs) hs m after ∧ cb.arguments a after c vs

/-- Supply the closure and each encoded operand in the actual positions
selected by the wrapper. Unused parameters are unconstrained. -/
def Implements.inputs (cb : Implements p rt n flags f) (s : Slots (flags.count false + 1)) (a : A)
    (supplied : cb.Accepts hs a) : Inputs Unit (ClightCall p rt) :=
  s.inputs p rt (fun m xs => ∃ c vs after, xs = c :: vs ∧
      Retained (c :: vs) hs m after ∧ cb.arguments a after c vs) (by
    obtain ⟨m, c, vs, after, length, updates, rep⟩ := supplied
    exact ⟨m, c :: vs, congrArg Nat.succ length, c, vs, after, rfl, updates, rep⟩)

/-- Every represented invocation terminates and the output decodes to exactly
the source value, in every runtime implementing the callback. The result and
argument sorts can be polymorphic. Both observations must be injective, so
no difference in either result can disappear at a wrapper boundary. -/
def Computes (i : Closing.Input) (hs : List Borrow) (n : FixedArity) (flags : List Bool)
    (s : Slots (flags.count false + 1))
    (f : (a : A) → B a) (a : A) {C : Sort w} {D : Sort z}
    (observe : B a → D) (view : C → D) (result : C) : Prop :=
  observe (f a) = view result ∧ Function.Injective observe ∧ Function.Injective view ∧
  ∀ rt, Supports i.program rt hs → ∀ (cb : Implements i.program rt n flags f)
      (supplied : cb.Accepts hs a),
    let sys := clightMemorySystem i.program rt i.function
    let input := (cb.inputs s a supplied).atCalls (fun _ _ h => h)
    Terminates sys input ∧ ∀ call, input.Rep () call → ∀ y, sys.Run call y →
      ∀ b, (∃ v, cb.holds y.2 v y.1 ∧ observe v = view b) ↔ b = result

/-- The shape and operand checks suffice for every argument, function and
implementation. The source equality is checked separately, so the closure's
contract cannot justify a permutation that the Lean definition does not make. -/
theorem total {i : Closing.Input} {l : Layout} {ops : List Operand}
    {s : Slots (flags.count false + 1)}
    (ok : Checked i l ops hs n flags s) (f : (a : A) → B a) (a : A) {C : Sort w} {D : Sort z}
    (observe : B a → D) (faithful : Function.Injective observe)
    (view : C → D) (inj : Function.Injective view) (result : C)
    (source : observe (f a) = view result) : Computes i hs n flags s f a observe view result := by
  refine ⟨source, faithful, inj, ?_⟩
  intro rt supports cb supplied
  have det : ExternalsFunctional (clightModel i.program rt)
      (CalledExternals i.program [i.identifier, boxId]) :=
    by
      intro ext _ _ _ _ _ _ _ _ h left right
      rcases List.mem_cons.mp (mem_of_calledExternalsCheck
        (calledExternalsCheck_of_key ok.targets) h) with same | counted
      · exact cb.deterministic same left right
      · exact supports.2 counted left right
  let out : MemRep Unit :=
    ⟨fun m _ v => cb.holds m (f a) v, fun _ _ _ _ _ _ => Subsingleton.elim ..⟩
  have run : ∀ call, (cb.inputs s a supplied).Rep () call →
      Tactic.Header.Inline.Numbers.Returns i.program rt i.function call.arguments
        call.memory out () := by
    rintro call ⟨_, selected, c, vs, after, rfl, updates, rep⟩
    have frontier : after.validBlock = call.memory.validBlock := by
      unfold Memory.State.validBlock
      rw [updates.frontier supports.1]
    have passed := Slots.passes ok.slots selected i.program rt
    rw [ok.order] at passed
    have member : Passes i.program rt i.function.parameters call.arguments (live ops) (c :: vs) :=
      (congrArg Clight.Function.parameters ok.shape.1).symm ▸ passed
    obtain ⟨final, v, _, readback, tr, steps⟩ := DirectCall.executesAfter
      (rt := rt) (m := call.memory) (after := after) (owned := call.memory.validBlock)
      (vs := c :: expand flags vs) (out := fun m v => cb.holds m (f a) v)
      ok.shape (.pointer _ _) i.programCertificate.definitionNamesNodup
      (EndToEnd.mem_of_lookup (lookup_of_lookupKey ok.called)) rfl
      (ok.slots.1.trans selected.1) (by
        intro locals temps initial entry k
        obtain ⟨middle, pre, current, outside, beginSteps⟩ :=
          updates.run entry member ok.updates supports.1 rfl
            (Memory.ActiveLocals.ofEntry entry).preserved (.refl _ _)
        obtain ⟨ready, body, tr, kept, zeros, prep⟩ := prepare (i := i) (rt := rt)
          (entry.localAbsent ok.unshadowed) temps middle (boxes ops).reverse
          (.sequence (l.call object (ops.map fun _ => object) (terms ops)) k)
        have safe := outside.trans (kept.outside _)
        have args := DirectCall.read ready entry safe member (cb.casted a _ _ _ rep)
        have words := evaluate (i := i) (rt := rt) args
          (fun t h => zeros t (List.mem_reverse.mpr h))
        rw [ok.erasedSlots] at words
        exact ⟨middle, body, ready, pre, _, safe, current.trans kept, beginSteps,
          prep.trans (.single .skipSequence), words⟩)
      (fun _ h => h) (by
        intro body fresh
        obtain ⟨tr, v, exit, app, frame, cast, decoded⟩ := cb.runs a _ _ _ rep body fresh
        rw [frontier] at frame
        refine ⟨exit, v, frame, cast, ?_, DirectCall.external app⟩
        intro final leaves
        apply decoded final
        exact ⟨leaves.frontier, frontier.symm ▸ leaves.agrees⟩)
    exact ⟨v, final, tr, readback, steps⟩
  have h := totalWith ok.member ok.closed det (cb.inputs s a supplied)
    (fun _ _ h => h) out () run
  refine ⟨h.terminates, ?_⟩
  intro call input y steps b
  have read : cb.holds y.2 (f a) y.1 := h.partialCorrect () call input y steps
  constructor
  · rintro ⟨value, encoded, same⟩
    have eq := cb.unique _ _ _ _ encoded read
    exact inj (same.symm.trans ((congrArg observe eq).trans source))
  · rintro rfl
    exact ⟨_, read, source⟩

/-- A source call on a quotient must work for every representative. The first
conjunct ensures at least one representative for this input. -/
def ForAllReps {X : Sort u} {Y : Sort v} (build : Y → X) (x : X) (P : Y → Prop) : Prop :=
  (∃ y, build y = x) ∧ ∀ y, build y = x → P y

/-- Apply a proof about concrete values to every encoding of an abstract input. -/
theorem forAllReps {X : Sort u} {Y : Sort v} (build : Y → X) (every : Function.Surjective build)
    (x : X) (P : Y → Prop) (proof : ∀ y, P y) : ForAllReps build x P :=
  ⟨every x, fun y _ => proof y⟩

end CertiLean.EmitC.Callback
