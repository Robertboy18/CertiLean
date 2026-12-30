/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.GlobalArguments

/-!
# Calling a named function through a wrapper

A wrapper may load constants, erase or reorder arguments and change the source type
by wrapping a value with proofs. The Clight proof checks the call instruction,
its destination and the return, independently of what the callee computes.
The source result is conditional on the callee's own implementation contract.
-/

@[expose] public section

namespace CertiLean.EmitC.DirectCall

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open EndToEnd Source.Claim RuntimeRefinement

universe u v w z

variable {A : Sort u} {B : A → Sort v} {n : Nat}

/-- Identify the actual function at the address referenced by a direct call. -/
noncomputable def target? (i : Closing.Input) (ops : List (Option Lean.Name)) : Option Clight.Fundef := do
  let (l, _) ← prepared? i ops
  let some (.function target) := lookupKey l.callee.toNat i.program.input.definitions | none
  return target

/-- Representation of the tuple passed to a direct call. In order, the
memories are those on entry to the wrapper, just after allocating its
frame and at the call. This distinguishes globals from fresh closures. -/
abbrev OperandRelation := Memory.State → Memory.State → Memory.State → List Value → Prop

/-- A contract for the callee alone. Its entry can be internal or external.
The result relation sees the output type, memory and word, never the input
or the caller. Callee-owned objects may change, but the new caller frame
must survive the call. -/
structure Implements (p : CheckedProgram) (rt : Interface) (target : Clight.Fundef)
    (n : Nat) (f : (a : A) → B a) where
  arguments : A → OperandRelation
  holds : {T : Sort v} → Memory.State → T → Value → Prop
  unique : ∀ {T : Sort v} m (b b' : T) v, holds m b v → holds m b' v → b = b'
  casted : ∀ a m initial body vs, arguments a m initial body vs →
    ∀ v ∈ vs, CastedValue (clightModel p rt) object v
  runs : ∀ a m initial body vs, arguments a m initial body vs → n = vs.length →
    ∃ exit v, body.PreservesBlocksOutside (OutsideFrame m initial) exit ∧
      CastedValue (clightModel p rt) object v ∧
      (∀ final, Leaves m initial exit final → holds final (f a) v) ∧
      Resume p rt target vs body exit v

variable {i : Closing.Input} {l : Layout} {s : Slots n} {target : Clight.Fundef}
    {helpers : List Clight.Ident} {rt : Interface} {f : (a : A) → B a}

/-- Resolve the very declaration named in the report, even when the
compiled entry is a worker with fewer arguments than the source. -/
def Resolves (i : Closing.Input) (entry : Lean.Name) (id : Clight.Ident)
    (target : Clight.Fundef) : Prop :=
  (i.resolved.functions.lookup entry).map
    (fun fn => LP64ClightContext.sourceIdentifier fn.declarationCName) = some id ∧
  lookupKey id.toNat i.program.input.definitions = some (.function target) ∧
  id ≠ i.identifier

/-- The resolved name identifies a definition of this program. -/
theorem Resolves.member {entry : Lean.Name} {id : Clight.Ident}
    (found : Resolves i entry id target) :
    (id, .function target) ∈ i.program.input.definitions :=
  mem_of_lookup (lookup_of_lookupKey found.2.1)

/-- The input must supply the argument tuple actually consumed by the
callee. Its argument relation must work for *every* realization of the
prefix, independently of the result of the callee. -/
def Supplies (i : Closing.Input) (ls : List Load) (s : Slots n)
    (rep : OperandRelation) (m : Memory.State) (xs : List Value) : Prop :=
  i.function.parameters.length = xs.length ∧ (∀ l ∈ ls, l.Ready i m) ∧
    ∀ initial body ws, m.PreservesExistingBlocks initial → m.PreservesExistingBlocks body →
      initial.PreservesBlocksOutside initial.validBlock body →
      List.Forall₂ (Load.Holds i m initial body) ls ws →
        ∃ vs, s.Selects (ws.reverse ++ xs) vs ∧ rep m initial body vs

/-- Supply a witness independently of the execution, so an empty input
relation can never establish total correctness. -/
def incoming (i : Closing.Input) (rt : Interface) (ls : List Load) (s : Slots n)
    (rep : OperandRelation)
    (cover : ∃ m xs, Supplies i ls s rep m xs) : Inputs Unit (ClightCall i.program rt) where
  Rep _ call := Supplies i ls s rep call.memory call.arguments
  covers _ := by
    obtain ⟨m, xs, held⟩ := cover
    exact ⟨⟨xs, m, .stop⟩, held⟩

/-- Every call on represented arguments terminates and every result
uniquely determines the source answer. The source equation and the symbol
check are unconditional. Execution needs the callee contract
and, for a closure operand, the semantics of the allocation primitive. -/
def Delegates (i : Closing.Input) (entry : Lean.Name) (id : Clight.Ident) (target : Clight.Fundef)
    (ls : List Load) (s : Slots n) (helpers : List Clight.Ident)
    (f : (a : A) → B a) (a : A)
    {C : Sort w} {D : Sort z} (observe : B a → D) (view : C → D) (result : C) : Prop :=
  (∃ l : Layout, l.callee = id ∧ Prepared i l ls s target helpers) ∧ Resolves i entry id target ∧
  observe (f a) = view result ∧ Function.Injective observe ∧ Function.Injective view ∧
  ∀ rt, (∀ op ∈ ls, op.Supports i rt) → ExternalsFunctional (clightModel i.program rt)
      (CalledExternals i.program (i.identifier :: helpers)) →
    ∀ (impl : Implements i.program rt target n f)
      (supplied : ∃ m xs, Supplies i ls s (impl.arguments a) m xs),
      let sys := clightMemorySystem i.program rt i.function
      let calls := incoming i rt ls s (impl.arguments a) supplied
      let input := calls.atCalls (fun _ _ h => h)
      Terminates sys input ∧ ∀ call, input.Rep () call → ∀ y, sys.Run call y →
        ∀ b, (∃ v, impl.holds y.2 v y.1 ∧ observe v = view b) ↔ b = result

/-- Compose the implementation of a named function with the checked C
wrapper. The parameter map is the same for every implementation of the
callee, and the equality of the Lean applications is checked separately. -/
theorem Prepared.delegates {ls : List Load} (ok : Prepared i l ls s target helpers) (entry : Lean.Name)
    (resolved : Resolves i entry l.callee target) (f : (a : A) → B a) (a : A)
    {C : Sort w} {D : Sort z} (observe : B a → D) (faithful : Function.Injective observe)
    (view : C → D) (inj : Function.Injective view) (result : C)
    (source : observe (f a) = view result) :
    Delegates i entry l.callee target ls s helpers f a observe view result := by
  refine ⟨⟨l, rfl, ok⟩, resolved, source, faithful, inj, ?_⟩
  intro rt runtime det impl supplied
  let out : MemRep Unit :=
    ⟨fun m _ v => impl.holds m (f a) v, fun _ _ _ _ _ _ => Subsingleton.elim ..⟩
  let calls := incoming i rt ls s (impl.arguments a) supplied
  have run : ∀ call, calls.Rep () call → Tactic.Header.Inline.Numbers.Returns
      i.program rt i.function call.arguments call.memory out () := by
    rintro call ⟨length, ready, realize⟩
    obtain ⟨final, v, read, tr, steps⟩ := ok.invoke
      (out := fun m v => impl.holds m (f a) v) length runtime ready (by
        intro initial body ws allocated kept preserved held
        obtain ⟨vs, select, rep⟩ := realize initial body ws allocated kept preserved held
        have len := congrArg List.length select.2
        simp only [List.length_map, s.count] at len
        exact ⟨vs, select, impl.casted a _ _ _ _ rep, impl.runs a _ _ _ _ rep len⟩)
    exact ⟨v, final, tr, read, steps⟩
  have h := totalWith ok.member ok.closed det calls (fun _ _ h => h) out () run
  refine ⟨h.terminates, ?_⟩
  intro call input y steps
  exact readResult inj source (fun v => impl.holds y.2 v y.1)
    (fun _ _ => impl.unique _ _ _ _) (h.partialCorrect () call input y steps)

end CertiLean.EmitC.DirectCall
