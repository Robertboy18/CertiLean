/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.PartialExecution
public import CertiLean.EndToEnd.Runtime.Completed

/-!
# Readback of returned closures

A partial application is represented by the entry named in the program,
its arity, and a sequence of captured words. The same representation of
the live arguments is used at entry and when decoding the result. Erased
positions contain the runtime's tagged zero. Executing the returned
function is a separate call and requires a contract for that entry.
-/

@[expose] public section

namespace CertiLean.EmitC.Partial
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
local notation "ctx" => LP64ClightContext.context

universe u v w

/-- A representation of the live inputs in capture order. Only the input
of this particular invocation must be representable. The representation
must survive the allocation of fresh blocks. -/
structure Encoding (A : Sort u) (n : Nat) where
  reads : Memory.State → List Value → A → Prop
  count : ∀ {m vs a}, reads m vs a → n = vs.length
  valid : ∀ {m vs a}, reads m vs a → ∀ v ∈ vs, Word v
  stable : ∀ {m later vs a}, reads m vs a → m.PreservesExistingBlocks later → reads later vs a
  unique : ∀ {m vs a b}, reads m vs a → reads m vs b → a = b

variable {i : Closing.Input} {l : Layout} {df : Clight.Fundef}
  {arity n : Nat} {ops : List Operand} {A : Sort u} {B : A → Sort v} {C : Sort w}

/-- Tie the entry to the same name the emitter resolved, check the
declared arity, and verify every captured slot, including erased ones. -/
structure Ready (i : Closing.Input) (l : Layout) (df : Clight.Fundef)
    (arity : Nat) (ops : List Operand) (name : Lean.Name) (flags : List Bool)
    (s : Slots (flags.count false)) : Prop where
  checked : Checked i l df arity ops
  resolved : (i.resolved.functions.lookup name).map
    (fun fn => (LP64ClightContext.sourceIdentifier fn.cName, fn.signature.params.size)) =
    some (l.callee, arity)
  slots : s.Matches l
  erased : mask ops = flags

/-- A returned closure represents a value by its code address and by
decoding the words stored there, in order. The target may itself be a
higher-order function. -/
def Decodes (p : CheckedProgram) (name : Clight.Ident) (df : Clight.Fundef)
    (arity : Nat) (flags : List Bool) (env : Encoding A (flags.count false))
    (target : ∀ a, B a) (a : A) (m : Memory.State) (v : Value) (result : B a) : Prop :=
  ∃ vs, Captured p name df arity (expand flags vs) m v ∧ env.reads m vs a ∧ target a = result

/-- Drop the erased slots from a vector of fixed arguments. -/
private def strip : List Bool → List Value → List Value
  | true :: fs, _ :: vs => strip fs vs
  | false :: fs, v :: vs => v :: strip fs vs
  | _, _ => []

private theorem inserted (flags : List Bool) (vs : List Value)
    (count : flags.count false = vs.length) :
    (expand flags vs).length = flags.length ∧ strip flags (expand flags vs) = vs := by
  induction flags generalizing vs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp count.symm
    exact ⟨rfl, rfl⟩
  | cons b flags ih =>
    cases b with
    | true =>
      have h := ih vs (by simpa using count)
      exact ⟨congrArg Nat.succ h.1, h.2⟩
    | false =>
      cases vs with
      | nil => simp at count
      | cons x vs =>
        have h := ih vs (by simpa using count)
        exact ⟨congrArg Nat.succ h.1, congrArg (x :: ·) h.2⟩

/-- The result at a pointer can denote only one source value. Equality
of the fixed slots follows from the concrete reads at that pointer. -/
theorem Decodes.unique {p : CheckedProgram} {name : Clight.Ident}
    {flags : List Bool} {env : Encoding A (flags.count false)} {target : ∀ a, B a}
    {m v l r x y} (a : Decodes p name df arity flags env target l m v x)
    (b : Decodes p name df arity flags env target r m v y) : l = r ∧ HEq x y := by
  obtain ⟨vs, ⟨p₁, f₁, rfl, _, _, c₁⟩, first, rfl⟩ := a
  obtain ⟨ws, ⟨p₂, f₂, same, _, _, c₂⟩, second, rfl⟩ := b
  cases same
  obtain ⟨len, recover⟩ := inserted flags vs (env.count first)
  obtain ⟨len', recover'⟩ := inserted flags ws (env.count second)
  have left := c₁.argumentLoads
  have right := c₂.argumentLoads
  rw [len] at left
  rw [len'] at right
  have stored := Option.some.inj (left.symm.trans right)
  obtain rfl := recover.symm.trans ((congrArg (strip flags) stored).trans recover')
  obtain rfl := env.unique first second
  exact ⟨rfl, HEq.rfl⟩

/-- The body calls only the deterministic closure allocation and
initialization operations of the dispatcher. -/
theorem Checked.functional (ok : Checked i l df arity ops) :
    ExternalsFunctional (clightModel i.program (dispatcher i.program))
      (CalledExternals i.program [i.identifier, boxId]) := by
  intro ext args m tr v final tr' v' final' called left right
  have h := mem_of_calledExternalsCheck (calledExternalsCheck_of_key ok.targets) called
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact externalsFunctional_dispatcher_closures i.program i.program (.inr h) left right

/-- A nonempty set of calls with the original source inputs. -/
noncomputable def Encoding.inputs (env : Encoding A n) (s : Slots n) (p : CheckedProgram)
    (a : A) (represented : ∃ m vs, env.reads m vs a) : Inputs Unit (ClightCall p (dispatcher p)) :=
  s.inputs p (dispatcher p) (fun m vs => env.reads m vs a) (by
    obtain ⟨m, vs, h⟩ := represented
    exact ⟨m, vs, env.count h, h⟩)

/-- The source equation and the precise result of every modeled call
representing the captured inputs. The input encoding is arbitrary and
does not depend on the returned value. -/
def Computes (i : Closing.Input) (entry : Lean.Name) (name : Clight.Ident) (df : Clight.Fundef)
    (arity : Nat) (flags : List Bool) (s : Slots (flags.count false))
    (target : ∀ a, B a) (a : A) (view : C → B a) (result : C) : Prop :=
  (i.resolved.functions.lookup entry).map
    (fun fn => (LP64ClightContext.sourceIdentifier fn.cName, fn.signature.params.size)) =
    some (name, arity) ∧ target a = view result ∧ Function.Injective view ∧
  ∀ (env : Encoding A (flags.count false)) (represented : ∃ m vs, env.reads m vs a),
    let input := (env.inputs s i.program a represented).atCalls (fun _ _ h => h)
    let sys := clightMemorySystem i.program (dispatcher i.program) i.function
    Terminates sys input ∧ ∀ call, input.Rep () call → ∀ y, sys.Run call y →
      ∀ b, Decodes i.program name df arity flags env target a y.2 y.1 (view b) ↔ b = result

/-- Certify the whole producer for arbitrary inputs. Source equality is
checked separately from the runtime argument order and target lookup. -/
theorem total {name : Lean.Name} {flags : List Bool} {s : Slots (flags.count false)}
    (ready : Ready i l df arity ops name flags s)
    (target : ∀ a, B a) (a : A) (view : C → B a) (inj : Function.Injective view)
    (result : C) (source : target a = view result) :
    Computes i name l.callee df arity flags s target a view result := by
  obtain ⟨ok, resolved, selected, rfl⟩ := ready
  refine ⟨resolved, source, inj, ?_⟩
  intro env represented
  let out : MemRep Unit :=
    ⟨fun m _ v => Decodes i.program l.callee df arity (mask ops) env target a m v (view result),
      fun _ _ _ _ _ _ => Subsingleton.elim ..⟩
  have proof := totalWith ok.member ok.closed ok.functional
    (env.inputs s i.program a represented) (fun _ _ h => h) out () (by
      rintro call ⟨vs, slots, encoded⟩
      obtain ⟨final, v, tr, kept, read, run⟩ :=
        ok.executes (selected.1.trans slots.1)
          (Slots.passes selected slots _ _) (env.valid encoded) call.memory
      exact ⟨v, final, tr, ⟨vs, read, env.stable encoded kept, source⟩, run⟩)
  refine ⟨proof.terminates, ?_⟩
  intro call input y run b
  have h : Decodes i.program l.callee df arity (mask ops) env target a y.2 y.1 (view result) :=
    proof.partialCorrect () call input y run
  exact ⟨fun hb => inj (eq_of_heq (hb.unique h).2), fun eq => eq.symm ▸ h⟩

/-! ## Application with the direct calling convention -/

open ClosureApplicationRuntimeLayer ClosureApplicationHeaderClight

variable {p : CheckedProgram} {name : Clight.Ident}
  {fn : Clight.Function} {flags : List Bool} {env : Encoding A (flags.count false)}
  {target : ∀ a, B a} {m : Memory.State} {closure : Value} {a : A} {x : B a}
  {applied : FixedArity} {args : List Value}

/-- A decoded function at its full arity supplies the exact entry and
all the captured arguments to the call. The fixed argument count comes
from the concrete object. The subsequent call starts after its free. -/
theorem Decodes.saturate
    (read : Decodes p name (.internal fn) arity flags env target a m closure x)
    (length : args.length = applied.value) (full : flags.length + applied.value = arity)
    (direct : arity ≤ RuntimeHeaderClight.closureMaxArgs)
    (abi : functionType fn = calleeFunctionType arity) :
    ∃ vs start, env.reads m vs a ∧ target a = x ∧
      ApplyOneExclusiveRelease closure m start ∧
      Applies p (applyExternal ctx applied) (closure :: args) m fn (expand flags vs ++ args) start := by
  obtain ⟨vs, ⟨block, code, rfl, _, found, obj⟩, encoded, result⟩ := read
  have stored : (expand flags vs).length = flags.length := (inserted flags vs (env.count encoded)).1
  have form : (expand flags vs).length + args.length = arity := by rw [stored, length, full]
  have size := obj.sizeWordRead
  have limit : (expand flags vs).length ≤ RuntimeHeaderClight.closureMaxArgs := by omega
  have free := Memory.State.mallocFree_eq_clearRange size
    (by simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]; omega)
    (by
      unfold RuntimeHeaderClight.closureMaxArgs at limit
      simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
      omega) obj.freeable
  have released : ApplyOneExclusiveRelease (.pointer block Offset.zero) m _ :=
    ⟨block, rfl, free⟩
  have call : ApplyExclusiveCall m (.pointer block Offset.zero) args (.pointer code Offset.zero)
      (expand flags vs ++ args) (expand flags vs).length :=
    ⟨⟨length.symm ▸ applied.positive, form.symm ▸ direct⟩, block, _, rfl, obj.countRead, obj.tagRead,
      by rw [form]; exact obj.arityRead, obj.fixedCountRead, obj.functionRead, obj.argumentLoads, rfl⟩
  exact ⟨vs, _, encoded, result, released, .exclusive length call released
    (by simpa [Global.Environment.findFunction] using found) (by rw [stored, full]; exact abi)⟩

/-- Compose a source contract of the entry with the returned object.
The postcondition may express the semantics of an arbitrary subsequent
application. It refers to the source value, final heap and returned word.
The entry proof sees exactly its captures followed by the new arguments. -/
theorem Decodes.invoke (base : Interface) (post : B a → Memory.State → Value → Prop)
    (read : Decodes p name (.internal fn) arity flags env target a m closure x)
    (length : args.length = applied.value) (full : flags.length + applied.value = arity)
    (direct : arity ≤ RuntimeHeaderClight.closureMaxArgs)
    (abi : functionType fn = calleeFunctionType arity)
    (entry : ∀ vs start, env.reads m vs a → ApplyOneExclusiveRelease closure m start →
      ∃ v final, SilentSteps (clightModel p base) (Laws.Clight1FunctionEntry p base)
        (.calling (.internal fn) (expand flags vs ++ args) .stop start) (.returning v .stop final) ∧
        post (target a) final v) :
    ∃ v final, ClosureApplicationRuntimeLayer.Call p base (applyExternal ctx applied)
      (closure :: args) m base.emptyTrace v final ∧ post x final v := by
  obtain ⟨vs, start, encoded, rfl, free, called⟩ := read.saturate length full direct abi
  obtain ⟨v, final, ran, result⟩ := entry vs start encoded free
  exact ⟨v, final, call_iff.mpr ⟨_, _, _, called, ran⟩, result⟩

end CertiLean.EmitC.Partial
