/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NaturalOperands

/-!
# A chain of borrowed object fields

Each step reads a word at its checked object slot. The empty chain
selects the parameter itself. Every canonical last word can be placed
at the end of the chain without disturbing initialized globals.
-/

@[expose] public section

namespace CertiLean.EmitC.WordPath

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)

local notation "getter" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet

/-- The value found after following all selected object slots. -/
def Holds (m : Memory.State) (v : Value) : List Slot → Value → Prop
  | [], x => x = v
  | f :: fs, x => ∃ block y, x = .pointer block .zero ∧ m.validBlock block ∧
    m.load .int64 block (Int.ofNat (8 + 8 * f.field.val)) = some y ∧ Holds m v fs y

variable {m t : Memory.State} {fields : List Slot} {x v : Value}

/-- The first word is a pointer unless the parameter is the terminal word. -/
theorem Holds.canonical (h : Holds m v fields x) (last : Scalar.CanonicalFor object v) :
    Scalar.CanonicalFor object x := by
  cases fields with
  | nil => exact (show x = v from h) ▸ last
  | cons => obtain ⟨_, _, rfl, _⟩ := h; trivial

/-- Extending memory preserves every pointer on the path. -/
theorem Holds.preserved (h : Holds m v fields x) (kept : m.PreservesExistingBlocks t) :
    Holds t v fields x := by
  induction fields generalizing x with
  | nil => exact h
  | cons f fs ih =>
    obtain ⟨b, y, rfl, live, load, tail⟩ := h
    exact ⟨b, y, rfl, kept.validBlock live, ((kept.agrees b live).load _ _).symm.trans load,
      ih tail⟩

/-- The chosen indices are on successive constructors. A repeated index
at different depths is therefore allowed. -/
theorem place (m : Memory.State) (v : Value) (last : Scalar.CanonicalFor object v)
    (fields : List Slot) : ∃ t x, m.PreservesExistingBlocks t ∧ Holds t v fields x := by
  induction fields with
  | nil => exact ⟨m, v, .refl _, rfl⟩
  | cons f fs ih =>
    obtain ⟨t, x, kept, tail⟩ := ih
    obtain ⟨u, block, ext, live, load⟩ :=
      NumericField.placeWord t f.field x (tail.canonical last)
    exact ⟨u, .pointer block .zero, kept.trans ext, block, x, rfl, live, load, tail.preserved ext⟩

/-- The parameter or last local supplying the operation. -/
def target (arg : Keep.Layout) : List Slot → Clight.Ident
  | [] => arg.argument
  | f :: fs => target { arg with argument := f.dst } fs

/-- Execute the compiled getters in order, passing each result to the next. -/
def statement (arg : Keep.Layout) (rest : Clight.Statement) : List Slot → Clight.Statement
  | [] => rest
  | f :: fs => (f.layout arg).setup (statement { arg with argument := f.dst } rest fs)

/-- The getter is available and each destination is a local object word. -/
def Ready (i : Closing.Input) (fields : List Slot) : Prop :=
  ∀ f ∈ fields, i.inlineClosure = true ∧
    getter ∉ (i.function.parameters ++ i.function.variables).map Prod.fst ∧
    (f.dst, object) ∈ i.function.parameters ++ i.function.variables

/-- Direct arguments require no object projection. -/
theorem Ready.nil {i : Closing.Input} : Ready i [] := by
  intro _ mem
  cases mem

/-- Check the next object getter and its destination. -/
theorem Ready.cons {i : Closing.Input} {f : Slot}
    (inline : i.inlineClosure = true)
    (absent : getter ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (f.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (tail : Ready i fields) : Ready i (f :: fields) := by
  intro g member
  rcases List.mem_cons.mp member with rfl | mem
  · exact ⟨inline, absent, dst⟩
  · exact tail _ mem

/-- Each lookup returns to the same caller, retaining the final word
and every local outside the chain of destinations. -/
theorem prepare {i : Closing.Input} {rt : Interface}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {xs : List Value} {initial current : Memory.State} {rest : Clight.Statement}
    {arg : Keep.Layout}
    (ready : Ready i fields) (path : Holds m v fields x) (last : Scalar.CanonicalFor object v)
    (entry : Laws.Clight1FunctionEntry i.program rt i.function xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (source : Reads i.program rt locals current arg.argument x)
    (latest : TempEnvironment (clightModel i.program rt)) :
    ∃ stored ts, Memory.ActiveLocals i.program rt locals m stored ∧
      Reads i.program rt locals stored (target arg fields) v ∧
      (∀ {n w}, (∀ f ∈ fields, n ≠ f.dst) → Reads i.program rt locals current n w →
        Reads i.program rt locals stored n w) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (statement arg rest fields) .stop locals latest current) tr
        (.executing i.function rest .stop locals ts stored) := by
  induction fields generalizing x arg current latest with
  | nil =>
    have eq : x = v := path
    subst x
    exact ⟨_, _, frame, source, fun _ h => h, _, .refl _⟩
  | cons f fs ih =>
    obtain ⟨_, y, rfl, live, load, tail⟩ := path
    obtain ⟨inline, absent, dst⟩ := ready f List.mem_cons_self
    let next := { arg with argument := f.dst }
    obtain ⟨_, ts, active, read, keep, _, step⟩ :=
      (f.layout arg).prepareWord (rest := statement next rest fs) inline absent dst live load
        (tail.canonical last) entry frame source latest
    obtain ⟨_, _, final, result, move, _, run⟩ := ih (arg := next)
      (fun g h => ready g (List.mem_cons_of_mem _ h)) tail active read ts
    exact ⟨_, _, final, result, fun fresh h =>
      move (fun g mem => fresh g (List.mem_cons_of_mem _ mem))
        (keep (fresh f List.mem_cons_self) h), _, step.trans run⟩

end CertiLean.EmitC.WordPath
