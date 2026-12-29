/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NumberSlots

/-!
# Projecting a list of numerical fields

Execute every getter and keep the resulting numbers available in the
corresponding caller locals. A second such sequence, for another argument,
can preserve all words loaded by the first.
-/

@[expose] public section

namespace CertiLean.EmitC.NumberSlots

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)

local notation "getField" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet

/-- Project all the selected positions from one parameter. -/
def setup (arg : Keep.Layout) (rest : Clight.Statement) : List Slot → Clight.Statement
  | [] => rest
  | f :: fs => (f.layout arg).setup (setup arg rest fs)

/-- The represented numbers in caller locals. The ghost reads their
values in the original heap, which may contain shared blocks. -/
def LoadedWith (g : MpzGhost) (p : CheckedProgram) (rt : Interface)
    (locals : LocalEnvironment (clightModel p rt))
    (m current : Memory.State) (fs : List Field) : Prop :=
  ∀ f ∈ fs, ∃ v, Reads p rt locals current f.slot.dst v ∧
    Numbers.Reads f.kind.codec g m v f.value

/-- The extent reader used by field comparison and direct numeric operations. -/
def Loaded (p : CheckedProgram) (rt : Interface) (locals : LocalEnvironment (clightModel p rt))
    (m current : Memory.State) (fs : List Field) : Prop :=
  LoadedWith MpzGhost.ofExtent p rt locals m current fs

/-- No getter overwrites the parameter or a previous projection. -/
structure Valid (fn : Clight.Function) (arg : Keep.Layout) (slots : List Slot) : Prop where
  distinct : (slots.map Slot.dst).Nodup
  fresh : arg.argument ∉ slots.map Slot.dst
  dst : ∀ s ∈ slots, (s.dst, object) ∈ fn.parameters ++ fn.variables

/-- Execute a sequence from any active frame, keeping all object locals
whose names lie outside the sequence of destinations. -/
theorem prepareFrom {ghost : MpzGhost} {i : Closing.Input} {rt : Interface}
    {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m initial current : Memory.State} {xs : List Value} {block : Block}
    {rest : Clight.Statement} {fields : List Field} {arg : Keep.Layout}
    (inline : i.inlineClosure = true)
    (getter : getField ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (ok : Valid fn arg (fields.map Field.slot))
    (data : PlacedWith ghost fields m block)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (src : Reads i.program rt locals current arg.argument (.pointer block .zero))
    (latest : TempEnvironment (clightModel i.program rt)) :
    ∃ stored ts, current.nextBlock.toNat ≤ stored.nextBlock.toNat ∧
      Memory.ActiveLocals i.program rt locals m stored ∧
      LoadedWith ghost i.program rt locals m stored fields ∧
      (∀ {x w}, x ∉ (fields.map Field.slot).map Slot.dst → Reads i.program rt locals current x w →
        Reads i.program rt locals stored x w) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (setup arg rest (fields.map Field.slot)) .stop locals latest current) tr
        (.executing fn rest .stop locals ts stored) := by
  induction fields generalizing current latest with
  | nil =>
    exact ⟨current, latest, Nat.le_refl _, frame, (fun _ h => nomatch h), (fun _ h => h), _, .refl _⟩
  | cons f fs ih =>
    obtain ⟨apart, distinct⟩ := List.nodup_cons.mp ok.distinct
    have fresh : arg.argument ≠ f.slot.dst := fun eq => ok.fresh (List.mem_cons.mpr (.inl eq))
    have tail : Valid fn arg (fs.map Field.slot) :=
      ⟨distinct, fun h => ok.fresh (.tail _ h), fun s h => ok.dst _ (.tail _ h)⟩
    obtain ⟨v, live, load, num⟩ := data f (.head _)
    obtain ⟨u, mid, before, active, first, move, _, run⟩ :=
      (f.slot.layout arg).prepareWordFrom (rest := setup arg rest (fs.map Field.slot))
        inline getter (ok.dst _ (.head _)) live load (NumericField.canonicalWith num)
        entry frame src latest
    obtain ⟨s, ts, after, done, loaded, keep, _, next⟩ :=
      ih tail (fun g h => data _ (.tail _ h)) active (move fresh src) mid
    refine ⟨s, ts, Nat.le_trans before after, done, ?_, ?_, _, run.trans next⟩
    · intro g mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨v, keep apart first, num⟩
      exact loaded _ h
    · intro x w outside h
      refine keep (fun mem => outside (.tail _ mem)) (move ?_ h)
      intro eq
      exact outside (List.mem_cons.mpr (.inl eq))

/-- Execute the same sequence with the extent reader and forget the frontier. -/
theorem prepare {i : Closing.Input} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m initial current : Memory.State} {xs : List Value} {block : Block}
    {rest : Clight.Statement} {fields : List Field} {arg : Keep.Layout}
    (inline : i.inlineClosure = true)
    (getter : getField ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (ok : Valid fn arg (fields.map Field.slot))
    (data : Placed fields m block)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (src : Reads i.program rt locals current arg.argument (.pointer block .zero))
    (latest : TempEnvironment (clightModel i.program rt)) :
    ∃ stored ts, Memory.ActiveLocals i.program rt locals m stored ∧
      Loaded i.program rt locals m stored fields ∧
      (∀ {x w}, x ∉ (fields.map Field.slot).map Slot.dst → Reads i.program rt locals current x w →
        Reads i.program rt locals stored x w) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (setup arg rest (fields.map Field.slot)) .stop locals latest current) tr
        (.executing fn rest .stop locals ts stored) := by
  have reads : PlacedWith MpzGhost.ofExtent fields m block := by
    intro f mem
    obtain ⟨v, live, load, number⟩ := data f mem
    exact ⟨v, live, load, number⟩
  obtain ⟨_, _, _, result⟩ :=
    prepareFrom (rest := rest) inline getter ok reads entry frame src latest
  exact ⟨_, _, result⟩

end CertiLean.EmitC.NumberSlots
