/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticSuffix

/-!
# Two binary calls followed by a checked decrement

A wrapper computes a number from two parameters, combines it with a
third parameter, releases the first result and returns the second. All
three parameters can hold heap numbers and may alias.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open DirectCall (Slots)
open OwnedNumber

/-- Obtain a candidate from the actual calls. Equality to the generated
function is checked independently of this inspection. -/
def inspect (fn : Clight.Function) (reverse : Bool) : Option Layout := do
  let .label start (.sequence fst (.sequence snd (.sequence release _))) := fn.body | none
  let .sequence (.sequence _ (.call _ (.variable c _) [.variable x _, .variable y _])) _ := fst
    | none
  let .sequence (.sequence _ (.call _ (.variable k _) [.variable u _, .variable v _])) _ := snd
    | none
  let .sequence _ (.call _ (.variable dec _) _) := release | none
  let [(a, _), (b, _)] := fn.variables | none
  let [(s, _), (t, _)] := fn.temporaries | none
  return ⟨fn.parameters, start, x, y, if reverse then u else v, ⟨c, t, a⟩, ⟨k, s, b⟩, reverse, dec⟩

/-- Check the positions, both callees, the decrement, and closure of all
calls reachable from this wrapper. -/
structure Checked (i : Closing.Input) (l : Layout) (s : Slots 3)
    (f g : Clight.Function) (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  slots : s.Matches l.selection
  first : Site i.program i.function l.first f
  second : Site i.program i.function l.second g
  parameter : l.other ≠ l.first.dst
  saved : l.first.dst ≠ l.second.dst
  release : ExternalTarget i.program i.function l.dec decrement [object] .void
    Clight.defaultCallingConvention
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

variable {A B : Type} {e : Numbers.Codec A}

/-- The same digit table serves the inputs and every allocation. Every
triple of numbers has a joint representation for every such table. -/
noncomputable def inputs (p : CheckedProgram) (d : DigitTable) (s : Slots 3)
    (e : Numbers.Codec A) (a b c : A) : Inputs Unit (ClightCall p (chosenBase p d.ghost)) :=
  s.inputs p _ (fun m vs => Numbers.Args e d.ghost m vs [a, b, c]) (by
    obtain ⟨m, vs, _, rep⟩ := Numbers.covers e (reader d) [a, b, c] Memory.empty
    exact ⟨m, vs, rep.length_eq.symm, rep⟩)

/-- A full source result in the selected runtime for every table of digits. -/
def Computes (i : Closing.Input) (s : Slots 3) (e : Numbers.Codec A) (a b c : A)
    (view : B → A) (inj : Function.Injective view) (result : B) : Prop :=
  ∀ d : DigitTable,
    let rt := chosenBase i.program d.ghost
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i.program d s e a b c).atCalls (fun _ _ h => h))
      ((DirectCall.projected (Numbers.output e d.ghost) view inj).outputs i.program rt)
      (fun _ => result)

variable {i : Closing.Input} {l : Layout} {s : Slots 3} {f g : Clight.Function}
  {fs : List Clight.Ident} {a b c mid : A}

/-- Run both operations in sequence and return the projected value after
the explicit decrement. The middle result can be arbitrarily large. -/
theorem total (ok : Checked i l s f g fs) (view : B → A) (inj : Function.Injective view)
    (result : B) (one : Binary i.program e f a b mid)
    (two : Binary i.program e g (l.pick mid c) (l.pick c mid) (view result)) :
    Computes i s e a b c view inj result := by
  intro d
  let p := i.program
  let rt := chosenBase p d.ghost
  refine DirectCall.totalWith ok.member ok.closed
    ((oneResult_chosenBase p d.ghost).externalsFunctional _ _) (inputs p d s e a b c)
    (fun _ _ h => h) (DirectCall.projected (Numbers.output e d.ghost) view inj) result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, selection, args⟩
  cases args with | cons first rest =>
  cases rest with | cons second rest =>
  cases rest with | cons other rest =>
  cases rest
  obtain ⟨locals, ts, initial, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m
    ok.distinct (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member))) (by
      rw [ok.shape]
      exact ok.slots.1.trans selection.1)
  have params : i.function.parameters = l.selection.parameters := by rw [ok.shape]; rfl
  have passed := DirectCall.Slots.passes ok.slots selection p rt
  rw [← params] at passed
  change DirectCall.Passes p rt i.function.parameters xs [l.left, l.right, l.other] _ at passed
  cases passed with | cons x rest =>
  cases rest with | cons y rest =>
  cases rest with | cons z _ =>
  have left := initialRead entry x (one.cast first).cast_eq
  have right := initialRead entry y (one.cast second).cast_eq
  have third := initialRead entry z (one.cast other).cast_eq
  have names := i.programCertificate.definitionNamesNodup
  have frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨t, v, stored, call⟩ := one.step names ok.first entry frame left right
    (first.preserved d.ghost_framed frame.preserved)
    (second.preserved d.ghost_framed frame.preserved) ts
  have keep := stored.keep ok.parameter third
  have number := other.preserved d.ghost_framed stored.frame.preserved
  have tail : Suffix p i.function l g :=
    ⟨ok.second, ok.saved, ok.release, by rw [ok.shape]; rfl⟩
  obtain ⟨w, final, tr₂, value, returned⟩ := tail.run two entry stored (Nat.le_refl _)
    keep number (ts.set l.first.tmp v)
  obtain ⟨tr₁, start⟩ := call l.tail
  have code : i.function.body = .label l.start
      (.sequence (instruction l.first l.left l.right) l.tail) := by rw [ok.shape]; rfl
  refine ⟨w, final, (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace ::
    (tr₁ ++ tr₂), value, .cons (.internalFunction entry) ?_⟩
  rw [code]
  exact .cons .label (start.trans returned)

end CertiLean.EmitC.ArithmeticChain
