/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticChainSource

/-!
# Two arithmetic calls with two source parameters

The first call can take a single operand or both. When the second call
reuses a parameter, the proof reads the same local twice. Each source
position still occurs just once in the input relation.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Pair

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open DirectCall (Slots)
open OwnedNumber

/-- Pass one or both parameters to the first arithmetic helper. -/
def operands {α : Type} (single : Bool) (x y : α) : List α :=
  if single then [x] else [x, y]

/-- Reuse a named operand for the final call, independently of the
permutation of the final call itself. -/
def remaining {α : Type} (useLeft : Bool) (x y : α) := if useLeft then x else y

/-- A joint input on two positions, regardless of how often each is read. -/
def selection (l : Layout) : DirectCall.Layout :=
  { l.selection with operands := [l.left, l.right] }

/-- The actual first call with its arity. -/
def initialCall (l : Layout) (single : Bool) : Clight.Statement :=
  statement l.first (operands single object object)
    (operands single (.variable l.left object) (.variable l.right object))

/-- Only the first instruction differs from the three-parameter version. -/
def function (l : Layout) (single : Bool) : Clight.Function :=
  { l.function with body := .label l.start (.sequence (initialCall l single) l.tail) }

/-- Keep the two names of the parameters separate from the name used a
second time. Their consistency is certified by the layout check. -/
def inspect (fn : Clight.Function) (single reverse : Bool) : Option Layout := do
  let .label start (.sequence fst (.sequence snd (.sequence release _))) := fn.body | none
  let .sequence (.sequence _ (.call _ (.variable c _) args)) _ := fst | none
  let .sequence (.sequence _ (.call _ (.variable k _) [.variable u _, .variable v _])) _ := snd
    | none
  let .sequence _ (.call _ (.variable dec _) _) := release | none
  let [(a, _), (b, _)] := fn.variables | none
  let [(s, _), (t, _)] := fn.temporaries | none
  let other := if reverse then u else v
  let (x, y) ← match args, single with
    | [.variable x _], true => some (x, other)
    | [.variable x _, .variable y _], false => some (x, y)
    | _, _ => none
  return ⟨fn.parameters, start, x, y, other, ⟨c, t, a⟩, ⟨k, s, b⟩, reverse, dec⟩

/-- Check that both calls and the release are present and that the saved
argument can still be read after the first assignment. -/
structure Checked (i : Closing.Input) (l : Layout) (s : Slots 2) (single useLeft : Bool)
    (f g : Clight.Function) (fs : List Clight.Ident) : Prop where
  shape : i.function = function l single
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  slots : s.Matches (selection l)
  first : Site i.program i.function l.first f
  suffix : Suffix i.program i.function l g
  parameter : l.other ≠ l.first.dst
  used : l.other = remaining useLeft l.left l.right
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

variable {A B : Type} {e : Numbers.Codec A}

/-- As with three arguments, every choice of operands is realizable. -/
noncomputable def inputs (p : CheckedProgram) (d : DigitTable) (s : Slots 2)
    (e : Numbers.Codec A) (a b : A) : Inputs Unit (ClightCall p (chosenBase p d.ghost)) :=
  s.inputs p _ (fun m vs => Numbers.Args e d.ghost m vs [a, b]) (by
    obtain ⟨m, vs, _, rep⟩ := Numbers.covers e (reader d) [a, b] Memory.empty
    exact ⟨m, vs, rep.length_eq.symm, rep⟩)

/-- Total correctness for each source pair, for every table of digits. -/
def Computes (i : Closing.Input) (s : Slots 2) (e : Numbers.Codec A) (a b : A)
    (view : B → A) (inj : Function.Injective view) (result : B) : Prop :=
  ∀ d : DigitTable,
    let rt := chosenBase i.program d.ghost
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i.program d s e a b).atCalls (fun _ _ h => h))
      ((DirectCall.projected (Numbers.output e d.ghost) view inj).outputs i.program rt)
      (fun _ => result)

variable {i : Closing.Input} {l : Layout} {s : Slots 2} {f g : Clight.Function}
  {fs : List Clight.Ident} {a b mid : A} {single useLeft : Bool}

/-- A unary or binary arithmetic call producing an owned intermediate. -/
structure Begins (p : CheckedProgram) (single : Bool) (e : Numbers.Codec A)
    (f : Clight.Function) (a b mid : A) : Prop where
  abi : fundefType (.internal f) =
    .function (operands single object object) object Clight.defaultCallingConvention
  run : ∀ {d : DigitTable} {m u v}, Numbers.Reads e d.ghost m u a →
    Numbers.Reads e d.ghost m v b → Builds p d f (operands single u v) m e mid

/-- Run the two calls. The second one uses exactly the first result and
the parameter word selected by the checked layout. -/
theorem total (ok : Checked i l s single useLeft f g fs)
    (view : B → A) (inj : Function.Injective view) (result : B)
    (one : Begins i.program single e f a b mid)
    (two : Binary i.program e g (l.pick mid (remaining useLeft a b))
      (l.pick (remaining useLeft a b) mid) (view result)) :
    Computes i s e a b view inj result := by
  intro d
  let p := i.program
  let rt := chosenBase p d.ghost
  refine DirectCall.totalWith ok.member ok.closed
    ((oneResult_chosenBase p d.ghost).externalsFunctional _ _) (inputs p d s e a b)
    (fun _ _ h => h) (DirectCall.projected (Numbers.output e d.ghost) view inj) result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, pick, args⟩
  obtain ⟨u, v, rfl, first, second⟩ := args.pair
  obtain ⟨locals, ts, initial, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m
    ok.distinct (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member))) (by
      rw [ok.shape]
      exact ok.slots.1.trans pick.1)
  have params : i.function.parameters = (selection l).parameters := by rw [ok.shape]; rfl
  have passed : DirectCall.Passes p rt i.function.parameters xs [l.left, l.right] [u, v] := by
    rw [params]
    exact DirectCall.Slots.passes ok.slots pick p rt
  cases passed with | cons x rest =>
  cases rest with | cons y _ =>
  have left := initialRead entry x (two.cast first).cast_eq
  have right := initialRead entry y (two.cast second).cast_eq
  have frame := Memory.ActiveLocals.ofEntry entry
  have run := one.run (first.preserved d.ghost_framed frame.preserved)
    (second.preserved d.ghost_framed frame.preserved)
  have arguments : EvalExprList (clightModel p rt) locals ts initial
      (operands single (.variable l.left object) (.variable l.right object))
      (operands single object object) (operands single u v) := by
    obtain ⟨_, lx, rx⟩ := left
    obtain ⟨_, ly, ry⟩ := right
    cases single
    · exact .cons (.lvalue (.local lx) rx) ((two.cast first).cast_eq _)
        (.cons (.lvalue (.local ly) ry) ((two.cast second).cast_eq _) .nil)
    · exact .cons (.lvalue (.local lx) rx) ((two.cast first).cast_eq _) .nil
  obtain ⟨t, w, stored, prefixRun⟩ := OwnedNumber.step run one.abi
    i.programCertificate.definitionNamesNodup ok.first entry frame ts arguments
  have keep : ∃ z, Reads p rt locals t l.other z ∧
      Numbers.Reads e d.ghost t z (remaining useLeft a b) := by
    have ne := ok.parameter
    rw [ok.used] at ne ⊢
    cases useLeft
    · exact ⟨_, stored.keep (n := l.right) ne right,
        second.preserved d.ghost_framed stored.frame.preserved⟩
    · exact ⟨_, stored.keep (n := l.left) ne left,
        first.preserved d.ghost_framed stored.frame.preserved⟩
  obtain ⟨_, read, number⟩ := keep
  obtain ⟨out, final, tr₂, value, suffix⟩ := ok.suffix.run two entry stored (Nat.le_refl _)
    read number (ts.set l.first.tmp w)
  obtain ⟨tr₁, start⟩ := prefixRun l.tail
  have code : i.function.body = .label l.start (.sequence (initialCall l single) l.tail) := by
    rw [ok.shape]
    rfl
  refine ⟨out, final, (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace ::
    (tr₁ ++ tr₂), value, .cons (.internalFunction entry) ?_⟩
  rw [code]
  exact .cons .label (start.trans suffix)

end CertiLean.EmitC.ArithmeticChain.Pair
