/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ReleaseThen

/-!
# Three arithmetic calls with two releases

The outer calls are unary or binary. The middle call combines the first
result and the remaining argument, in either order. The binary final call
reuses the first parameter from its initial slot.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Triple

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open DirectCall (Slots)
open OwnedNumber
open Pair (operands Begins)

/-- Reuse the first input internally for the ignored unary operand. -/
def right {α : Type} (single : Bool) (x y : α) := if single then x else y

/-- Arguments of the first call followed by the remaining argument. -/
def arguments {α : Type} (single : Bool) (x y z : α) := operands single x y ++ [z]

abbrev count (single : Bool) : Nat := if single then 2 else 3

/-- The same two call sites and release name as for a pair, plus one
more assignment before the final decrement and return. -/
structure Caller where
  layout : Layout
  last : Test

/-- Read the exact names in argument order. -/
def Caller.selection (q : Caller) (single : Bool) : DirectCall.Layout :=
  let l := q.layout
  { l.selection with operands := arguments single l.left l.right l.other }

/-- A header called with one or two local words. -/
def operation (t : Test) (single : Bool) (x y : Clight.Ident) :=
  statement t (operands single object object)
    (operands single (.variable x object) (.variable y object))

/-- Use and release the second result. -/
def Caller.tail (q : Caller) (single : Bool) : Clight.Statement :=
  let l := q.layout
  .sequence (operation q.last single l.second.dst l.left) (finish l.dec l.second.dst q.last.dst)

/-- Combine the first result with the remaining parameter, then release it. -/
def Caller.middle (q : Caller) (single : Bool) : Clight.Statement :=
  let l := q.layout
  .sequence (instruction l.second (l.pick l.first.dst l.other) (l.pick l.other l.first.dst))
    (releaseThen l.dec l.first.dst (q.tail single))

/-- Both decrements resolve to the same unshadowed external. -/
def Caller.function (q : Caller) (single : Bool) : Clight.Function :=
  let l := q.layout
  { l.function with
    variables := l.function.variables ++ [(q.last.dst, object)]
    temporaries := (q.last.tmp, object) :: l.function.temporaries
    body := .label l.start (.sequence
      (operation l.first single l.left (right single l.left l.right)) (q.middle single)) }

/-- The candidate comes from the emitted calls. Shape checking verifies
all omitted details, including the second release and its operand. -/
def inspect (fn : Clight.Function) (single reverse : Bool) : Option Caller := do
  let .label label (.sequence fst (.sequence snd (.sequence drop (.sequence third _)))) :=
    fn.body | none
  let .sequence (.sequence _ (.call _ (.variable f _) args)) _ := fst | none
  let .variable x _ :: rest := args | none
  let y ← if single then pure x else do
    let [.variable y _] := rest | none
    pure y
  let .sequence (.sequence _ (.call _ (.variable g _) [.variable u _, .variable v _])) _ := snd
    | none
  let .sequence (.sequence _ (.call _ (.variable h _) _)) _ := third | none
  let .sequence _ (.call _ (.variable dec _) _) := drop | none
  let [(a, _), (b, _), (c, _)] := fn.variables | none
  let [(s, _), (t, _), (w, _)] := fn.temporaries | none
  return ⟨⟨fn.parameters, label, x, y, if reverse then u else v,
    ⟨f, w, a⟩, ⟨g, t, b⟩, reverse, dec⟩, ⟨h, s, c⟩⟩

/-- The locals needed for later calls survive each preceding assignment. -/
structure Checked (i : Closing.Input) (q : Caller) (single : Bool) (s : Slots (count single))
    (f g h : Clight.Function) (fs : List Clight.Ident) : Prop where
  shape : i.function = q.function single
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  slots : s.Matches (q.selection single)
  first : Site i.program i.function q.layout.first f
  second : Site i.program i.function q.layout.second g
  third : Site i.program i.function q.last h
  keep : q.layout.other ≠ q.layout.first.dst
  left₁ : q.layout.left ≠ q.layout.first.dst
  left₂ : q.layout.left ≠ q.layout.second.dst
  saved₁ : q.layout.first.dst ≠ q.layout.second.dst
  saved₂ : q.layout.second.dst ≠ q.last.dst
  release : ExternalTarget i.program i.function q.layout.dec decrement
    [object] .void Clight.defaultCallingConvention
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

variable {A B : Type} {e : Numbers.Codec A} {p : CheckedProgram} {d : DigitTable}
  {single : Bool}
  {a b c r : A} {fn callee : Clight.Function}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {m initial current : Memory.State} {xs : List Value}

/-- Supply exactly two or three represented inputs at the selected positions. -/
noncomputable def inputs (p : CheckedProgram) (d : DigitTable) (s : Slots (count single))
    (e : Numbers.Codec A) (a b c : A) : Inputs Unit (ClightCall p (chosenBase p d.ghost)) :=
  s.inputs p _ (fun m vs => Numbers.Args e d.ghost m vs (arguments single a b c)) (by
    obtain ⟨m, vs, _, rep⟩ := Numbers.covers e (reader d) (arguments single a b c) Memory.empty
    refine ⟨m, vs, ?_, rep⟩
    rw [rep.length_eq]
    cases single <;> rfl)

/-- A reusable proof for the first and last arithmetic instructions. -/
theorem operationStep {t : Test} {x y : Clight.Ident} {u v : Value}
    (op : Begins p single e callee a b r)
    (cast : ∀ {m v n}, Numbers.Reads e d.ghost m v n → Scalar.CanonicalFor object v)
    (names : (p.input.definitions.map Prod.fst).Nodup) (site : Site p fn t callee)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p (chosenBase p d.ghost) locals m current)
    (left : Reads p (chosenBase p d.ghost) locals current x u)
    (right : Reads p (chosenBase p d.ghost) locals current y v)
    (first : Numbers.Reads e d.ghost current u a) (second : Numbers.Reads e d.ghost current v b)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    let rt := chosenBase p d.ghost
    ∃ stored w, Stored p d locals m initial current stored t.dst w e r ∧
      ∀ tail, ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (.sequence (operation t single x y) tail) .stop locals latest current) tr
        (.executing fn tail .stop locals (latest.set t.tmp w) stored) := by
  apply OwnedNumber.step (op.run first second) op.abi names site entry frame latest
  obtain ⟨_, lx, rx⟩ := left
  obtain ⟨_, ly, ry⟩ := right
  cases single
  · exact .cons (.lvalue (.local lx) rx) ((cast first).cast_eq _)
      (.cons (.lvalue (.local ly) ry) ((cast second).cast_eq _) .nil)
  · exact .cons (.lvalue (.local lx) rx) ((cast first).cast_eq _) .nil

end CertiLean.EmitC.ArithmeticChain.Triple
