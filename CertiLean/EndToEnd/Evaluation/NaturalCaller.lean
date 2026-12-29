/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NaturalOperands

/-!
# A final call on two prepared natural numbers

The local declarations and call order come from the emitted function.
The same proof of function entry and preparation supports arithmetic and
comparison results. The terminal operation must prove the whole return.
-/

@[expose] public section

namespace CertiLean.EmitC.NaturalOperands

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch

/-- A single used parameter surrounded by by-value parameters, followed by
the preparatory calls and a single operation on the two prepared words. -/
structure Layout where
  arg : Keep.Layout
  setup : Setup
  reverse : Bool
  callee : Clight.Ident
  tmp : Clight.Ident
  dst : Clight.Ident

/-- Switch operand order uniformly for local names and represented numbers. -/
def Layout.pick {A : Type} (l : Layout) (x y : A) : A :=
  if l.reverse then y else x

/-- The actual identifier passed as the first argument. -/
def Layout.first (l : Layout) := l.pick (l.setup.first l.arg) l.setup.second

/-- The actual identifier passed as the second argument. -/
def Layout.second (l : Layout) := l.pick l.setup.second (l.setup.first l.arg)

/-- The call, assignment and return in the caller. -/
def Layout.call (l : Layout) : DirectCall.Layout :=
  ⟨l.arg.function.parameters, [l.first, l.second], l.callee, l.arg.start, l.dst, l.tmp⟩

/-- Evaluate the last call and return the word that it assigned. -/
def Layout.tail (l : Layout) (ty : Clight.CType) : Clight.Statement :=
  let call := l.call.call ty [object, object] [.variable l.first object, .variable l.second object]
  let dest := Clight.Expr.variable l.dst ty
  .sequence (.sequence (.sequence .skip call) (.assign dest (.tempVariable l.tmp ty)))
    (.sequence .skip (.return (some dest)))

/-- The full body includes every getter, literal assignment and return. -/
def Layout.function (l : Layout) (ty : Clight.CType) : Clight.Function where
  returnType := ty
  callingConvention := Clight.defaultCallingConvention
  parameters := l.arg.function.parameters
  variables := l.setup.variables ++ [(l.dst, ty)]
  temporaries := (l.tmp, ty) :: l.setup.temps
  body := .label l.arg.start (l.setup.statement l.arg (l.tail ty))

/-- Recover a candidate layout from the names in the actual function.
The proof checks the full statement separately, including both indices. -/
def inspect (fn : Clight.Function) (arg : Nat) (fields : List Nat)
    (reverse : Bool) : Option Layout := do
  let some base := Keep.inspect fn arg true | none
  let .label _ (.sequence prepare more) := fn.body | none
  let literal (s : Clight.Statement) := do
    let .sequence (.sequence _ (.call _ _ [.constInt n _])) _ := s | none
    return n
  let finish (s : Setup) (tmp dst : Clight.Ident) (tail : Clight.Statement) := do
    let .sequence (.sequence (.sequence _ (.call _ (.variable callee _) _)) _) _ := tail | none
    return Layout.mk base s reverse callee tmp dst
  match fields, fn.variables, fn.temporaries with
  | [], [(x, _), (dst, _)], [(tmp, _), (u, _)] =>
    finish (.direct ⟨u, x, ← literal prepare⟩) tmp dst more
  | i :: rest, [(x, _), (y, _), (dst, _)], [(tmp, _), (v, _), (u, _)] =>
    let .sequence second tail := more | none
    if hi : i < 256 then
      let first : Slot := ⟨u, x, ⟨i, hi⟩⟩
      match rest with
      | [] => finish (.projected first ⟨v, y, ← literal second⟩) tmp dst tail
      | [j] =>
        if hj : j < 256 then
          let last : Slot := ⟨v, y, ⟨j, hj⟩⟩
          if diff : first.field ≠ last.field then
            finish (.pair first last diff) tmp dst tail
          else none
        else none
      | _ => none
    else none
  | _, _, _ => none

/-- Header membership and call closure are checked in this actual program. -/
structure Checked (i : Closing.Input) (l : Layout) (ty : Clight.CType)
    (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function ty
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  ready : l.setup.ready i
  valid : Valid i.function l.arg l.setup
  initial : l.setup.initial l.arg i.function
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: (fs ++ l.setup.helpers)) = true

/-- An execution for all represented calls. In the two-field case the
selected fields must be in the same input object. -/
def Computes {B : Type} (i : Closing.Input) (l : Layout) (a b : Nat)
    (out : MemRep B) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt l.arg l.setup a b).atCalls fun _ _ h => h)
    (out.outputs i.program rt) (fun _ => result)

variable {i : Closing.Input} {l : Layout} {ty : Clight.CType} {fs : List Clight.Ident}
  {B : Type} {a b : Nat}

/-- The final call starts with a live frame and its operands in call order.
It must establish the result relation after the entire function returns. -/
def Finishes (i : Closing.Input) (l : Layout) (ty : Clight.CType) (a b : Nat)
    (out : MemRep B) (result : B) : Prop :=
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  ∀ {xs m locals temps initial current u v},
    Laws.Clight1FunctionEntry p rt i.function xs m locals temps initial →
    Memory.ActiveLocals p rt locals m current →
    Reads p rt locals current l.first u → Reads p rt locals current l.second v →
    Numbers.Reads Numbers.nat MpzGhost.ofExtent m u a →
    Numbers.Reads Numbers.nat MpzGhost.ofExtent m v b →
    ∀ latest, ∃ w final, out.holds final result w ∧ ∃ tr,
      Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing i.function (l.tail ty) .stop locals latest current) tr
        (.returning w .stop final)

/-- A real execution from function entry up to the last numerical call.
Both numbers are interpreted in the original memory, and both words are
still available in the frame reached by the preparatory statements. -/
def PreparedFrom (i : Closing.Input) (l : Layout) (ty : Clight.CType) (a b : Nat)
    (xs : List Value) (m caller : Memory.State) : Prop :=
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  ∃ locals temps initial current latest u v,
    Laws.Clight1FunctionEntry p rt i.function xs caller locals temps initial ∧
    Memory.ActiveLocals p rt locals caller current ∧
    Reads p rt locals current l.first u ∧ Reads p rt locals current l.second v ∧
    Numbers.Reads Numbers.nat MpzGhost.ofExtent m u a ∧
    Numbers.Reads Numbers.nat MpzGhost.ofExtent m v b ∧
    ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.calling (.internal i.function) xs .stop caller) tr
      (.executing i.function (l.tail ty) .stop locals latest current)

/-- A real execution from function entry up to the last numerical call.
Both numbers are interpreted in the original memory, and both words are
still available in the frame reached by the preparatory statements. -/
def Prepared (i : Closing.Input) (l : Layout) (ty : Clight.CType) (a b : Nat)
    (xs : List Value) (m : Memory.State) : Prop :=
  PreparedFrom i l ty a b xs m m

/-- Compose the prefix with a call that returns a represented value. -/
theorem Prepared.finish {xs : List Value} {m : Memory.State} {out : MemRep B} {result : B}
    (h : Prepared i l ty a b xs m) (done : Finishes i l ty a b out result) :
    Numbers.Returns i.program (chosenBase i.program MpzGhost.ofExtent) i.function xs m out result := by
  obtain ⟨_, _, _, _, latest, _, _, entry, frame, x, y, n, k, _, run⟩ := h
  obtain ⟨w, final, good, _, steps⟩ := done entry frame x y n k latest
  exact ⟨w, final, _, good, run.trans steps⟩

/-- The underlying arguments and the consumer of the result can lie
outside this worker. Keep their original heap in the execution prefix. -/
theorem startFrom {w : Value} {m caller : Memory.State} (ok : Checked i l ty fs)
    (value : l.setup.value b = b) (holds : l.setup.Holds m w a b)
    (kept : m.PreservesExistingBlocks caller)
    (front back : List Value) (left : l.arg.before.length = front.length)
    (right : l.arg.after.length = back.length) :
    PreparedFrom i l ty (l.pick a b) (l.pick b a) (front ++ w :: back) m caller := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have params : i.function.parameters = l.arg.before ++ (l.arg.argument, object) :: l.arg.after := by
    rw [ok.shape]
    rfl
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt i.function
    (front ++ w :: back) caller ok.distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member)))
    (by simp [params, left, right])
  have src := initialRead entry
    (params.symm ▸ Keep.middle (model := clightModel p rt) left l.arg.argument w l.arg.after back)
    (Setup.cast holds)
  obtain ⟨mem, latest, u, v, frame, x, y, nu, nv, pre, run⟩ :=
    prepareFrom (rest := l.tail ty) ok.ready ok.valid ok.initial holds kept entry src
  rw [value] at nv
  have use : ∃ u v, Reads p rt locals mem l.first u ∧ Reads p rt locals mem l.second v ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m u (l.pick a b) ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m v (l.pick b a) := by
    unfold Layout.first Layout.second Layout.pick
    split
    · exact ⟨_, _, y, x, nv, nu⟩
    · exact ⟨_, _, x, y, nu, nv⟩
  obtain ⟨_, _, first, second, n, k⟩ := use
  have label : i.function.body = .label l.arg.start (l.setup.statement l.arg (l.tail ty)) := by
    rw [ok.shape]
    rfl
  refine ⟨locals, ts, body, mem, latest, _, _, entry, frame, first, second, n, k,
    (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace :: pre,
    .cons (.internalFunction entry) ?_⟩
  rw [label]
  exact .cons .label run

/-- Project and prepare both operands in their emitted order. -/
theorem start {w : Value} {m : Memory.State} (ok : Checked i l ty fs)
    (value : l.setup.value b = b) (holds : l.setup.Holds m w a b)
    (front back : List Value) (left : l.arg.before.length = front.length)
    (right : l.arg.after.length = back.length) :
    Prepared i l ty (l.pick a b) (l.pick b a) (front ++ w :: back) m :=
  startFrom ok value holds (.refl m) front back left right

/-- Run the preparation, then invoke the operation proof on the same locals. -/
theorem total (ok : Checked i l ty fs) (a b : Nat)
    (value : l.setup.value b = b) (out : MemRep B) (result : B)
    (finish : Finishes i l ty (l.pick a b) (l.pick b a) out result) :
    Computes i l a b out result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  refine DirectCall.total ok.member ok.closed (inputs p rt l.arg l.setup a b)
    (fun _ _ h => h) out result ?_
  rintro call ⟨front, w, back, args, left, right, holds⟩
  rw [args]
  exact (start ok value holds front back left right).finish finish

end CertiLean.EmitC.NaturalOperands
