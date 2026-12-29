/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareResult
public import CertiLean.EndToEnd.Evaluation.NaturalFields

/-!
# Comparing a numerical constructor field with a literal

Run the getter on a live object, then compare the word at its checked
offset with a tagged constant. Reading the field does not require a retain.
-/

@[expose] public section

namespace CertiLean.EmitC.CompareField

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement Contract
open NatCompareClight (Identifiers)
open CompareBranch

local notation "byte" => ScalarClight.uint8Type
local notation "getField" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet

/-- A projection and an immediate test of its result. -/
structure Layout where
  field : NumericField.Layout
  predicate : Predicate

/-- The getter, literal constructor and comparison are all calls in the
same function. Their three assignments have distinct destinations. -/
def Layout.function (l : Layout) : Clight.Function where
  returnType := byte
  callingConvention := Clight.defaultCallingConvention
  parameters := l.field.function.parameters
  variables := [(l.field.dst, object), (l.predicate.lit.dst, object), (l.predicate.test.dst, byte)]
  temporaries := [(l.predicate.test.tmp, byte), (l.predicate.lit.tmp, object), (l.field.tmp, object)]
  body := .label l.field.start <| l.field.setup (l.predicate.statement l.field.dst)

/-- Recover a candidate layout. The statement equality verifies the
field index, operand order and literal against the generated caller. -/
def inspect (fn : Clight.Function) (arg index : Nat) (left : Bool) : Option Layout := do
  let some base := Keep.inspect fn arg true | none
  let [(x, _), (y, _), (dst, _)] := fn.variables | none
  let [(tmp, _), (u, _), (v, _)] := fn.temporaries | none
  let .label _ (.sequence _ (.sequence
    (.sequence (.sequence _ (.call _ _ [.constInt value _])) _)
    (.sequence (.sequence (.sequence _ (.call _ (.variable dec _) _)) _) _))) := fn.body | none
  if h : index < 256 then
    return ⟨⟨base.before, base.argument, base.after, base.start, x, v, ⟨index, h⟩⟩,
      ⟨⟨u, y, value⟩, ⟨dec, tmp, dst⟩, left⟩⟩
  none

/-- The getter has a Clight implementation in the inline header.
Every internal helper reachable from these three calls is checked. -/
structure Checked (i : Closing.Input) (l : Layout) (c : NatComparison)
    (ids : Identifiers) : Prop where
  shape : i.function = l.function
  distinct : ((l.function.parameters ++ l.function.variables).map Prod.fst).Nodup
  byval : (l.function.parameters.map Prod.snd).all byValue = true
  inline : i.inlineClosure = true
  getter : getField ∉ (l.function.parameters ++ l.function.variables).map Prod.fst
  test : l.predicate.Valid i.program l.function l.field.dst c ids
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: l.predicate.test.dec ::
    ids.compare :: (Literal.helpers ++ NumericField.helpers)) = true

/-- Load the field in the fresh local frame and return the resulting comparison byte. -/
theorem executes {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers}
    {rt : Interface} {m : Memory.State} {b : Block} {v : Value} {n : Nat}
    (ok : Checked i l c ids)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (holds : NumericField.Holds .natural m b l.field.field v n)
    (front back : List Value)
    (left : l.field.before.length = front.length) (right : l.field.after.length = back.length) :
    ∃ final tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
      (.calling (.internal i.function) (front ++ .pointer b .zero :: back) .stop m) tr
      (.returning (.int (l.predicate.eval c n).toUInt8.toUInt32) .stop final) := by
  rw [ok.shape]
  let p := i.program
  let fn := l.function
  let args := front ++ Value.pointer b .zero :: back
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt fn args m ok.distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member)))
    (by simp [fn, Layout.function, NumericField.Layout.function, args, left, right])
  have arg := initialRead entry
    (Keep.middle (model := clightModel p rt) left l.field.argument (.pointer b .zero) l.field.after back)
    (fun _ => rfl)
  obtain ⟨_, latest, frame, field, _, _, prefixSteps⟩ :=
    l.field.prepare (rest := l.predicate.statement l.field.dst) ok.inline ok.getter
      (List.mem_append_right _ (.head _)) holds entry (.ofEntry entry) arg ts
  have stable : BinaryTest.Stable c m v n := by
    intro t h
    rw [ok.test.domain]
    change (MpzGhost.ofExtent.natOf t v).map Int.ofNat = some _
    rw [show MpzGhost.ofExtent.natOf t v = some n from
      (holds.number.preserved Tactic.Header.Inline.Numbers.extent.framed h).value]
    rfl
  obtain ⟨final, _, tr, steps⟩ := Predicate.execute ok.test scalar contracts stable entry frame
    rfl field latest
  exact ⟨final, _, .cons (.internalFunction entry) (.cons .label (prefixSteps.trans steps))⟩

open Tactic.Header.Inline

/-- Only the selected object word must represent the projected natural.
The other arguments, including erased positions, can vary independently. -/
def Computes (i : Closing.Input) (l : Layout) (n : Nat) (result : Bool) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((NumericField.inputs i.program rt l.field .natural n).atCalls fun _ _ h => h)
    (BinaryTest.answer.outputs i.program rt) (fun _ => result)

/-- The byte returned on every represented call is the source predicate. -/
theorem total {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers}
    (ok : Checked i l c ids) (n : Nat) (result : Bool) (eqn : l.predicate.eval c n = result) :
    Computes i l n result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have layer : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  refine DirectCall.total ok.member ok.closed (NumericField.inputs p rt l.field .natural n)
    (fun _ _ h => h) BinaryTest.answer result ?_
  rintro call ⟨front, b, back, v, args, left, right, holds⟩
  obtain ⟨final, tr, run⟩ := executes ok layer (Code.registry _ _) holds front back left right
  rw [← args, eqn] at run
  exact ⟨_, final, tr, rfl, run⟩

/-- A quotient has at least one representative. All its representatives
must yield the same source answer, even if their internal fields differ. -/
def Covers {A : Sort u} {B : Sort v} (i : Closing.Input) (l : Layout)
    (pack : B → A) (project : B → Nat) (x : A) (result : Bool) : Prop :=
  (∃ b, pack b = x) ∧ ∀ b, pack b = x → Computes i l (project b) result

/-- Transport the predicate along a surjection onto the source type. -/
theorem covers {A : Sort u} {B : Sort v} {i : Closing.Input} {l : Layout}
    (pack : B → A) (onto : Function.Surjective pack) (project : B → Nat)
    (spec : A → Bool) (x : A)
    (calls : ∀ b, Computes i l (project b) (spec (pack b))) :
    Covers i l pack project x (spec x) := by
  exact ⟨onto x, fun b eq => eq ▸ calls b⟩

end CertiLean.EmitC.CompareField
