/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.DirectCall
public import CertiLean.EndToEnd.Claim.ComparisonHeader

/-!
# Compiled numerical predicates

A wrapper passes the final two arguments to a comparison and returns its byte.
The theorem checks the caller's code, the comparison and its helper functions
in the same program. It covers tagged and heap arguments, including aliases.
-/

@[expose] public section

namespace CertiLean.EmitC.BinaryTest

open Lean CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement Contract
open Tactic.Header.Inline.Numbers (Args Codec)
open NatCompareClight (Identifiers)

local notation "byte" => ScalarClight.uint8Type

/-- Names and arguments of a binary test in the emitted program. -/
structure Layout where
  ignored : List (Clight.Ident × Clight.CType)
  left : Clight.Ident
  right : Clight.Ident
  dec : Clight.Ident
  start : Clight.Ident
  dst : Clight.Ident
  tmp : Clight.Ident

/-- The final two parameters are passed to the callee in order. -/
def Layout.call (l : Layout) : DirectCall.Layout :=
  ⟨l.ignored ++ [(l.left, object), (l.right, object)], [l.left, l.right],
    l.dec, l.start, l.dst, l.tmp⟩

/-- The variables and the target signature, including the intermediate byte. -/
def Layout.function (l : Layout) : Clight.Function := l.call.function byte

/-- The complete local namespace. No local may hide the comparison. -/
def Layout.names (l : Layout) :=
  (l.function.parameters ++ l.function.variables).map Prod.fst

/-- Check all parameter positions and the whole function against the layout. -/
def Layout.Matches (l : Layout) (fn : Clight.Function) : Prop :=
  fn = l.function ∧ l.names.Nodup ∧ l.dec ∉ l.names ∧
    (fn.parameters.map Prod.snd).all byValue = true

/-- Read the candidate identifiers only. The caller must also prove `Layout.Matches`. -/
def inspect (fn : Clight.Function) : Option Layout := do
  let (y, _) :: (x, _) :: rest := fn.parameters.reverse | none
  let [(dst, _)] := fn.variables | none
  let [(tmp, _)] := fn.temporaries | none
  let .label start (.sequence (.sequence (.sequence _
    (.call _ (.variable dec _) _)) _) _) := fn.body | none
  return ⟨rest.reverse, x, y, dec, start, dst, tmp⟩

/-- A direct comparison can call an internal helper or an external
predicate. Both must preserve the caller's blocks and return its byte. -/
theorem compare {p : CheckedProgram} {rt : Interface} {l : Layout} {fn : Clight.Function}
    {callee : Clight.Fundef} {x y : Value} {m : Memory.State} {result : Bool}
    (shape : l.Matches fn) (names : (p.input.definitions.map Prod.fst).Nodup)
    (defined : (l.dec, .function callee) ∈ p.input.definitions)
    (abi : fundefType callee =
      .function [object, object] byte Clight.defaultCallingConvention)
    (left : CastedValue (clightModel p rt) object x)
    (right : CastedValue (clightModel p rt) object y)
    (front : List Value) (length : l.ignored.length = front.length)
    (run : ∀ body, m.PreservesExistingBlocks body → ∃ exit,
      body.PreservesExistingBlocks exit ∧ DirectCall.Resume p rt callee [x, y] body exit
        (.int result.toUInt8.toUInt32)) :
    ∃ final, m.PreservesExistingBlocks final ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) (front ++ [x, y]) .stop m) tr
        (.returning (.int result.toUInt8.toUInt32) .stop final) := by
  obtain ⟨rfl, distinct, absent, byval⟩ := shape
  have last : ParameterValueMember (model := clightModel p rt) l.right object y
      l.function.parameters (front ++ [x, y]) := by
    have same : (l.ignored ++ [(l.left, object)]).length = (front ++ [x]).length := by
      simp [length]
    have h := Keep.middle (model := clightModel p rt) same l.right y [] []
    change ParameterValueMember (model := clightModel p rt) l.right object y
      ((l.ignored ++ [(l.left, object)]) ++ [(l.right, object)]) ((front ++ [x]) ++ [y]) at h
    rw [List.append_assoc, List.append_assoc] at h
    exact h
  have pass : DirectCall.Passes p rt l.call.parameters (front ++ [x, y])
      l.call.operands [x, y] :=
    .cons (Keep.middle (model := clightModel p rt) length l.left x [(l.right, object)] [y])
      (.cons last .nil)
  have casts : ∀ v ∈ [x, y], CastedValue (clightModel p rt) object v := by
    intro v h
    rcases List.mem_cons.mp h with rfl | h
    · exact left
    · exact (List.mem_singleton.mp h).symm ▸ right
  have ready : l.call.Matches byte l.function := ⟨rfl, distinct, absent, byval⟩
  obtain ⟨final, v, kept, rfl, steps⟩ := DirectCall.executes
    (out := fun _ v => v = .int result.toUInt8.toUInt32)
    (owned := fun _ => False) (m := m) ready (.int _ _ _) names defined abi
    (by simp [Layout.call, length]) pass casts (fun _ h => h.elim)
    (fun body preserved => by
      obtain ⟨exit, ext, steps⟩ := run body preserved
      exact ⟨exit, _, ext.outside _, by cases result <;> intro <;> rfl,
        fun _ _ => rfl, steps⟩)
  exact ⟨final, kept.preservesExistingBlocks (fun _ _ h => h), steps⟩

/-- The numeral read by the runtime still has the same value when the
caller and its callees have allocated their local variables. -/
def Stable (c : NatComparison) (m : Memory.State) (v : Value) (a : Int) : Prop :=
  ∀ t, m.PreservesExistingBlocks t → c.domain.read MpzGhost.ofExtent t v = some a

/-- Run the compiler-generated wrapper. A nonempty prefix of ignored parameters
can include indices of dependent types. The comparison itself handles both fast
and big-number paths, and both reads may refer to the same object. -/
theorem executes {p : CheckedProgram} {rt : Interface} {l : Layout} {fn : Clight.Function}
    {c : NatComparison} {ids : Identifiers} {x y : Value} {a b : Int} {m : Memory.State}
    (shape : l.Matches fn) (slice : c.Slice p ids)
    (defined : (l.dec, .function (.internal
      (NatCompareClight.clight1DecFunction object ids))) ∈ p.input.definitions)
    (scalar : IsScalarRuntimeLayer.Includes rt) (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (first : Stable c m x a) (second : Stable c m y b)
    (front : List Value) (length : l.ignored.length = front.length) :
    ∃ final, m.PreservesExistingBlocks final ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) (front ++ [x, y]) .stop m) tr
        (.returning (.int (c.test a b).toUInt8.toUInt32) .stop final) := by
  apply compare shape slice.namesNodup defined rfl
    (NatComparison.cast_of_read (c := c) (first m (.refl m)))
    (NatComparison.cast_of_read (c := c) (second m (.refl m))) front length
  intro body preserved
  obtain ⟨exit, ext, run⟩ := NatComparison.dec_callReturn slice scalar contracts
    (x := x) (y := y) (a := a) (b := b) body
    (fun t h => first t (preserved.trans h)) (fun t h => second t (preserved.trans h))
  have word : Value.int (if c.test a b then 1 else 0) =
      .int (c.test a b).toUInt8.toUInt32 := by cases c.test a b <;> rfl
  rw [word] at run
  exact ⟨exit, ext, run⟩

open Tactic.Header.Inline

/-- The two inputs can be encoded together in one memory. Only the number
of earlier arguments matters, as the comparison never inspects them. -/
def inputs {A : Type} (p : CheckedProgram) (rt : Interface) (l : Layout)
    (e : Codec A) (a b : A) : Inputs Unit (ClightCall p rt) where
  Rep _ x := ∃ front args, x.arguments = front ++ args ∧ l.ignored.length = front.length ∧
    Args e MpzGhost.ofExtent x.memory args [a, b]
  covers _ := by
    obtain ⟨m, xs, _, args⟩ := Numbers.covers e Numbers.extent [a, b] Memory.empty
    let front := List.replicate l.ignored.length (Value.long 1)
    exact ⟨⟨front ++ xs, m, .stop⟩, front, xs, rfl, (List.length_replicate ..).symm, args⟩

/-- A decision uses the same two byte values as a Boolean. -/
def answer : MemRep Bool :=
  .scalar (fun b => .uint8 b.toUInt8) boolValue_injective

/-- The compiled function terminates on every call representing the two
numbers, with the exact byte selected by the source decision. -/
def Computes {A : Type} (i : Closing.Input) (l : Layout) (e : Codec A) (a b : A) (result : Bool) :
    Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt l e a b).atCalls fun _ _ h => h)
    (answer.outputs i.program rt) (fun _ => result)

/-- A complete certificate for the entry, the comparison wrapper and the
helpers reached in this particular translation unit. -/
structure Checked (i : Closing.Input) (l : Layout) (c : NatComparison)
    (ids : Identifiers) (functions : List Clight.Ident) : Prop where
  shape : l.Matches i.function
  slice : c.Slice i.program ids
  wrapper : (l.dec, .function (.internal
    (NatCompareClight.clight1DecFunction object ids))) ∈ i.program.input.definitions
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: functions) = true

/-- Use the same checked call graph for every input, and every representation
read by the numerical domain. The caller may choose a nontrivial continuation. -/
theorem total {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers} {fs}
    (ok : Checked i l c ids fs) {A : Type} (e : Codec A) (lift : A → Int)
    (read : ∀ m x, c.domain.read MpzGhost.ofExtent m x =
      (e.read MpzGhost.ofExtent m x).map lift)
    (a b : A) (result : Bool) (eqn : c.test (lift a) (lift b) = result) :
    Computes i l e a b result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have layer : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  refine DirectCall.total ok.member ok.closed (inputs p rt l e a b)
    (fun _ _ h => h) answer result ?_
  rintro x ⟨front, args, he, len, rep⟩
  obtain ⟨u, v, rfl, left, right⟩ := rep.pair
  obtain ⟨final, _, tr, run⟩ := executes ok.shape ok.slice ok.wrapper layer
    (Tactic.Header.Inline.Code.registry _ _) (x := u) (y := v)
    (a := lift a) (b := lift b) (m := x.memory)
    (fun t h => by rw [read, (left.preserved Numbers.extent.framed h).value]; rfl)
    (fun t h => by rw [read, (right.preserved Numbers.extent.framed h).value]; rfl) front len
  rw [← he, eqn] at run
  exact ⟨_, final, tr, rfl, run⟩

/-- Integers range over the whole of `Int`, including heap-allocated negatives. -/
theorem signed {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers} {fs}
    (ok : Checked i l c ids fs) (domain : c.domain = .int)
    (a b : Int) (result : Bool) (eqn : c.test a b = result) :
    Computes i l Numbers.int a b result :=
  total ok Numbers.int id (fun _ _ => by rw [domain, Option.map_id]; rfl) a b result eqn

/-- Naturals use the corresponding nonnegative integer comparison. -/
theorem natural {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers} {fs}
    (ok : Checked i l c ids fs) (domain : c.domain = .nat)
    (a b : Nat) (result : Bool) (eqn : Tactic.Header.NatCompare.natTest c a b = result) :
    Computes i l Numbers.nat a b result :=
  total ok Numbers.nat (fun n => n) (fun _ _ => by rw [domain]; rfl) a b result
    ((Tactic.Header.NatCompare.natTest_eq_test c a b).symm.trans eqn)

end CertiLean.EmitC.BinaryTest
