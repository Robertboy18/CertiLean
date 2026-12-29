/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Arithmetic
public import CertiLean.EndToEnd.Evaluation.CompareResult
public import CertiLean.EndToEnd.Evaluation.NumericField

/-!
# Returning the result of a binary numerical operation

The operands may be parameters or prepared locals. The caller frees its
frame after the actual header returns, keeping the numerical value of
the result even when the implementation retained an input.
-/

@[expose] public section

namespace CertiLean.EmitC.NumberOperation

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NumericField (Kind)

local notation "byte" => ScalarClight.uint8Type

/-- A single binary call, its assignment and the return of the local. -/
def tail (t : Test) (left right : Clight.Ident) (ty : Clight.CType) : Clight.Statement :=
  let call := t.call.call ty [object, object] [.variable left object, .variable right object]
  let dest := Clight.Expr.variable t.dst ty
  .sequence (.sequence (.sequence .skip call) (.assign dest (.tempVariable t.tmp ty)))
    (.sequence .skip (.return (some dest)))

/-- The local words still represent the operands from the original heap.
No ownership beyond the numerical input relation is required. -/
def Finishes {B : Type} (i : Closing.Input) (t : Test) (left right : Clight.Ident)
    (ty : Clight.CType) (kind : Kind) (a b : kind.type) (out : MemRep B) (result : B) : Prop :=
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  ∀ {xs m locals temps initial current u v},
    Laws.Clight1FunctionEntry p rt i.function xs m locals temps initial →
    Memory.ActiveLocals p rt locals m current →
    Reads p rt locals current left u → Reads p rt locals current right v →
    Numbers.Reads kind.codec MpzGhost.ofExtent m u a →
    Numbers.Reads kind.codec MpzGhost.ofExtent m v b →
    ∀ latest, ∃ w final, out.holds final result w ∧ ∃ tr,
      Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing i.function (tail t left right ty) .stop locals latest current) tr
        (.returning w .stop final)

variable {i : Closing.Input} {t : Test} {left right : Clight.Ident} {kind : Kind} {B : Type}

/-- Releasing two nested frames preserves every block needed by the
original caller or by a result freshly allocated by the header. -/
private theorem leaves {m caller body exit middle final : Memory.State}
    (outer : m.PreservesExistingBlocks caller) (inner : caller.PreservesExistingBlocks body)
    (first : Leaves caller body exit middle) (second : Leaves m caller middle final) :
    Leaves m body exit final := by
  refine ⟨second.frontier.trans first.frontier, ?_⟩
  intro block live
  exact (first.agrees block (live.imp (fun h => outer.validBlock h) id)).trans
    (second.agrees block (live.imp id (fun h p => h (inner.validBlock p))))

/-- Return an arithmetic result into a possibly enclosing caller. The
header may adjust a reference count in the original heap, but cannot
touch the local blocks of either frame. -/
theorem returnArithmetic {callee : Clight.Function}
    {a b answer : kind.type} {m caller current initial : Memory.State} {xs locals temps u v}
    (names : (i.program.input.definitions.map Prod.fst).Nodup)
    (member : (t.dec, .function (.internal callee)) ∈ i.program.input.definitions)
    (absent : t.dec ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (t.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (ret : i.function.returnType = object)
    (abi : fundefType (.internal callee) =
      .function [object, object] object Clight.defaultCallingConvention)
    (enter : m.PreservesExistingBlocks caller)
    (entry : Laws.Clight1FunctionEntry i.program (chosenBase i.program MpzGhost.ofExtent)
      i.function xs caller locals temps initial)
    (frame : Memory.ActiveLocals i.program (chosenBase i.program MpzGhost.ofExtent)
      locals caller current)
    (first : Reads i.program (chosenBase i.program MpzGhost.ofExtent) locals current left u)
    (second : Reads i.program (chosenBase i.program MpzGhost.ofExtent) locals current right v)
    (x : Numbers.Reads kind.codec MpzGhost.ofExtent m u a)
    (y : Numbers.Reads kind.codec MpzGhost.ofExtent m v b)
    (run : Arithmetic.Outcome i.program callee [u, v] m current kind.codec answer)
    (latest : TempEnvironment (clightModel i.program (chosenBase i.program MpzGhost.ofExtent))) :
    let p := i.program
    let rt := chosenBase p MpzGhost.ofExtent
    ∃ final w, caller.PreservesBlocksOutside m.validBlock final ∧
      CastedValue (clightModel p rt) object w ∧
      (∀ later, Leaves m caller final later →
        (Numbers.output kind.codec MpzGhost.ofExtent).holds later answer w) ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing i.function (tail t left right object) .stop locals latest current) tr
        (.returning w .stop final) := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  obtain ⟨_, lx, rx⟩ := first
  obtain ⟨_, ly, ry⟩ := second
  have passed : EvalExprList (clightModel p rt) locals latest current
      [.variable left object, .variable right object] [object, object] [u, v] :=
    .cons (.lvalue (.local lx) rx) ((NumericField.canonical (k := kind) x).cast_eq _)
      (.cons (.lvalue (.local ly) ry) ((NumericField.canonical (k := kind) y).cast_eq _) .nil)
  obtain ⟨exit, w, kept, cast, post, resume⟩ := run
  let out := fun final w => CastedValue (clightModel p rt) object w ∧
    ∀ later, Leaves m caller final later →
      (Numbers.output kind.codec MpzGhost.ofExtent).holds later answer w
  obtain ⟨final, result, preserve, output, _, steps⟩ := DirectCall.finish (l := t.call)
    (owned := m.validBlock) (out := out) entry (.pointer _ _) ret.symm names member absent abi
    dst passed (fun _ h => enter.validBlock h) frame.allocated (frame.preserved.outside _)
    ⟨exit, w, kept, cast, fun _ first =>
      ⟨cast, fun _ second => post _ (leaves enter frame.preserved first second)⟩, resume⟩
  exact ⟨final, result, preserve, output.1, output.2, _, .cons .sequence <| .cons .sequence <|
    .cons .sequence <| .cons .skipSequence steps⟩

/-- Execute the same binary call sequence for unsigned and signed numbers. -/
theorem arithmetic {callee : Clight.Function}
    (names : (i.program.input.definitions.map Prod.fst).Nodup)
    (member : (t.dec, .function (.internal callee)) ∈ i.program.input.definitions)
    (absent : t.dec ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (t.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (ret : i.function.returnType = object)
    (abi : fundefType (.internal callee) =
      .function [object, object] object Clight.defaultCallingConvention)
    (a b : kind.type) (view : B → kind.type) (inj : Function.Injective view) (result : B)
    (execute : ∀ {vs m current}, Numbers.Args kind.codec MpzGhost.ofExtent m vs [a, b] →
      m.PreservesExistingBlocks current →
      Arithmetic.Outcome i.program callee vs m current kind.codec (view result)) :
    Finishes i t left right object kind a b
      (DirectCall.projected (Numbers.output kind.codec MpzGhost.ofExtent) view inj) result := by
  intro xs m locals temps initial current u v entry frame first second x y latest
  have run := execute (vs := [u, v]) (.cons x (.cons y .nil)) frame.preserved
  obtain ⟨final, w, _, _, read, tr, steps⟩ := returnArithmetic (t := t) (kind := kind)
    (left := left) (right := right) names member absent dst ret abi (.refl m)
    entry frame first second x y run latest
  exact ⟨w, final, read _ ⟨rfl, fun _ _ => .refl _ _⟩, tr, steps⟩

/-- The signed comparison reads both integers in the same extended memory. -/
theorem signedComparison {c : Contract.NatComparison} {ids : NatCompareClight.Identifiers}
    (domain : c.domain = .int)
    (test : CompareBranch.Valid i.program i.function t c ids)
    (ret : i.function.returnType = byte)
    (a b : Int) (result : Bool) (eqn : c.test a b = result) :
    Finishes i t left right byte .integer a b BinaryTest.answer result := by
  let rt := chosenBase i.program MpzGhost.ofExtent
  have scalar : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  intro xs m locals temps initial current u v entry frame first second x y latest
  have stable : ∀ {w n}, Numbers.Reads Numbers.int MpzGhost.ofExtent m w n →
      BinaryTest.Stable c m w n := by
    intro w n h later kept
    rw [domain]
    exact (h.preserved Numbers.extent.framed kept).value
  obtain ⟨final, _, tr, steps⟩ := Test.finish test scalar (Code.registry _ _)
    (stable x) (stable y) entry frame ret first second latest
  rw [eqn] at steps
  exact ⟨_, final, rfl, tr, steps⟩

end CertiLean.EmitC.NumberOperation
