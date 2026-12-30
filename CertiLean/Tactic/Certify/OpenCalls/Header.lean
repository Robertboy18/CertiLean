/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.CheckedTable.Run
public import CertiLean.Contract.Exact.Counts
public import CertiLean.Tactic.Certify.Route.Arrays
public import CertiLean.EndToEnd.CalleeEntry
public import CertiLean.Contract.Rows.Strict

/-!
# Internal scalar operations in a file with imports

The lowering can replace a C prototype with a body from the header. Use the
actual body at every such call. The argument and result encodings come from
one description of the operation, independent of the calling function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Runtime.Header.Inline

/-- The same list of source values gives the same actual arguments at a fixed allocation. -/
theorem arguments_unique {a : BlockAllocation} {vs : List SourceValue} {xs ys : List Value}
    (left : a.ArgumentsRelation vs xs) (right : a.ArgumentsRelation vs ys) : xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons h _ ih =>
    cases right with
    | cons g rest => rw [h.target_unique g, ih rest]

/-- A header implementation with a proof for every input of its Lean type.
The input can encode any number of scalar arguments. -/
structure Header where
  function : Clight.Function
  Input : Type
  args : Input → List CertiLean.Runtime.Scalar
  result : Input → CertiLean.Runtime.Scalar
  scalar : Name
  typed : ∀ x, (result x).impureType = .const scalar []
  computes : ∀ (program : CheckedProgram) (rt : Runtime.Interface) (x : Input),
    Computes program rt function ((args x).map scalarValue) (scalarValue (result x))

namespace Header

/-- Bind the operation to the actual identifiers used by the header lowering. -/
def identifier := UIntHeaderClight.identifierOf LP64ClightContext.context

/-- The two distinct C parameters carry the two Lean Booleans. -/
theorem distinct : identifier "b1" ≠ identifier "b2" := by decide +kernel

/-- A strict binary Boolean operation evaluates both of its arguments. -/
def binary (op : Bool → Bool → Bool) (body : Clight.Ident → Clight.Ident → Clight.Ident →
    Clight.Function)
    (proof : ∀ {program : CheckedProgram} {runtime : Runtime.Interface} {a b : Clight.Ident},
      a ≠ b → ∀ tmp (x y : Bool), Computes program runtime (body a b tmp)
        [.int x.toUInt8.toUInt32, .int y.toUInt8.toUInt32] (.int (op x y).toUInt8.toUInt32)) :
    Header where
  function := body (identifier "b1") (identifier "b2") (identifier UIntHeaderClight.temporaryName)
  Input := Bool × Bool
  args p := [.uint8 p.1.toUInt8, .uint8 p.2.toUInt8]
  result p := .uint8 (op p.1 p.2).toUInt8
  scalar := ``UInt8
  typed _ := rfl
  computes _ _ p := proof distinct _ p.1 p.2

/-- The source step binds the complete argument list and leaves the state unchanged. -/
def Step (h : Header) (args : List SourceValue) (s t : CertiLean.Runtime.State)
    (v : SourceValue) : Prop :=
  t = s ∧ ∃ x, args = (h.args x).map CertiLean.Runtime.Value.scalar ∧ v = .scalar (h.result x)

/-- All existing blocks survive a header call, including the caller's
reserved blocks. The allocation can extend to account for the C frame. -/
theorem runs (h : Header)
    {need : RouteConfig} {codes : Name → Value} {strings : Prop} {ghost : MpzGhost}
    {entry : BlockAllocation} {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram} {rt : Runtime.Interface}
    {resultTyped : SourceValue → Prop} {args : List SourceValue} {s t : CertiLean.Runtime.State}
    {v : SourceValue} (framed : ghost.Framed) (step : h.Step args s t v) (type : resultTyped v) :
    FundefCallRunAt (WithCounts 0 (RouteTie need codes strings ghost entry)) program rt ids
      (.internal h.function) (h.function.parameters.map Prod.snd) resultTyped args s t v := by
  obtain ⟨rfl, x, rfl, rfl⟩ := step
  intro reserved a m words caller locals temps k tmp rel good valid vs _
  obtain rfl := arguments_unique vs (argumentsRelation_scalars a (h.args x))
  obtain ⟨later, kept, run⟩ := (h.computes program rt x).callReturn m
  obtain ⟨traces, steps⟩ := run caller tmp locals temps k
  obtain ⟨b, ext, _, related⟩ := rel.preserveTarget kept
  have tie := (RouteTie.step (projectionIds := ids) framed).preserveTarget rel ext kept good.2
  exact ⟨_, _, _, traces, steps, ext, kept.preservesReservedBlocks valid, related,
    ⟨good.1.preserveTarget rel ext kept, tie⟩, ⟨valueRelation_scalarValue _ _, trivial⟩, type⟩

end Header

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
