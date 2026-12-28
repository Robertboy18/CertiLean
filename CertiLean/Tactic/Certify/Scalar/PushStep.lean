/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushCall
public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# A writable binary64 table

The only extra call is the registered append. Its source step preserves
in-place annotations and its C execution preserves the route plus capacity
and ownership for whatever the next recursive call needs.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Source.Model.ScalarPush (Step)
open Contract (floatArrayPushEntry)

/-- A successful append changes the heap only by a scalar payload update,
or by decrementing a reference and allocating a counted object. -/
theorem changes {k : ScalarKind} {vs : List CertiLean.Runtime.Value}
    {s t : CertiLean.Runtime.State} {r : CertiLean.Runtime.Value} (step : Step k vs s t r) :
    s.TableStep t := by
  obtain ⟨a, o, cap, vals, x, _, live, _, data, act⟩ := step
  cases act with
  | reuse one _ =>
    refine .payload _ live (by rw [one]; nofun) ?_ ?_
    · intro _ _ _; rw [data]; nofun
    · intro _; rw [data]; nofun
  | move _ _ dec => exact .trans (.decrement dec) (.allocate _ _ (by nofun))

/-- Compiled append returns a heap object and never a scalar value. -/
def bindings : CheckedTable.Bindings Unit where
  fundef _ := some floatArrayPushEntry.fundef
  resultScalar _ := none

variable {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {ghost : MpzGhost} {base : BlockAllocation} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {runtime : Runtime.Interface}

/-- Suffixes retain the ordinary invariants and the extra buffer facts. -/
theorem steps (framed : ghost.Framed) :
    KeepsRouteStep need.scalars ids code (Invariant need code strings ghost base) :=
  (RouteTie.step framed).and (storageKeeps .float ids code).step

/-- Check the concrete symbol in the emitted definitions, then interpret
the matching call under the usual source tables and the selected answers. -/
theorem refines {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {gives : Source.Model.ForeignAnswers} {callee : JoinedCallee program runtime}
    (reads : need.floats = true) (framed : ghost.Framed)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (lookup : functionAt program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_push") = some floatArrayPushEntry.fundef)
    (included : ContractLayer.IncludesOf [floatArrayPushEntry] runtime ghost)
    (outside : ∀ op, floatTable.name op ∉ CertiLean.Runtime.Primitives.tableNames)
    (absent : ∀ args s t v, ¬ primitives.call ``FloatArray.push args s t v) :
    CheckedTable.Refines bindings floatTable program runtime ids P primitives gives callee
      (Invariant need code strings ghost base) program.input.definitions := by
  have member := mem_of_functionAt lookup
  have present : ∀ {op fn}, bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier (floatTable.symbol op), .function fn) ∈
        program.input.definitions := by
    intro _ _ eq
    obtain rfl := Option.some.inj eq
    exact member
  refine ⟨nodup, present, present, ?_, ?_, fun _ closed =>
    calls reads framed nodup lookup included closed⟩
  · rintro op tp typed _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, act⟩
    cases act <;> exact .heap _ _ typed
  · intro op args s t v h
    apply absent args s t v
    exact CertiLean.Runtime.Primitives.call_of_notMem_tableNames
      (function := ``FloatArray.push) (outside op) h

end CertiLean.Tactic.Certify.ScalarPush
