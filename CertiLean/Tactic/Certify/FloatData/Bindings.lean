/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module


public import CertiLean.Tactic.Certify.FloatData.Call
public import CertiLean.Tactic.Certify.CheckedTable.Run

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Checking a file's array-data projection

The source declaration is not in the built-in tables. Its external
prototype must be present at the actual symbol in the emitted program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatData

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The projection has no other interpretation in the source tables. -/
theorem outside (op : Unit) : table.name op ∉ Source.primNames ∧
    table.name op ∉ CertiLean.Runtime.Primitives.tableNames := by
  cases op
  decide +kernel

/-- The added operation always returns an object. -/
def bindings : CheckedTable.Bindings Unit where
  fundef _ := some entry.fundef
  resultScalar _ := none

variable {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {base : BlockAllocation} [ghost.headed.Route base]
  {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {runtime : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {gives : Source.Model.ForeignAnswers}
  {callee : JoinedCallee program runtime}

/-- Resolve the C prototype using the program's definition table. Every
selected call then has the counted refinement, also in a recursive frame. -/
theorem rules (framed : ghost.Framed) (on : need.floats = true) (drops : need.drops = true)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (lookup : functionAt program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_data") = some entry.fundef)
    (contracts : ContractLayer.IncludesOf [entry] runtime ghost.headed)
    (absent : ∀ args s t v, ¬ primitives.call ``FloatArray.data args s t v) :
    CheckedTable.Refines bindings table program runtime ids P primitives gives callee
      (RouteTie need code strings ghost.headed base) program.input.definitions := by
  have member : ∀ {op fn}, bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier (table.symbol op), .function fn) ∈
        program.input.definitions := by
    intro _ _ same
    obtain rfl := Option.some.inj same
    exact mem_of_functionAt lookup
  refine ⟨nodup, member, member, ?_, ?_, ?_⟩
  · rintro op tp typed _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩
    exact .heap _ _ typed
  · intro op args s t v called
    exact absent args s t v
      (CertiLean.Runtime.Primitives.call_of_notMem_tableNames (outside op).2 called)
  · intro R closed
    refine TableCallsRefineAt.of_runs (q := primitives.withTables gives) (fun _ => entry.fundef)
      (fun _ => entry.spec.arguments) (fun _ => ⟨_, _, rfl⟩)
      (fun _ _ _ _ _ step => (frame step).1) (fun _ _ _ _ _ => id) ?_ closed ?_
    · intro op identifier fn resolved listed
      obtain rfl := Option.some.inj resolved.symm
      exact Option.some.inj ((functionAt_of_mem nodup listed).symm.trans lookup)
    · intro op _ _ _ _ _ _ _ _ _ step type
      exact run framed on drops contracts step type

end CertiLean.CompCert.V318.Concrete.Runtime.FloatData
