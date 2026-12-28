/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.FloatText.Result
public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Simulation.Concrete.Call.TableCalls

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The checked formatter declarations

Each enabled precision uses its declared C parameter type and symbol.
The new table is disjoint from the original primitive and runtime calls.
The proof extends the counted heap for every possible contract outcome.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatText

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header.Inline

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- Neither formatter is provided by the ordinary counted route. -/
theorem outside (f : Floats.Format) :
    name f ∉ Source.primNames ∧ name f ∉ CertiLean.Runtime.Primitives.tableNames := by
  cases f <;> decide +kernel

/-- The declarations in the selected subset of the table. -/
def declarations (a : Answers) (used : Floats.Format → Bool) :
    List (Clight.Ident × Clight.GlobDef) :=
  (Floats.Format.all.filter used).map fun f =>
    (LP64ClightContext.sourceIdentifier (symbol f), .function (entry a f).fundef)

/-- A checked file need only provide the declarations it uses. -/
def bindings (a : Answers) (used : Floats.Format → Bool) :
    CheckedTable.Bindings Floats.Format where
  fundef f := if used f then some (entry a f).fundef else none
  resultScalar _ := none

/-- Each enabled declaration has its precise Clight signature in the file. -/
def Linked (program : CheckedProgram) (a : Answers) (used : Floats.Format → Bool) : Prop :=
  ∀ f, used f = true →
    (LP64ClightContext.sourceIdentifier (symbol f), .function (entry a f).fundef) ∈
      program.input.definitions

variable {a : Answers} {used : Floats.Format → Bool} {f : Floats.Format}

/-- A selected Clight function has the enabled precision's prototype. -/
theorem lookup {fn : Clight.Fundef} (found : (bindings a used).fundef f = some fn) :
    used f = true ∧ fn = (entry a f).fundef := by
  cases on : used f with
  | false => simp [bindings, on] at found
  | true => exact ⟨rfl, (Option.some.inj (by simpa [bindings, on] using found)).symm⟩

/-- Distinct precisions have distinct C symbols. -/
theorem symbol_inj {x y : Floats.Format} (same : symbol x = symbol y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd same (by decide +kernel)

/-- Resolving an actual declaration determines its prototype and supplies
the matching external contract. -/
theorem defines (f : Floats.Format) (id : Clight.Ident) (fn : Clight.Fundef)
    (resolved : LP64ClightContext.context.identifier (symbol f) = some id)
    (listed : (id, .function fn) ∈ declarations a used) :
    fn = (entry a f).fundef ∧ used f = true := by
  obtain ⟨other, mem, eq⟩ := List.mem_map.mp listed
  have ident : LP64ClightContext.sourceIdentifier (symbol f) = id := Option.some.inj resolved
  obtain ⟨same, body⟩ := Prod.mk.inj eq
  cases symbol_inj (LP64ClightContext.sourceIdentifier_injective (same.trans ident.symm))
  exact ⟨(Clight.GlobDef.function.inj body).symm, (List.mem_filter.mp mem).2⟩

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {base : BlockAllocation}
  {program : CheckedProgram} {runtime : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {context : Direct.Context} {caller : Clight.Function}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- Every non-shadowed call to one of the actual formatter declarations
executes using that declaration's contract and the caller's typed arguments. -/
theorem calls (framed : ghost.Framed)
    (contracts : ContractLayer.IncludesOf (entries a used) runtime ghost.headed)
    (closed : ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable (table a)).call Source.Model.enter Source.Model.leave
        name arguments state finalState result) :
    TableCallsRefineAt (table a) (WithCounts 0 (RouteTie need code strings ghost.headed base))
      program runtime ids P primitives context caller R (definitions := declarations a used) := by
  refine TableCallsRefineAt.of_runs (q := primitives)
    (fun f => (entry a f).fundef) (fun f => [f.type])
    (fun _ => ⟨_, _, rfl⟩) ?_ (fun _ _ _ _ _ => id)
    (fun f id fn resolved listed => (defines f id fn resolved listed).1) closed ?_
  · rintro _ _ _ _ _ ⟨_, _, rfl, _⟩ _
    rfl
  · intro f id fn resolved listed _ _ _ _ _ step type
    exact run framed (defines f id fn resolved listed).2 contracts step type

/-- The uniform proof for any checked caller and enabled subset. -/
theorem bindings_refine {gives : Source.Model.ForeignAnswers}
    {callee : JoinedCallee program runtime} (framed : ghost.Framed)
    (contracts : ContractLayer.IncludesOf (entries a used) runtime ghost.headed)
    (absent : ∀ f args s t v, ¬ primitives.call (name f) args s t v)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (linked : Linked program a used) :
    CheckedTable.Refines (bindings a used) (table a) program runtime ids P primitives gives callee
      (RouteTie need code strings ghost.headed base) (declarations a used) where
  nodup := nodup
  member := by
    intro f fn found
    obtain ⟨on, rfl⟩ := lookup found
    exact linked f on
  listed := by
    intro f fn found
    obtain ⟨on, rfl⟩ := lookup found
    apply List.mem_map_of_mem
    refine List.mem_filter.mpr ⟨?_, on⟩
    cases f <;> simp [Floats.Format.all]
  typed := by
    rintro _ _ typed _ _ _ _ ⟨_, _, _, rfl⟩
    exact .heap _ _ typed
  absent := fun f _ _ _ _ call => absent f _ _ _ _
    (CertiLean.Runtime.Primitives.call_of_notMem_tableNames (outside f).2 call)
  calls := fun _ closed => calls framed contracts closed

end CertiLean.CompCert.V318.Concrete.Runtime.FloatText
