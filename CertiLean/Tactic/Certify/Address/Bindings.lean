/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Call

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Util

/-!
# Exact prototype and checked call sites for the address external
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation

open CertiLean.Tactic.Header.Inline.ObjectBody (object size)

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The address observer cannot shadow any operation of the ordinary route. -/
theorem outside : ``ptrAddrUnsafe ∉ Source.primNames ∧
    ``ptrAddrUnsafe ∉ CertiLean.Runtime.Primitives.tableNames := by
  decide +kernel

/-- The LP64 external prototype emitted for the borrowed address read. -/
def prototype : Clight.Fundef :=
  .external (ToClight.externalFunction LP64ClightContext.context "lean_ptr_addr"
    (ToClight.externalSignature [object] size Clight.defaultCallingConvention))
    [object] size Clight.defaultCallingConvention

/-- The erased parameter has no C counterpart. The result must have the
actual unboxed USize type. -/
def bindings : CheckedTable.Bindings Unit where
  fundef _ := some prototype
  resultScalar _ := some ``USize

variable {p : Placement} {base initial : BlockAllocation} {need : RouteConfig}
  {codes : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {rt : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {gives : Source.Model.ForeignAnswers}
  {callee : JoinedCallee program rt}

/-- A borrowed read preserves every mutation and reference-count invariant. -/
theorem keepsInPlace (safe : primitives.KeepsInPlace) :
    (primitives.withTable (table p base)).KeepsInPlace := by
  refine CheckedTable.keepsInPlace safe ?_
  intro op args s t r step
  obtain rfl := unchanged (p := p) (base := base) step
  exact .refl _

/-- Only an actual external declaration of this signature can use the
placement. The operation refines at every changed caller frame. -/
theorem rules (fixed : base.Extends initial) (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (lookup : functionAt program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_ptr_addr") = some prototype)
    (contracts : ContractLayer.IncludesOf [entry p] rt ghost)
    (absent : ∀ args s t v, ¬ primitives.call ``ptrAddrUnsafe args s t v) :
    CheckedTable.Refines bindings (table p base) program rt ids P primitives gives callee
      (RouteTie need codes strings ghost initial) program.input.definitions := by
  have member : ∀ {op fn}, bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier ((table p base).symbol op), .function fn) ∈
        program.input.definitions := by
    intro _ _ same
    obtain rfl := Option.some.inj same
    exact mem_of_functionAt lookup
  refine ⟨nodup, member, member, ?_, ?_, ?_⟩
  · rintro op tp typed _ _ _ _ ⟨_, x, _, _, _, rfl⟩
    change tp = .const ``USize [] at typed
    subst tp
    exact .scalar (.usize x)
  · intro op args s t v called
    exact absent args s t v
      (CertiLean.Runtime.Primitives.call_of_notMem_tableNames outside.2 called)
  · intro R closed
    refine TableCallsRefineAt.of_runs (q := primitives.withTables gives) (fun _ => prototype)
      (fun _ => [object]) (fun _ => ⟨_, _, rfl⟩) ?_ (fun _ _ _ _ _ => id) ?_ closed ?_
    · intro op args s t result step
      obtain rfl := unchanged (p := p) (base := base) step
      exact fun _ => rfl
    · intro op identifier fn resolved listed
      obtain rfl := Option.some.inj resolved.symm
      exact Option.some.inj ((functionAt_of_mem nodup listed).symm.trans lookup)
    · exact fun _ _ _ _ _ _ _ _ _ _ step type => run fixed contracts step type

end CertiLean.CompCert.V318.Concrete.Runtime.Address
