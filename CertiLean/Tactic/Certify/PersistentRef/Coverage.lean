/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Family
import all CertiLean.Source.Claim.CallFamily

/-! # Dispatching both forms of scheduled reference access

The public source keeps every ordinary table operation. Only the body
checker's dispatch filters the ordinary reference family. At a shared
symbol, a proof of coverage supplies every original step to the checker.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef.Scheduled

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef
open CertiLean.Source.Model (ForeignAnswers RuntimeTable CallFamily RefOp)
open CheckedTable

variable {input : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {apply : Application}
  {gives : ForeignAnswers} {codes : Name → Value}
  {ghost : MpzGhost} {rt : Runtime.Interface} {initial : BlockAllocation}

/-- Ordinary witnesses still recognize every family other than references. -/
def keep : CallFamily → Bool
  | .fixed .refs => false
  | _ => true

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The operation names do not overlap other families or intrinsic calls. -/
theorem selection :
    File.Selection disjoint (family gives) keep := by
  constructor
  intro op
  have apart : op.name ∉ intrinsic := by
    cases op with
    | make k => cases k <;> decide +kernel
    | _ => decide +kernel
  refine .inr ⟨BodyFrame.family_mem (.fixed .refs) op, apart, ?_⟩
  intro kind kept x
  cases kind with
  | fixed k =>
    intro same
    rcases RuntimeTable.same_table_of_name (a := .refs) (x := op)
      (b := k) (y := x) same with rfl | ⟨h, _⟩ | ⟨h, _⟩
    · cases kept
    · cases h
    · cases h
  | foreign row => exact Source.Model.CallFamily.distinct .refs op row

/-- Include every ordinary execution at each shared name under precisely
the supplied scheduling predicate. -/
theorem covers (layout : file.Layout disjoint value) :
    Covers (family gives) (((file.base value apply).withPartialApply file.globals).withTables gives) := by
  intro op args s t v called
  apply Or.inl
  refine Source.Model.FamilyOp.step_of_withTables ⟨.fixed .refs, op⟩ rfl ?_ called
  intro args s t v ordinary
  change ((Source.Model.primsAt file.smallTags).withWarmCells
    (file.stored value)).call op.name args s t v at ordinary
  have listed : op.name ∈ CertiLean.Runtime.Primitives.tableNames :=
    BodyFrame.family_mem (.fixed .refs) op
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.unstored op.name listed)] at ordinary
  exact Source.Model.Prim.not_of_not_mem
    (CertiLean.Runtime.Primitives.notMem_primNames_of_mem_tableNames listed)
    (vs := args) (s := s) (s' := t) (r := v) ordinary

/-- Use the ABI checked in the actual C translation unit. The covering
proof carries all original table calls into each recursive frame. -/
theorem provides (framed : ghost.Framed) [ghost.headed.Route initial]
    (layout : file.Layout disjoint value) (survives : file.need.survives = true)
    (defined : TablesDefined file.need input.program file.excluded)
    (usual : ContractLayer.IncludesOf (routeTableEntries gives) rt ghost.headed)
    (contracts : ContractLayer.IncludesOf (entries gives) rt ghost.headed) :
    file.Provides (family gives) (familyBindings input.program) value apply rt gives codes
      (Along (RouteTie file.need codes (RouteStrings input.program) ghost.headed initial)) := by
  intro member found caller current
  refine (covers (apply := apply) layout).provides (frame := current)
    (definitions := input.program.input.definitions) input.contains.nodup ?_ ?_ ?_ ?_
  · exact fun h => mem_of_functionAt h
  · exact fun h => mem_of_functionAt h
  · intro op _ typed _ _ _ v step
    have object := (familyFrame step).2
    cases v with
    | heap => exact .heap _ _ typed
    | tagged => exact .tagged _ _ typed
    | scalar => exact object.elim
  · intro p closed
    refine TableCallsRefineAt.of_runs (q := p) (fun op => (Contract.RefCell.entry op).fundef)
      (fun op => (Contract.RefCell.entry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
      (fun _ _ _ _ _ step => (familyFrame step).1) (fun _ _ _ _ _ => id)
      ?_ closed ?_
    · rcases defined.runtimeCalls (.fixed .refs) with none | yes
      · intro op id fn named member
        exact absurd member (not_mem_of_definesAny none
          (List.mem_map_of_mem (f := RefOp.symbol) op.mem_all) named)
      · exact CertiLean.EndToEnd.tableDefines .refs RefCall.callee defined.nodup yes
    · intro op _ _ _ _ _ _ _ _ _ step typed
      rcases step with ordinary | ⟨act, rfl, run⟩
      · unfold Contract.Entry.fundef
        rw [← CallFamily.besideEntry_external (kind := .fixed .refs) (entry := Contract.RefCell.entry)
          (gives := gives) (op := op)]
        have matched := ordinaryRefines (r := op) (base := initial) (gives := gives)
          (code := codes) (strings := RouteStrings input.program)
          (ids := Program.GeneratedMainInlineHeader.identifiers.projection) framed survives ordinary
        exact (matched.externalCallRunAt usual (ordinary_mem op) typed).fundefCallRunAt _ _
      · exact ((scheduledRefines (base := initial) framed survives run).externalCallRunAt contracts
          (entry_mem act) typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.PersistentRef.Scheduled
