/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Rows.NatArithLeaf
import CertiLeanTest.Header.NatArithRun

/-!
# The call premises of an extern `let` of `Nat.add` under the covered fact with big-number leaves

Scope: `Tactic.Header.NatArithRun.leafCovered_primLet` and `prim_leafPremises` at `Nat.add`, at
`fullAddProgram`, the runtime `routeRuntime` and the route ghost
`MpzGhost.withWord entry entryHeap`.

* `natAdd_leafCalls`: for every module that declares no name whose canonical name is `Nat.add`,
  every owned locals and every frame, the premises `noBody` and `calls`
  of `CoveredLeafReady.primLet` hold at `Nat.add` and the function map
  `functions .add (clight1NatAddFunction pointer ids)`, at the further premise `MpzTied` of the
  route ghost (the tie that always holds beside it). The premise `returns` is
  `natAdd_returns`.
* `natAdd_leafCalls_empty`: its calls at the empty module, the headroom 0, no owned locals and the
  empty frame.
* `natAdd_leafPremises`: the premises `resultTyped`, `prim`, `grows` and `resultBoxed` of
  `CoveredLeafReady.primLet` at `Nat.add` and a `let` of type `tobj`
  (`Tactic.Header.NatArithRun.prim_leafPremises`).
* `natAdd_leafExterns`: the extern check `leafExtern` of every profile and every call table over
  that function map is `LeafExternsChecked` at the same premise
  (`Tactic.Header.NatArithRun.leafExtern_checked` at the one operation `Nat.add`, whose premise
  `ops` is `functions_lookup`).
* `natAdd_selectedExterns`: the same at `sliceProgram .add`, the map `selectedFunctions [.add]`
  and a runtime with the data rules of `DataRuntime base` and the contracts at the route ghost
  (`Tactic.Header.NatArithRun.selectedFunctions_ops`, `contractLayer_extend_includes`).
-/

namespace CertiLeanTest.Header.NatArithLeaf

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.NatArithRun
open CertiLean.EmitC.NatAddClight (clight1NatAddFunction)
open CertiLeanTest.Header.NatArithBig (fullAddProgram ids pointer)
open CertiLeanTest.Header.NatArithRun
  (routeRuntime natAdd_returns sliceProgram slice_sliceProgram)

/-- **The call premises of an extern `let` of `Nat.add`.** At `fullAddProgram` and
`routeRuntime base entry entryHeap`, for every module `P` that declares no name whose canonical
name is `Nat.add`, the owned locals `owned` and the frame `frame`: no declaration of `P` named
`Nat.add` has a body, and, at every `headroom` with room above the count 1, the typed calls of
`Nat.add` run `lean_nat_add` under the counts, `LeafCovered` and
`MpzTied (MpzGhost.withWord entry entryHeap) entry`. -/
theorem natAdd_leafCalls (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, CertiLean.Source.canonical d.name ≠ ``Nat.add)
    (owned : List Lean.FVarId) (frame : List CertiLean.Runtime.Value) {headroom : Nat} :
    (∀ d ∈ P, d.name = ``Nat.add → ∀ body, d.value ≠ .code body) ∧
      (1 + headroom < 2 ^ 31 → ∀ arguments state finalState result,
        typedCalls P CertiLean.Source.Model.prim ``Nat.add arguments state finalState result →
          ModuleCallRunAt (WithCounts headroom fun allocation state memory =>
              CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state ∧
                MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
                  True)
            fullAddProgram (routeRuntime base entry entryHeap) projectionIds P
            (functions .add (clight1NatAddFunction pointer ids)) ``Nat.add arguments state
            finalState result) :=
  leafCovered_primLet (op := .add) (Or.inl rfl) (natAdd_returns base entry entryHeap)
    (tie := fun _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    undeclared rfl owned frame

/-- The calls of `natAdd_leafCalls` at the empty module, the headroom 0, no owned locals and the
empty frame. -/
theorem natAdd_leafCalls_empty (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers) :
    ∀ arguments state finalState result,
      typedCalls [] CertiLean.Source.Model.prim ``Nat.add arguments state finalState result →
          ModuleCallRunAt (WithCounts 0 fun allocation state memory =>
              CertiLean.Runtime.LeafCovered (([] : List Lean.FVarId).filterMap state.read ++ [])
                  state ∧
                MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
                  True)
            fullAddProgram (routeRuntime base entry entryHeap) projectionIds []
            (functions .add (clight1NatAddFunction pointer ids)) ``Nat.add arguments state
            finalState result :=
  (natAdd_leafCalls base entry entryHeap projectionIds (fun _ member => by cases member) [] []).2
    (by decide)

/-- **The step premises of an extern `let` of `Nat.add`.** At a `let` of type `tobj`, at every
local `id` of every context and every module `P`: `prim_leafPremises` at `Nat.add`. -/
theorem natAdd_leafPremises (context : CertiLean.EmitC.Direct.Context) (id : Lean.FVarId)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) :
    (∀ arguments state finalState result,
      CertiLean.Source.Model.prims.call ``Nat.add arguments state finalState result →
        ModuleResultTyped P ``Nat.add result →
          GeneratedValueType result Lean.Compiler.LCNF.ImpureType.tobject) ∧
      (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          CertiLean.Source.Model.prims.call ``Nat.add values state finalState result →
            CertiLean.Source.Model.Prim ``Nat.add values state finalState result ∧
              ¬ (finalState = state ∧ values = [result])) ∧
      (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          CertiLean.Source.Model.prims.call ``Nat.add values state finalState result →
            (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
              ∃ n, (finalState, result) =
                state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)) ∧
      ∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
        (scalar : CertiLean.Runtime.Scalar),
        CertiLean.Source.Model.prims.call ``Nat.add values state finalState (.scalar scalar) →
          ScalarLocal context id :=
  prim_leafPremises (op := .add) (Or.inl rfl) rfl
    (CertiLean.EmitC.Direct.ofImpureType_of_isObjectType _ rfl) context id P

/-- **The extern check of the leaf `let`s at `Nat.add`.** At `fullAddProgram` and
`routeRuntime base entry entryHeap`, for every module `P` that declares no name whose canonical
name is `Nat.add`, every profile and every call table over
`functions .add (clight1NatAddFunction pointer ids)`: `leafExtern` is `LeafExternsChecked` at
`MpzTied (MpzGhost.withWord entry entryHeap) entry` beside the tie that always holds. -/
theorem natAdd_leafExterns (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, CertiLean.Source.canonical d.name ≠ ``Nat.add)
    {runtimeHeader : CertiLean.EmitC.Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile :
      BodyProfile fullAddProgram (routeRuntime base entry entryHeap) projectionIds runtimeHeader
        primitives)
    (module : BodyModule fullAddProgram (functions .add (clight1NatAddFunction pointer ids)))
    (directContext : CertiLean.EmitC.Direct.Context) (caller : Clight.Function) :
    LeafExternsChecked fullAddProgram (routeRuntime base entry entryHeap) projectionIds primitives
      directContext caller P (functions .add (clight1NatAddFunction pointer ids))
      (fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧ True)
      (leafExtern profile module P directContext caller) :=
  leafExtern_checked (tie := fun _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ lookup => ⟨.add, Or.inl rfl, (functions_lookup lookup).1,
      (functions_lookup lookup).2 ▸ natAdd_returns base entry entryHeap, undeclared⟩)
    profile module directContext caller

/-- The runtime of the data rules over `base` at `sliceProgram .add` and `projectionIds`, with the
contracts of `Contract.NatArith.family` and then those of the layer at the route ghost
`MpzGhost.withWord entry entryHeap` (the shape of `EndToEnd.headerNatArithRuntime`). -/
noncomputable abbrev selectionRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers) : Interface :=
  ContractLayer.extend
    (CertiLean.Tactic.Header.NatArithRun.extend
      (DataRuntime base (sliceProgram .add) projectionIds) (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- **The extern check of the leaf `let`s at the selection of `Nat.add`, at a runtime with the
data rules and the contracts.** At `sliceProgram .add` and `selectionRuntime base entry entryHeap
projectionIds`, which keeps the data rules of `DataRuntime base` and includes the contracts at the
route ghost (`contractLayer_extend_includes`), for every module `P` that declares no name whose
canonical name is `Nat.add`, every profile and every call table over `selectedFunctions [.add]`:
`leafExtern` is `LeafExternsChecked` at `MpzTied (MpzGhost.withWord entry entryHeap) entry` beside
the tie that always holds (`leafExtern_checked`, whose premise `ops` is `selectedFunctions_ops` at
`slice_sliceProgram .add`). -/
theorem natAdd_selectedExterns (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, CertiLean.Source.canonical d.name ≠ ``Nat.add)
    {runtimeHeader : CertiLean.EmitC.Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile :
      BodyProfile (sliceProgram .add) (selectionRuntime base entry entryHeap projectionIds)
        projectionIds runtimeHeader primitives)
    (module : BodyModule (sliceProgram .add) (selectedFunctions [.add]))
    (directContext : CertiLean.EmitC.Direct.Context) (caller : Clight.Function) :
    LeafExternsChecked (sliceProgram .add) (selectionRuntime base entry entryHeap projectionIds)
      projectionIds primitives directContext caller P (selectedFunctions [.add])
      (fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧ True)
      (leafExtern profile module P directContext caller) :=
  have includes := contractLayer_extend_includes
    (DataRuntimeIncludes.dataRuntime base (sliceProgram .add) projectionIds)
    (MpzGhost.withWord entry entryHeap)
  leafExtern_checked (tie := fun _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (selectedFunctions_ops (by decide)
      (fun _ mem => by obtain rfl := List.mem_singleton.mp mem; exact slice_sliceProgram .add)
      includes.1.isScalar includes.2.1 includes.2.2 (MpzGhost.withWord_framed entry entryHeap)
      (fun d inP _ mem => by obtain rfl := List.mem_singleton.mp mem; exact undeclared d inP))
    profile module directContext caller

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natAdd_leafCalls natAdd_leafCalls_empty natAdd_leafPremises natAdd_leafExterns
  natAdd_selectedExterns

end CertiLeanTest.Header.NatArithLeaf
