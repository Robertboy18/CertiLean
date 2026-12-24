/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.LeafCheck
import CertiLean.Contract.Rows.Nat.ArithClosure
import CertiLean.EndToEnd.Body.CoveredProfile

/-!
# The calls of the Nat arithmetic of `lean.h` under the covered fact with big-number leaves

The extern `let` of `CoveredLeafReady.primLet` asks two premises at the name of its extern:
no declaration of the module with that name has a body (`noBody`), and the typed calls of the
name are call runs under the counts, `LeafCovered` of the values of the owned locals and the
frame, and a further premise (`calls`). This module gives both, and the step premises, for every
operation of the Nat arithmetic of `lean.h`, at every name whose canonical name is the operation's
source name:

* `LeafCovered.allocateMPZ`: the allocation of the MPZ object of a number keeps `LeafCovered`
  at the same tokens (the fresh object has the count 1 and no token names it).
* `leafCovered_primLet`: for every operation `op` with a source step and every function that
  returns `op.apply a b` on the pairs of numbers that the ghost of the route reads, every module
  that declares no name with the canonical name `op.source`, and every tie with the laws of
  `clightCallRunAt_withCountsAnd`, the premises `noBody` and `calls` of
  `CoveredLeafReady.primLet` hold at the function map `functions op function`, at the further
  premise `MpzTied ghost entry` beside the tie: `callsRefineAt_prim_of` at
  `clightCallRunAt_withCountsAnd`, whose tie is `LeafCovered` (which reads only the source state,
  kept by a call that keeps it, and kept by the allocation of an MPZ object,
  `LeafCovered.allocateMPZ`) beside the tie, with the conjuncts reordered
  (`ClightCallRunAt.of_good`).

* `prim_natObject`: every source step of such a name is a step on two arguments whose result is
  an object, keeping the state or allocating one big number.
* `prim_leafPremises`: the premises `resultTyped`, `prim`, `grows` and `resultBoxed` of
  `CoveredLeafReady.primLet` at such a name in the source model, at every `let` whose type is
  emitted as `lean_object *`.
* `functions_lookup`: `functions op function` maps only names whose canonical name is
  `op.source`, to `function`.
* `leafExtern_checked`: the extern check `leafExtern` of every profile and call table over an
  extern function map whose every entry is the function of a Nat operation with a source step at
  a name of its source, undeclared in the module, is `LeafExternsChecked` at that map and
  `MpzTied ghost entry` beside the tie.
* `selectedFunctions_lookup` and `selectedFunctions_ops`: the map `selectedFunctions selected` of
  a list of kinds without `.mod`, in a program with the slice of each kind, at a runtime with the
  adapted `lean_is_scalar` and the contracts of the layer and of the Nat arithmetic at a framed
  ghost, is such a map (`Slice.returnsApply`).
* `contractLayer_extend_includes`: a runtime with the data rules keeps them when the contracts of
  the Nat arithmetic and of the layer are added at a ghost, and includes both.
* `CoveredLeafModule.exists_of_header`: at the checked program of the replacement runtime header
  and every runtime with the data rules, a module whose bodies pass `checkLeafBodyAt projections`
  with `leafExtern` over such a map is a `CoveredLeafModule` at that map and `MpzTied ghost entry`
  beside the tie.

It holds for every program, every operation with a source step, every function that returns the
number of the operation and every module that does not declare the operation's name, and, for the
extern check, every map of such operations.
-/

namespace CertiLean.Runtime

/-- The allocation of the MPZ object of a number `n` keeps `LeafCovered` at the same tokens:
`LeafCovered.allocateLeaf` adds the fresh address to the tokens, and `Entry.sublist` drops it
(the fresh object has the count 1, and `State.Covers` is a `≤` bound). -/
theorem LeafCovered.allocateMPZ {tokens : List Value} {state : State} (n : Nat)
    (holds : LeafCovered tokens state) :
    LeafCovered tokens (state.allocate (HeapObject.initialMPZ n)).1 :=
  have grown := holds.allocateLeaf (HeapObject.leafKind_initialMPZ n) rfl rfl
  ⟨grown.1.sublist (List.sublist_cons_self _ _), grown.2.1, grown.2.2⟩

end CertiLean.Runtime

namespace CertiLean.Tactic.Header.NatArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.NatArithBig

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/--
**The extern `let` of a Nat operation meets the call premises of `CoveredLeafReady.primLet`, for
all programs.** For every operation `op` with a source step and every function `function` that
returns `op.apply a b` on every pair of numbers that the ghost of the route reads (`returns`),
every tie `tie` that a step keeping the source state and every existing block keeps (`keeps`)
and that survives the allocation of the MPZ object of every number (`grows`), every module `P`
that declares no name whose canonical name is `op.source` (`undeclared`), and every name `name`
whose canonical name is `op.source` (`named`): no declaration of `P` named `name` has a body,
and, at every `headroom` with room above the count 1, every typed call of the modeled externs of
`name` is a `ModuleCallRunAt` over `functions op function` under the counts with room
`headroom`, `LeafCovered` of the values of the owned locals `owned` and the frame `frame`,
`MpzTied ghost entry` and `tie`.

`callsRefineAt_prim_of` at `clightCallRunAt_withCountsAnd`, at the tie `LeafCovered` beside `tie`:
`LeafCovered` reads only the source state, and the allocation of an MPZ object keeps it
(`LeafCovered.allocateMPZ`); the conjuncts are reordered by `ClightCallRunAt.of_good`.
-/
theorem leafCovered_primLet {op : Contract.NatArith} (stepped : op.Stepped)
    {function : Clight.Function}
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (returns : ReturnsApply program runtime ghost op function)
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsPreserveTarget tie)
    (grows : ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
      ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
      ⦃memory later : Memory.State⦄,
      tie allocation state memory → AllocationStateRelation ids reserved allocation state memory →
        memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
          tie laterAllocation (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1
            later)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ op.source)
    {name : Lean.Name} (named : Source.canonical name = op.source)
    (owned : List Lean.FVarId) (frame : List CertiLean.Runtime.Value) {headroom : Nat} :
    (∀ d ∈ P, d.name = name → ∀ body, d.value ≠ .code body) ∧
      (1 + headroom < 2 ^ 31 → ∀ arguments state finalState result,
        typedCalls P Source.Model.prim name arguments state finalState result →
          ModuleCallRunAt (WithCounts headroom fun allocation state memory =>
              CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state ∧
                MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
            program runtime projectionIds P (functions op function) name arguments state
            finalState result) := by
  refine ⟨fun d member same _ _ => undeclared d member (same ▸ named), fun room => ?_⟩
  refine callsRefineAt_prim_of stepped (fun step typed => ?_) undeclared name
  exact ClightCallRunAt.of_good (fun _ _ _ holds => ⟨holds.1, holds.2.2.1, holds.2.1, holds.2.2.2⟩)
    (fun _ _ _ holds => ⟨holds.1, holds.2.2.1, holds.2.1, holds.2.2.2⟩)
    (clightCallRunAt_withCountsAnd stepped returns room
      (tie := fun allocation state memory =>
        CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state ∧
          tie allocation state memory)
      (fun relation extension preserved holds =>
        ⟨holds.1, keeps relation extension preserved holds.2⟩)
      (fun n _ _ _ _ _ _ _ holds relation preserved extension =>
        ⟨holds.1.allocateMPZ n, grows n holds.2 relation preserved extension⟩)
      step typed)

/-- Every source step of a name whose canonical name is the source name of an operation with a
source step is a step on two arguments whose result is an object, keeping the state with a result
that names no heap address or allocating one big number: `Contract.NatArith.prim_inv` at the
canonical name (`Source.Model.Prim.toCanonical`) and `LiteralEvaluation.natObject`. -/
theorem prim_natObject {op : Contract.NatArith} (stepped : op.Stepped) {name : Lean.Name}
    (named : Source.canonical name = op.source) {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : Source.Model.Prim name values state finalState result) :
    (∃ va vb, values = [va, vb]) ∧ result.IsObject ∧
      ((finalState = state ∧ ∀ address, result ≠ .heap address) ∨
        ∃ n, (finalState, result) =
          state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)) := by
  have source : Source.Model.Prim op.source values state finalState result :=
    named ▸ step.toCanonical
  obtain ⟨va, vb, rfl⟩ := arguments_of_prim stepped source
  obtain ⟨_, _, -, -, -, evaluation⟩ := Contract.NatArith.prim_inv stepped source
  exact ⟨⟨va, vb, rfl⟩, evaluation.natObject⟩

/--
**The step premises of an extern `let` of a Nat operation, for all programs.** For every
operation `op` with a source step, every name `name` whose canonical name is `op.source`, every
type `type` emitted as `lean_object *`, every local `id` of every context and every module `P`,
the calls of `name` in the source model (`Source.Model.prims`) meet the premises `resultTyped`,
`prim`, `grows` and `resultBoxed` of `CoveredLeafReady.primLet`: their results have the generated
type of `type`, they are `Prim` steps on two arguments (so never return their only argument),
keep the state with a result that names no heap address or allocate one big number, and return
no scalar (`prim_natObject`).
-/
theorem prim_leafPremises {op : Contract.NatArith} (stepped : op.Stepped) {name : Lean.Name}
    (named : Source.canonical name = op.source) {type : Lean.Expr}
    (emission : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    (directContext : Direct.Context) (id : Lean.FVarId)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) :
    (∀ arguments state finalState result,
      Source.Model.prims.call name arguments state finalState result →
        ModuleResultTyped P name result → GeneratedValueType result type) ∧
      (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          Source.Model.prims.call name values state finalState result →
            Source.Model.Prim name values state finalState result ∧
              ¬ (finalState = state ∧ values = [result])) ∧
      (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          Source.Model.prims.call name values state finalState result →
            (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
              ∃ n, (finalState, result) =
                state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)) ∧
      ∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
        (scalar : CertiLean.Runtime.Scalar),
        Source.Model.prims.call name values state finalState (.scalar scalar) →
          ScalarLocal directContext id :=
  ⟨fun _ _ _ _ step _ => GeneratedValueType.of_isObject (prim_natObject stepped named step).2.1
      emission,
    fun _ _ _ _ step => ⟨step, fun ⟨_, single⟩ => by
      obtain ⟨_, _, rfl⟩ := (prim_natObject stepped named step).1
      simp at single⟩,
    fun _ _ _ _ step => (prim_natObject stepped named step).2.2,
    fun _ _ _ _ step => False.elim (prim_natObject stepped named step).2.1⟩

/-- The map `functions op function` maps only names whose canonical name is `op.source`, and
those to `function`. -/
theorem functions_lookup {op : Contract.NatArith} {function found : Clight.Function}
    {name : Lean.Name} (lookup : functions op function name = some found) :
    Source.canonical name = op.source ∧ found = function := by
  unfold functions at lookup
  split at lookup
  · exact ⟨‹_›, (Option.some.inj lookup).symm⟩
  · cases lookup

/--
**The extern check of the leaf `let`s is `LeafExternsChecked` at the Nat arithmetic, for all
programs.** For every tie with the laws of `leafCovered_primLet` (`keeps`, `grows`), every module
`P` and every extern function map `externFunctions` whose every entry is at a name whose
canonical name is the source name of an operation `op` with a source step, maps to a function that
returns `op.apply a b` on every pair of numbers that the ghost of the route reads, and is a name
of no declaration of `P` (`ops`), and every profile and every call table over `externFunctions`,
the extern check `leafExtern` is `LeafExternsChecked` at `externFunctions` and the further premise
`MpzTied ghost entry` beside the tie: a `let` it accepts is an `ExternCallLet` (`leafExtern_elim`)
of a name that `externFunctions` maps, so of such an operation, whose steps are `Prim` steps of
the source model; `prim_leafPremises` gives the step premises and `leafCovered_primLet` the
premises `noBody` and `calls`, whose runs over `functions op function` are runs over
`externFunctions`, which has the same entry at the name (`ModuleCallRunAt.of_lookup`). One
operation is the map `functions op function` (`functions_lookup`).
-/
theorem leafExtern_checked
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsPreserveTarget tie)
    (grows : ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
      ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
      ⦃memory later : Memory.State⦄,
      tie allocation state memory → AllocationStateRelation ids reserved allocation state memory →
        memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
          tie laterAllocation (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1
            later)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {externFunctions : Lean.Name → Option Clight.Function}
    (ops : ∀ name function, externFunctions name = some function →
      ∃ op : Contract.NatArith, op.Stepped ∧ Source.canonical name = op.source ∧
        ReturnsApply program runtime ghost op function ∧
        ∀ d ∈ P, Source.canonical d.name ≠ op.source)
    {runtimeHeader : Program.HeaderBoundary} {primitives : CertiLean.Runtime.Primitives}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program externFunctions) (directContext : Direct.Context)
    (caller : Clight.Function) :
    LeafExternsChecked program runtime projectionIds primitives directContext caller P
      externFunctions
      (fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
      (leafExtern profile module P directContext caller) := by
  intro declaration next ids found
  obtain ⟨call, notTail, arguments_eq, parameterTypes, modeled, emission⟩ := leafExtern_elim found
  obtain ⟨op, stepped, named, returns, undeclared⟩ := ops _ _ call.functionLookup
  have same : externFunctions call.name = functions op call.function call.name := by
    rw [call.functionLookup]
    simp [functions, named]
  obtain ⟨resultTyped, prim, grown, resultBoxed⟩ :=
    prim_leafPremises stepped named emission directContext declaration.fvarId P
  exact ⟨call, notTail, arguments_eq, parameterTypes,
    fun _ _ _ _ step => resultTyped _ _ _ _ (modeled _ _ _ _ step),
    fun _ _ _ _ step => prim _ _ _ _ (modeled _ _ _ _ step),
    fun _ _ _ _ step => grown _ _ _ _ (modeled _ _ _ _ step),
    fun _ _ _ _ step => resultBoxed _ _ _ _ (modeled _ _ _ _ step),
    (leafCovered_primLet stepped returns keeps grows undeclared named [] [] (headroom := 0)
      (projectionIds := projectionIds) (entry := entry)).1,
    fun owned frame _ room _ _ _ _ typed => ModuleCallRunAt.of_lookup same
      ((leafCovered_primLet stepped returns keeps grows undeclared named owned frame).2 room _ _ _ _
        ⟨typed.1, modeled _ _ _ _ typed.2⟩)⟩

/-- The map `selectedFunctions selected` maps only names whose canonical name is the source name
of the operation of a kind of `selected`, and those to the Clight1 body of that kind at the LP64
identifiers (`lp64Function`), for every list `selected` of kinds (`functions_lookup` at each
kind). -/
theorem selectedFunctions_lookup {name : Lean.Name} {found : Clight.Function} :
    ∀ {selected : List NatArithClight.Kind}, selectedFunctions selected name = some found →
      ∃ kind ∈ selected, Source.canonical name = (kindOp kind).source ∧ found = lp64Function kind
  | [], lookup => by cases lookup
  | kind :: rest, lookup => by
    change (functions (kindOp kind) (lp64Function kind) name).or
      (selectedFunctions rest name) = some found at lookup
    cases first : functions (kindOp kind) (lp64Function kind) name with
    | some function =>
      rw [first, Option.some_or] at lookup
      obtain ⟨canonical, same⟩ := functions_lookup first
      exact ⟨kind, List.mem_cons_self, canonical, (Option.some.inj lookup).symm.trans same⟩
    | none =>
      rw [first, Option.none_or] at lookup
      obtain ⟨other, mem, canonical, same⟩ := selectedFunctions_lookup lookup
      exact ⟨other, List.mem_cons_of_mem _ mem, canonical, same⟩

/--
**Every entry of the map of a selection of kinds without `.mod` is a Nat operation as in
`leafExtern_checked`, for all programs.** For every list `selected` of kinds without `.mod`
(`noMod`), in every program with the slice of each kind of `selected` (`sliced`), at every runtime
that includes the adapted `lean_is_scalar` (`isScalar`), the contracts of the layer (`layer`) and
the contracts of `Contract.NatArith.family` (`contracts`) at a ghost with the frame law (`framed`),
and for every module `P` that declares no name whose canonical name is the source name of the
operation of a kind of `selected` (`undeclared`): every entry of `selectedFunctions selected` is at
a name whose canonical name is the source name of the operation of a kind of `selected`, which has
a source step (`kindOp_stepped`), maps to the Clight1 body of that kind, which returns the number
of the operation on every pair of numbers that the ghost reads (`Slice.returnsApply`), and is a
name of no declaration of `P` (`selectedFunctions_lookup`). This is the premise `ops` of
`leafExtern_checked` and `CoveredLeafModule.exists_of_header` at `selectedFunctions selected`.
-/
theorem selectedFunctions_ops {selected : List NatArithClight.Kind}
    (noMod : NatArithClight.Kind.mod ∉ selected) (sliced : ∀ kind ∈ selected, Slice program kind)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) :
    ∀ name function, selectedFunctions selected name = some function →
      ∃ op : Contract.NatArith, op.Stepped ∧ Source.canonical name = op.source ∧
        ReturnsApply program runtime ghost op function ∧
        ∀ d ∈ P, Source.canonical d.name ≠ op.source := fun _ _ lookup => by
  obtain ⟨kind, mem, canonical, rfl⟩ := selectedFunctions_lookup lookup
  have ne : kind ≠ .mod := fun same => noMod (same ▸ mem)
  exact ⟨kindOp kind, kindOp_stepped ne, canonical,
    (sliced kind mem).returnsApply isScalar layer contracts framed ne,
    fun d inP => undeclared d inP kind mem⟩

/-- **A runtime with the data rules keeps them, and includes the contracts of the Nat arithmetic
and of the layer, when both are added at a ghost, for every runtime.** For every runtime `base`
that includes the rules of the five data runtime layers at `program` and `ids` (`data`) and every
ghost `ghost`, the runtime `ContractLayer.extend (extend base ghost) ghost` (the contracts of
`Contract.NatArith.family`, then those of the layer, at `ghost`; at the data runtime over
`dispatcherBase` it is `EndToEnd.headerNatArithRuntime`) includes the same data rules
(`DataRuntimeIncludes.lift`), the contracts of the layer (`ContractLayer.includes_extend`) and
those of `Contract.NatArith.family` (`includesOf_extend`), at `ghost`. -/
theorem contractLayer_extend_includes {base : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} (data : DataRuntimeIncludes base program ids)
    (ghost : MpzGhost) :
    DataRuntimeIncludes (ContractLayer.extend (extend base ghost) ghost) program ids ∧
      ContractLayer.Includes (ContractLayer.extend (extend base ghost) ghost) ghost ∧
      ContractLayer.IncludesOf Contract.NatArith.family.entries
        (ContractLayer.extend (extend base ghost) ghost) ghost :=
  ⟨(data.lift _).lift _, ContractLayer.includes_extend _ ghost,
    ⟨fun call => by
      cases call with
      | entry member external_eq trace_eq rule =>
          exact Or.inl (Or.inr (.entry member external_eq trace_eq rule))⟩⟩

section Header

open Lean.Compiler.LCNF

variable {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {header : Program.HeaderBoundary} {main : Clight.Ident}

/-- **A module whose declarations have generated callees whose bodies pass the check with Nat
extern `let`s in front is a `CoveredLeafModule` at the checked program of the replacement runtime
header, for all programs and every runtime with the data rules.** At the checked program
`certified.lp64_headerCheckedProgram imports headerBuilt`, every runtime `runtime` that includes the
rules of the five data runtime layers at it and the generated-main projection identifiers (`data`;
`DataRuntime EndToEnd.dispatcherBase` is one, `DataRuntimeIncludes.dataRuntime`, and so is every
union on top of it, `DataRuntimeIncludes.lift`) and the primitives with the partial applications at
the arities `globals`: every declaration `d` of `P` has a generated callee whose body passes
`checkLeafBodyAt projections` (at `true` also with projection `let`s in front) with the call check
of the call table `module` and the concrete extern check `leafExtern` of the call table
`externModule` within a budget at most `costs d.name` (`callees`), and every entry of the extern
function map is a Nat operation as in `leafExtern_checked` (`ops`). Then `P` has signatures that
make it a `CoveredLeafModule` at the extern function map and the premise `MpzTied ghost entry`
beside the tie: `CoveredLeafModule.exists_of_callees` with the facts of the header profile that do
not name the runtime (`BodyProfile.header_covered`, `BodyProfile.facts_of_covered`), the
reference-count, constructor and scalar-setter rules of `data`, the input of the program discharged
and the extern checks of `leafExtern_checked`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.CoveredLeafModule.exists_of_header
    (projections : Bool) {P : List (Decl .impure)}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) {functions externFunctions : Lean.Name → Option Clight.Function}
    (data : DataRuntimeIncludes runtime (certified.lp64_headerCheckedProgram imports headerBuilt)
      Program.GeneratedMainInlineHeader.identifiers.projection)
    (callProfile :
      BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt) runtime
        Program.GeneratedMainInlineHeader.identifiers.projection header
        (Source.Model.prims.withPartialApply globals))
    (module : BodyModule (certified.lp64_headerCheckedProgram imports headerBuilt) functions)
    (externModule :
      BodyModule (certified.lp64_headerCheckedProgram imports headerBuilt) externFunctions)
    (costs : Lean.Name → Nat)
    {ghost : MpzGhost} {entry : BlockAllocation} [ghost.Route entry]
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsPreserveTarget tie)
    (grows : ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
      ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
      ⦃memory later : Memory.State⦄,
      tie allocation state memory → AllocationStateRelation ids reserved allocation state memory →
        memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
          tie laterAllocation (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1
            later)
    (ops : ∀ name function, externFunctions name = some function →
      ∃ op : Contract.NatArith, op.Stepped ∧ Source.canonical name = op.source ∧
        ReturnsApply (certified.lp64_headerCheckedProgram imports headerBuilt) runtime ghost op
          function ∧
        ∀ d ∈ P, Source.canonical d.name ≠ op.source)
    (callees : ∀ d ∈ P, ∃ callee : GeneratedCallee (certified.lp64_headerCheckedProgram imports
        headerBuilt) runtime,
      callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        ∃ fuel budget steps, budget ≤ costs d.name ∧
          checkLeafBodyAt projections callee.directContext
            (module.coveredCall callProfile P callee costs)
            (leafExtern callProfile externModule P callee.directContext callee.lowered.function)
            fuel budget steps
            (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
              (d.params.toList.map (·.fvarId)))
            callee.code = true)
    (nodup : (P.map (·.name)).Nodup)
    (mapped : ∀ name function, functions name = some function → ∃ d ∈ P, d.name = name)
    (primitive : ∀ name arguments state finalState result,
      (Source.Model.prims.withPartialApply globals).call name arguments state finalState result →
        ∀ d ∈ P, d.name ≠ name)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup) :
    ∃ signatures : Lean.Name → Option (CountedSignature certified
        (certified.lp64_headerCheckedProgram imports headerBuilt) runtime),
      CoveredLeafModule Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply globals) P externFunctions
          (fun allocation state memory =>
            MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
          signatures ∧
        (∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
          signature.callee.declaration = d ∧ signature.cost = costs d.name ∧
          functions d.name = some signature.callee.lowered.function) ∧
        ∀ name signature, signatures name = some signature →
          (∃ d ∈ P, d.name = name) ∧ signature.cost = costs name := by
  obtain ⟨-, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
      ⟨-, objectSet, -, setters, byteOrder⟩⟩ :=
    BodyProfile.facts_of_covered (BodyProfile.header_covered certified imports headerBuilt globals)
  exact CoveredLeafModule.exists_of_callees projections callProfile module costs
    (fun callee => leafExtern callProfile externModule P callee.directContext
      callee.lowered.function)
    (fun callee => leafExtern_checked keeps grows ops callProfile externModule
      callee.directContext callee.lowered.function)
    (Program.Certificate.lp64_headerCheckedProgram_input certified imports headerBuilt) callees
    nodup mapped primitive distinct data.refCount decrementRefinement incrementHeader
    decrementHeader lets literals ⟨data.constructor, objectSet, data.scalarSet, setters, byteOrder⟩

end Header

end CertiLean.Tactic.Header.NatArithRun
