/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.File
public import CertiLean.Contract.Counted.Transport

/-!
# Linking names and body simulations

The ordinary runtime names, the additional table, and the recorded functions
and stored names of a file must be disjoint wherever they are dispatched.
These checks allow the ordinary calls, warm reads and additional operations
to use one recursive call relation.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

namespace File

variable {input : Closing.Input} {file : File input}
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {bindings : Bindings Op}
  {runtime : Runtime.Interface} {ghost : MpzGhost}

/-- Conditions on actual declaration names, dispatch and stored values. -/
structure Layout (file : File input) (T : Source.Model.CallTable Op)
    (value : Name → SourceValue) : Prop where
  names : (file.declarations.map (·.name)).Nodup
  ordinary : ∀ d ∈ file.declarations, d.name ∉ Source.primNames
  recorded : ∀ m ∈ file.members, m.declaration ∈ input.resolved.internalized.declarations.toList
  entries : joinEntries (input.resolved.context input.runtime).closureMaxArgs file.declarations = true
  inPlace : CertiLean.Runtime.declsInPlaceWith file.fieldReads file.declarations = true
  extra : ∀ op, file.functions (T.name op) = none
  outside : ∀ op, T.name op ∉ CertiLean.Runtime.Primitives.tableNames
  fresh : ∀ op, file.stored value (T.name op) = none
  unstored : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.stored value name = none
  unmapped : ∀ name, (file.stored value name).isSome = true → file.functions name = none
  typed : ∀ entry ∈ file.module.cells, GeneratedValueType (value entry.1) entry.2.1
  tagged : file.tag.isSome = true →
    file.stored value ``getObjTagNat = none ∧ ∀ op, T.name op ≠ ``getObjTagNat

/-- At a mapped function the source never dispatches to a static or a cell. -/
theorem Layout.other (layout : file.Layout T value)
    {name : Name} {fn : Clight.Function} (found : file.functions name = some fn) :
    file.stored value name = none := by
  cases stored : file.stored value name with
  | none => rfl
  | some _ => cases found.symm.trans (layout.unmapped name (by rw [stored]; rfl))

/-- A mapped name in the enlarged primitive calls is a modeled primitive
and also belongs to the base relation used by the counted frame. -/
theorem Layout.mapped_of_extra {A : Type} {O : Source.Model.CallTable A}
    (layout : file.Layout O value) (extra : ∀ op, file.functions (T.name op) = none)
    (ordinary : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.functions name = none)
    {name : Name} {fn : Clight.Function} {args s t v}
    (found : file.functions name = some fn)
    (called : (file.source T value apply gives).call name args s t v) :
    Source.Model.prims.call name args s t v ∧
      ((file.base value apply).withTable T).call name args s t v := by
  have stored := layout.other found
  rcases called with old | ⟨op, eq, _⟩
  · change ((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
      (file.stored value)).call name args s t v at old
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other stored] at old
    have base := CertiLean.Runtime.Primitives.call_of_notMem_tableNames
      (p := Source.Model.primsAt file.smallTags) (gives := gives)
      (fun listed => nomatch found.symm.trans (ordinary name listed)) old
    refine ⟨base, .inl ?_⟩
    change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
      name args s t v
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other stored]
    exact base
  · cases eq
    cases found.symm.trans (extra op)

/-- A mapped name in the enlarged primitive calls is a modeled primitive
and also belongs to the base relation used by the counted frame. -/
theorem Layout.mapped (layout : file.Layout T value)
    (ordinary : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.functions name = none)
    {name : Name} {fn : Clight.Function} {args s t v}
    (found : file.functions name = some fn)
    (called : (file.source T value apply gives).call name args s t v) :
    Source.Model.prims.call name args s t v ∧
      ((file.base value apply).withTable T).call name args s t v :=
  layout.mapped_of_extra layout.extra ordinary found called

/-- At an advertised function the larger primitive call relation still
consists of modeled primitive steps. Warm cells and the new table are
excluded by the checked layout. -/
theorem Layout.mapped_prim_of_extra {A : Type} {O : Source.Model.CallTable A}
    (layout : file.Layout O value) (extra : ∀ op, file.functions (T.name op) = none) (apply : CheckedTable.Application) :
    ∀ name fn, file.functions name = some fn → ∀ args s t v,
      (((file.base value apply).withPartialApply file.globals).withTable T).call name args s t v →
        Source.Model.Prim name args s t v := by
  intro name fn found args s t v called
  rcases called with old | ⟨op, eq, _⟩
  · change ((Source.Model.primsAt file.smallTags).withWarmCells
      (file.stored value)).call name args s t v at old
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.other found)] at old
    exact old
  · cases eq
    cases found.symm.trans (extra op)

/-- At an advertised function the larger primitive call relation still
consists of modeled primitive steps. Warm cells and the new table are
excluded by the checked layout. -/
theorem Layout.mapped_prim (layout : file.Layout T value) (apply : CheckedTable.Application) :
    ∀ name fn, file.functions name = some fn → ∀ args s t v,
      (((file.base value apply).withPartialApply file.globals).withTable T).call name args s t v →
        Source.Model.Prim name args s t v :=
  layout.mapped_prim_of_extra layout.extra apply

/-- No primitive or added table operation can take over an ordinary runtime call. -/
theorem Layout.absent (layout : file.Layout T value) (apply : CheckedTable.Application) :
    Absent (((file.base value apply).withPartialApply file.globals).withTable T) := by
  rintro name listed args s t v (old | ⟨op, rfl, _⟩)
  · change ((Source.Model.primsAt file.smallTags).withWarmCells
      (file.stored value)).call name args s t v at old
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.unstored name listed)] at old
    exact Source.Model.Prim.not_of_not_mem
      (CertiLean.Runtime.Primitives.notMem_primNames_of_mem_tableNames listed)
      (vs := args) (s := s) (s' := t) (r := v) old
  · exact layout.outside op listed

variable {inline : input.inlineClosure = true}
  {layers : RouteLayers input.program runtime ghost true}

/-- The only optional presented target is the checked object-tag wrapper.
The layout excludes a warm value or another table at that name. -/
theorem Layout.presented (layout : file.Layout T value) (apply : CheckedTable.Application) :
    PreservesPresented (file.standardProfile inline layers)
      (((file.base value apply).withPartialApply file.globals).withTable T) := by
  intro target found args s t v called
  cases tagged : file.tag with
  | none => simp [standardProfile, tagged] at found
  | some proof =>
    simp only [standardProfile, tagged, RouteProfile.withObjectTag] at found
    obtain ⟨layer, _, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨free, other⟩ := layout.tagged (by rw [tagged]; rfl)
    rcases called with old | ⟨op, same, _⟩
    · change ((Source.Model.primsAt file.smallTags).withWarmCells
        (file.stored value)).call ``getObjTagNat args s t v at old
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other free] at old
      exact old
    · exact absurd same (other op)

/-- No declaration that passed the body checks can also be a stored name. -/
theorem Layout.undeclared_of_targets (layout : file.Layout T value)
    (targets : ∀ m ∈ file.members, ∃ fn, file.functions m.declaration.name = some fn) :
    ∀ d ∈ file.declarations,
      (∀ entry ∈ file.module.statics, d.name ≠ entry.1) ∧
      (∀ entry ∈ file.module.cells, d.name ≠ entry.1) := by
  intro d found
  obtain ⟨m, member, rfl⟩ := List.mem_map.mp found
  obtain ⟨_, mapped⟩ := targets m member
  have absent := layout.other mapped
  constructor
  · intro entry here same
    rw [same] at absent
    cases absent.symm.trans (Closing.tablesStored_of_static here)
  · intro entry here same
    rw [same] at absent
    cases absent.symm.trans (Closing.tablesStored_of_cell here)

/-- No declaration that passed the body checks can also be a stored name. -/
theorem Bodies.undeclared (bodies : file.Bodies T bindings value apply inline layers)
    (layout : file.Layout T value) :
    ∀ d ∈ file.declarations,
      (∀ entry ∈ file.module.statics, d.name ≠ entry.1) ∧
      (∀ entry ∈ file.module.cells, d.name ≠ entry.1) := by
  refine layout.undeclared_of_targets fun m member => ?_
  obtain ⟨_, _, _, mapped, _⟩ := bodies m member
  exact ⟨_, mapped⟩

/-- Proofs of all callee bodies used by module induction, at a common
entry world, runtime and source call table. -/
def Ready (file : File input) (T : Source.Model.CallTable Op)
    (value : Name → SourceValue) (apply : Application) (runtime : Runtime.Interface)
    (gives : Source.Model.ForeignAnswers) (codes : Name → Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
    ∀ d ∈ file.declarations, ∃ callee : JoinedCallee input.program runtime,
      callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
      file.functions d.name = some callee.lowered.function ∧
      (∀ ⦃reserved allocation memory⦄, file.warm value reserved allocation memory →
        (StaticValues.mk file.module.statics value).PlacedAt callee.directContext
          input.program.input reserved allocation memory) ∧
      ∀ frame : BodyFrame input.programCertificate input.program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        (((file.base value apply).withTable T).withPartialApply file.globals)
        file.functions callee file.module.statics file.module.cells true (joinsOf d)
        file.need.drops file.need.tags file.need.scalars file.need.closures
        file.excluded file.checked gives codes good,
        frame.Runs file.fieldReads callee.code

/-- The checked witnesses yield exactly the body simulations required by
the counted module recursion. The caller's warm memory places the statics
at the direct context of each recorded member. -/
theorem Bodies.callees (bodies : file.Bodies T bindings value apply inline layers)
    (layout : file.Layout T value) {codes : Name → Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (rules : ∀ callee : JoinedCallee input.program runtime,
      Refines bindings T input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations ((file.base value apply).withPartialApply file.globals) gives callee
        good definitions) :
    ∀ d ∈ file.declarations, ∃ callee : JoinedCallee input.program runtime,
      callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
      file.functions d.name = some callee.lowered.function ∧
      (∀ ⦃reserved allocation memory⦄, file.warm value reserved allocation memory →
        (StaticValues.mk file.module.statics value).PlacedAt callee.directContext
          input.program.input reserved allocation memory) ∧
      ∀ frame : BodyFrame input.programCertificate input.program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        (((file.base value apply).withTable T).withPartialApply file.globals)
        file.functions callee file.module.statics file.module.cells true (joinsOf d)
        file.need.drops file.need.tags file.need.scalars file.need.closures
        file.excluded file.checked gives codes good,
        frame.Runs file.fieldReads callee.code := by
  intro d found
  obtain ⟨m, member, rfl⟩ := List.mem_map.mp found
  obtain ⟨g, named, base, lookup, same, witness, checked⟩ := bodies m member
  refine ⟨g, named, base, lookup, ?_, fun frame => ?_⟩
  · rw [same]
    exact fun _ _ _ warm => warm.1 m member
  · exact Witness.check_sound (frame := frame) (base := file.standardProfile inline layers) (rules g)
      (separate layout.unstored layout.outside) rfl
      (validates rfl (layout.mapped_prim apply) (layout.absent apply)
        (layout.presented apply) rfl) witness _ checked

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
