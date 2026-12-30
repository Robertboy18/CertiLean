/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Selection
public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# Module simulation at a covering operation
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

open CertiLean.Source.Model (CallFamily)

variable {A : Type} {O : Source.Model.CallTable A}
  {inline : input.inlineClosure = true} {keep : CallFamily → Bool}
  {layers : RouteLayers input.program runtime ghost true}
  {codes : Name → Value} {baseRuntime : MpzGhost → Runtime.Interface}
  {entry : BlockAllocation} {heap : CertiLean.Runtime.Heap}

/-- A proof for each selected call in the actual body frame of the
member, including its lexical environment and all stored values. -/
def Provides (file : File input) (T : Source.Model.CallTable Op) (bindings : Bindings Op)
    (value : Name → SourceValue) (apply : Application) (runtime : Runtime.Interface)
    (gives : Source.Model.ForeignAnswers) (codes : Name → Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ member ∈ file.members, ∀ callee : JoinedCallee input.program runtime,
    ∀ frame : BodyFrame input.programCertificate input.program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
      (((file.base value apply).withPartialApply file.globals).withTable T)
      file.functions callee file.module.statics file.module.cells true (joinsOf member.declaration)
      file.need.drops file.need.tags file.need.scalars file.need.closures
      file.excluded file.checked gives codes good,
      Witness.CallsIn bindings T frame file.fieldReads

/-- Filtering ordinary families changes no presented primitive. An
additional operation either has an original name excluded by the
layout, or a table name distinct from the object-tag primitive. -/
theorem Selection.presented (choice : Selection O T keep) (layout : file.Layout O value)
    (apply : Application) :
    PreservesPresented (selected (input := input) (file.standardProfile inline layers) keep)
      (((file.base value apply).withPartialApply file.globals).withTable T) := by
  intro target found args s t v called
  rcases called with old | ⟨op, same, _⟩
  · exact layout.presented (inline := inline) (layers := layers) apply target found
      args s t v (.inl old)
  cases tagged : file.tag with
  | none => simp [selected, standardProfile, tagged] at found
  | some proof =>
    simp only [selected, standardProfile, tagged, RouteProfile.withObjectTag] at found
    obtain ⟨layer, _, rfl⟩ := Option.map_eq_some_iff.mp found
    change T.name op = ``getObjTagNat at same
    rcases choice.names op with ⟨x, name⟩ | ⟨listed, _⟩
    · exact absurd (name.symm.trans same) ((layout.tagged (by rw [tagged]; rfl)).2 x)
    · apply False.elim
      apply CertiLean.Runtime.Primitives.notMem_primNames_of_mem_tableNames listed
      rw [same, Source.primNames]
      exact List.mem_append_right _ List.mem_cons_self

/-- The restricted check is sound for every member. Both the ordinary
suffix and the checked prefix use the very same disjoint names. -/
theorem SelectedBodies.readyOfPresented
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (bodies : file.SelectedBodies T bindings value apply inline layers keep)
    (choice : Selection O T keep) (layout : file.Layout O value)
    (presented : PreservesPresented
      (selected (input := input) (file.standardProfile inline layers) keep)
      (((file.base value apply).withPartialApply file.globals).withTable T))
    (outside : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.functions name = none)
    (rules : file.Provides T bindings value apply runtime gives codes good) :
    file.Ready T value apply runtime gives codes good := by
  intro d found
  obtain ⟨m, member, rfl⟩ := List.mem_map.mp found
  obtain ⟨g, named, base, lookup, same, witness, checked⟩ := bodies m member
  refine ⟨g, named, base, lookup, ?_, fun frame => ?_⟩
  · rw [same]
    exact fun _ _ _ warm => warm.1 m member
  · let ordinary := selected (input := input) (file.standardProfile inline layers) keep
    intro _ _ typed
    exact Witness.checkAt_sound (frame := frame) (ambient := JoinEnv.empty) (base := ordinary) (rules m member g frame)
      (choice.separate layout) rfl
      (validates_of_available rfl (layout.mapped_prim_of_extra (choice.extra layout outside) apply)
        (choice.available layout apply) presented rfl)
      witness [] _ checked BodyFrame.Scope.empty (JoinEnv.Extends.empty _) typed

/-- Files with no presented tag wrapper discharge the presentation
condition directly, with the original body and table assumptions. -/
theorem SelectedBodies.ready
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (bodies : file.SelectedBodies T bindings value apply inline layers keep)
    (choice : Selection O T keep) (layout : file.Layout O value) (noTag : file.tag = none)
    (outside : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.functions name = none)
    (rules : file.Provides T bindings value apply runtime gives codes good) :
    file.Ready T value apply runtime gives codes good := by
  refine bodies.readyOfPresented choice layout ?_ outside rules
  intro target found
  simp [selected, standardProfile, noTag] at found

/-- Run a file at a covering table. The proof of ordinary calls still
uses the full source union including every scheduled transition. -/
theorem run_selected
    {laws : RouteLayers input.program (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      (MpzGhost.withMalloc entry heap).headed true}
    (choice : Selection O T keep) (layout : file.Layout O value) (noTag : file.tag = none)
    (bodies : file.SelectedBodies T bindings value apply inline laws keep)
    (safe : (file.source T value apply gives).KeepsInPlace)
    (tables : ExternsUnit gives file.need baseRuntime input file.members file.excluded)
    (map : RouteFunctions file.need true input.program baseRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (rules : file.Provides T bindings value apply (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      gives codes (file.tie codes entry heap))
    (apps : file.Applications value (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      apply codes entry heap)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need baseRuntime (file.source T value apply gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) entry heap args s bound result final :=
  run_of_ready (layers := laws) layout (choice.extra layout (map.outside rfl)) (choice.fresh layout)
    safe tables map (bodies.ready choice layout noTag (map.outside rfl) rules) apps member body lookup

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
