/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Family

/-!
# Ordinary table calls beside a new table

The validator uses the original table of definitions, signatures and erased
arguments. It suffices that the extended primitive relation is absent at
those names. The loaded callee must be the one the validator selected.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {p q : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {tails drops : Bool}
  {module : BodyModule program functions} {d : LetDecl .impure}
  {profile : RouteProfile program runtime ids runtimeHeader p}
  {next : BodyWitness}

/-- Calls at ordinary table names cannot be steps of the extra primitives. -/
def Absent (q : CertiLean.Runtime.Primitives) : Prop :=
  ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, ∀ args s t v, ¬ q.call name args s t v

/-- Operations selected without consulting the profile's family list. -/
def intrinsic : List Name :=
  Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name ++
    Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name ++
    [Source.Model.ExactOp.nat.name, Source.Model.ExactOp.int.name]

/-- Only ordinary calls that this profile can actually select need to be
disjoint from the supplementary primitives. -/
def Available (profile : RouteProfile program runtime ids runtimeHeader p)
    (q : CertiLean.Runtime.Primitives) : Prop :=
  ∀ name, (name ∈ intrinsic ∨ ∃ choices, profile.tableCalls = some choices ∧
    ∃ kind ∈ choices.1, ∃ op, name = kind.name op) →
    ∀ args s t v, ¬ q.call name args s t v

/-- All of these names belong to the standard table list. -/
theorem Available.listed {name : Name} (selected : name ∈ intrinsic ∨
    ∃ choices, profile.tableCalls = some choices ∧
      ∃ kind ∈ choices.1, ∃ op, name = kind.name op) :
    name ∈ CertiLean.Runtime.Primitives.tableNames := by
  rcases selected with direct | ⟨_, _, kind, _, op, rfl⟩
  · exact List.mem_append_left _ direct
  · exact BodyFrame.family_mem kind op

/-- Ordinary disjoint bindings work in any profile. -/
theorem Absent.available (absent : Absent q) : Available profile q :=
  fun _ selected => absent _ (Available.listed selected)

/-- A presented extern is still interpreted by the same primitive at its own name. -/
def PreservesPresented (profile : RouteProfile program runtime ids runtimeHeader p)
    (q : CertiLean.Runtime.Primitives) : Prop :=
  ∀ target, profile.presentedPrimitive = some target →
    ∀ args s t v, q.call target.data.name args s t v → p.call target.data.name args s t v

/-- A presented call checked at the original symbol and declaration retains its
proof whenever all primitive steps at that symbol are still modeled steps. -/
private def restricted (target : PresentedPrimitiveTarget program runtime ids p)
    (kept : ∀ args s t v, q.call target.data.name args s t v → p.call target.data.name args s t v) :
    PresentedPrimitiveTarget program runtime ids q where
  data := target.data
  member := target.member
  definitionNamesNodup := target.definitionNamesNodup
  resolution := target.resolution
  semantic := by
    intro decls context caller declaration call named symbol outside dropped typed
    have original := target.semantic decls call named symbol outside dropped typed
    have smaller := original.mono (calls := q.call) (by rw [named]; exact kept)
    exact { smaller with }

/-- The four alternatives of an ordinary runtime-table call. -/
private theorem ordinary (outside : Available profile q)
    (checked : profile.checkArrayCall callee P d RouteWitness.stop = true) :
    CalleeBodyReadyWith certified program runtime ids P q functions callee true
      module.statics module.cells tails drops (.let d RouteWitness.stop) := by
  simp only [BodyProfile.checkArrayCall, Bool.and_eq_true, Bool.or_eq_true,
    Option.any_eq_true] at checked
  obtain ⟨_, ((array | ⟨listing, _, nat⟩) | ⟨listing, _, exactOp⟩) | family⟩ := checked
  · split at array <;> try contradiction
    rename_i callees _
    unfold ArrayCallees.checkCall at array
    split at array <;> try contradiction
    rename_i name arguments shape
    split at array <;> try contradiction
    rename_i op found
    split at array <;> try contradiction
    rename_i fn defined
    obtain ⟨call, named, symbol, actual, away, dropped, variables, typed⟩ :=
      checkExternCall_sound shape (callees.member defined) callees.definitionNamesNodup
        (callees.resolution op) array
    have eq := named.trans (Source.Model.ArrayOp.name_of_ofName? found).symm
    refine .arrayCall op call eq symbol actual away (outside _ ?_) dropped variables
      (fun _ _ _ _ step => Source.Model.ArrayOp.generatedValueType typed step) (.return _)
    rw [eq]
    exact .inl (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem op.mem_all)))
  · unfold Source.Model.NatCallOp.checkCall at nat
    split at nat <;> try contradiction
    rename_i name arguments shape
    split at nat <;> try contradiction
    rename_i op found
    split at nat <;> try contradiction
    rename_i fn defined
    obtain ⟨call, named, symbol, actual, away, dropped, variables, typed⟩ :=
      checkExternCall_sound shape
        (listing.member _ op.symbol_mem_tableSymbols _ (mem_of_functionAt defined))
        listing.nodup rfl nat
    have eq := named.trans (Source.Model.NatCallOp.name_of_ofName? found).symm
    refine .natCall op call eq symbol actual away (outside _ ?_) ?_ variables
      (fun _ _ _ _ step => Source.Model.NatCallOp.generatedValueType typed step) (.return _)
    · rw [eq]
      exact .inl (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem op.mem_all)))
    · intro parameter member
      have present := List.mem_map_of_mem (f := DroppedParameter) member
      rw [dropped] at present
      exact List.eq_of_mem_replicate present
  · unfold Source.Model.ExactOp.checkCall at exactOp
    split at exactOp <;> try contradiction
    rename_i name arguments shape
    split at exactOp <;> try contradiction
    rename_i op found
    split at exactOp <;> try contradiction
    rename_i fn defined
    obtain ⟨call, named, symbol, actual, away, dropped, variables, typed⟩ :=
      checkExternCall_sound shape
        (listing.member _ op.symbol_mem_tableSymbols _ (mem_of_functionAt defined))
        listing.nodup rfl exactOp
    have eq := named.trans (Source.Model.ExactOp.name_of_ofName? found).symm
    refine .exactCall op call eq symbol actual away (outside _ ?_) dropped variables
      (fun _ _ _ _ step => Source.Model.ExactOp.generatedValueType typed step) (.return _)
    rw [eq]
    left
    unfold intrinsic
    apply List.mem_append_right
    cases op <;> simp
  · simp only [checkFamilyCall, Option.any_eq_true] at family
    obtain ⟨⟨kinds, listing⟩, choices, selected⟩ := family
    obtain ⟨kind, chosen, checked⟩ := List.any_eq_true.mp selected
    obtain ⟨op, call, named, symbol, actual, away, _, dropped, variables, typed⟩ :=
      kind.checkCall_spec (primitives := Source.Model.prims) kind.resultScalar
        kind.generatedValueType listing (fun _ _ _ _ _ => id) checked
    refine .runtimeCall ⟨kind, op⟩ call named symbol actual away (outside _ ?_) dropped
      variables typed (.return _)
    exact .inr ⟨_, choices, _, chosen, _, named⟩

/-- The validator selects either an ordinary runtime operation or the exact
presented primitive. The extra relation cannot change either callee's steps. -/
theorem node_arrayCall_of_available (outside : Available profile q) (kept : PreservesPresented profile q)
    (valid : module.validateAtWith profile.toBodyProfile P callee true drops
      (.arrayCall next) (.let d RouteWitness.stop) = true) :
    CalleeBodyReadyWith certified program runtime ids P q functions callee true
      module.statics module.cells tails drops (.let d RouteWitness.stop) := by
  simp only [BodyModule.validateAtWith, BodyModule.checkAtWith, BodyModule.checkBody,
    Bool.and_eq_true] at valid
  have checked := valid.1.1
  unfold BodyProfile.checkArrayCallWithPresented at checked
  rcases Bool.or_eq_true_iff.mp checked with base | presented
  · exact ordinary (profile := profile) outside base
  obtain ⟨modes, site⟩ := Bool.and_eq_true_iff.mp presented
  obtain ⟨counted, allowed⟩ := Bool.and_eq_true_iff.mp modes
  cases present : profile.presentedPrimitive with
  | none => simp [present] at site
  | some target =>
      simp only [present, Option.map_some] at site
      exact (restricted target (kept target present)).checkCall_sound
        allowed counted site (.return _)

/-- The validator selects either an ordinary runtime operation or the exact
presented primitive. The extra relation cannot change either callee's steps. -/
theorem node_arrayCall (outside : Absent q) (kept : PreservesPresented profile q)
    (valid : module.validateAtWith profile.toBodyProfile P callee true drops
      (.arrayCall next) (.let d RouteWitness.stop) = true) :
    CalleeBodyReadyWith certified program runtime ids P q functions callee true
      module.statics module.cells tails drops (.let d RouteWitness.stop) :=
  node_arrayCall_of_available outside.available kept valid

end CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable
