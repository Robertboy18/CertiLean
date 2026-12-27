/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Refinement
public import CertiLean.Source.Forall2

/-!
# The entry of a generated function with scalar parameters

At the entry of a generated C function, CompCert's `function_entry1` allocates
one local block per parameter and variable and stores each argument in its
parameter's block (`BindParameters`). `BindParameters.readback` reads every
argument back: the blocks are distinct, so a later store does not overwrite an
earlier one, and the Clight value of a scalar is canonical for its row's type.

`parametersReady` is the check, on the recorded data of one declaration, that
each parameter has one of the scalar rows (`ScalarRow`) in its type, in
the emitter context and in its lowered C parameter, and that the lowering
binds its C name to that parameter as a variable. `of_parametersReady` turns a
passing check into `ParameterReady` facts. From these facts and the readback,
`entryOrigins` and `entryReads` build the lexical origins and the captured
reads of the parameters that the root runtime invariant
(`AllocationRootRuntimeInvariant.ofFunctionEntry`) takes, and
`entryState_typed` types the source entry state.

`localNamesInjective_of_nodup` derives the injectivity of the emitter's local
names from the absence of duplicates in the C names of the local table, and
`sourceIdentifiersAgree_of_check` the agreement of the lowering's identifiers
with the LP64 identifier map from a check over the lowering state.
`EmitC.Direct.Context.local_certificate`, the shape and lookups of a successful
local emission, is stated here, next to its only user.
-/

@[expose] public section

namespace CertiLean.EmitC.Direct

open Lean
open Lean.Compiler.LCNF

/--
Successful local emission has the unique generated-local shape and retains
the exact name and source-type lookups used to construct it.
-/
theorem Context.local_certificate
    {context : Context}
    {fvarId : FVarId}
    {value : SExpr}
    (emission :
      context.local fvarId = .ok value) :
    ∃ name surfaceType leanType,
      value = .local name surfaceType ∧
        context.localName fvarId = some name ∧
        context.localType fvarId = some leanType ∧
        ofImpureType leanType = .ok surfaceType := by
  unfold Context.local at emission
  cases nameLookup : context.localName fvarId with
  | none =>
      simp [nameLookup] at emission
  | some name =>
      simp only [nameLookup, Bind.bind, Except.bind] at emission
      cases typeLookup : context.localType fvarId with
      | none =>
          simp [typeLookup] at emission
      | some leanType =>
          simp only [typeLookup] at emission
          cases typeEmission : ofImpureType leanType with
          | error error =>
              simp [typeEmission] at emission
          | ok surfaceType =>
              simp only [typeEmission, Pure.pure, Except.pure] at emission
              cases emission
              exact
                ⟨name, surfaceType, leanType, rfl, rfl, rfl,
                  typeEmission⟩

end CertiLean.EmitC.Direct

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-! ## Lists related elementwise -/

/-- A pair of the zip of two elementwise related lists is related. -/
theorem forall₂_of_mem_zip {α β : Type _} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs →
      ∀ {a b}, (a, b) ∈ as.zip bs → R a b
  | [], [], .nil, _, _, member => by simp at member
  | _ :: _, _ :: _, .cons head tail, _, _, member => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | member
      · exact head
      · exact forall₂_of_mem_zip tail member

/-! ## Reading the arguments back -/

/-- `BindParameters` keeps every dereference at a block that no parameter is bound to. -/
theorem BindParameters.dereference_of_ne
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {block : Block} {type : Clight.CType} {value : Value} :
    ∀ {memory finalMemory : Memory.State}
      {parameters : List (Clight.Ident × Clight.CType)} {values : List Value},
      ClightSemantics.BindParameters (clightModel program runtime) locals memory
        parameters values finalMemory →
      (∀ parameter ∈ parameters, ∀ (other : Block) (otherType : Clight.CType),
        locals parameter.1 = some (other, otherType) → other ≠ block) →
      Memory.dereference type memory block Offset.zero .full value →
      Memory.dereference type finalMemory block Offset.zero .full value
  | _, _, _, _, .nil _, _, read => read
  | _, _, _, _, .cons _ _ _ _ _ _ _ _ _ lookup assignment tail, distinct, read =>
      BindParameters.dereference_of_ne tail
        (fun parameter member => distinct parameter (List.mem_cons_of_mem _ member))
        (Memory.assign_preserves_other_dereference
          (distinct _ List.mem_cons_self _ _ lookup) assignment read)

/--
After `BindParameters` with distinct parameter names, distinct blocks, and
values canonical for by-value parameter types, each parameter's block holds
its value.
-/
theorem BindParameters.readback
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (injective : locals.BlocksInjective) :
    ∀ {memory finalMemory : Memory.State}
      {parameters : List (Clight.Ident × Clight.CType)} {values : List Value},
      ClightSemantics.BindParameters (clightModel program runtime) locals memory
        parameters values finalMemory →
      (parameters.map Prod.fst).Nodup →
      List.Forall₂
        (fun parameter value =>
          ∃ chunk, accessMode parameter.2 = .byValue chunk ∧
            Scalar.CanonicalFor parameter.2 value)
        parameters values →
      List.Forall₂
        (fun parameter value =>
          ∃ block, locals parameter.1 = some (block, parameter.2) ∧
            Memory.dereference parameter.2 finalMemory block Offset.zero .full value)
        parameters values
  | _, _, _, _, .nil _, _, _ => .nil
  | _, _, _, _, .cons _ identifier _ _ _ _ block _ _ lookup assignment tail, namesNodup,
      .cons ⟨_, access, canonicalValue⟩ rest => by
      simp only [List.map_cons, List.nodup_cons] at namesNodup
      refine .cons ⟨block, lookup, ?_⟩ (BindParameters.readback injective tail namesNodup.2 rest)
      refine BindParameters.dereference_of_ne tail ?_
        (Memory.assign_readback_of_canonical access canonicalValue assignment)
      intro parameter member other otherType otherLookup same
      subst same
      have identifier_eq : parameter.1 = identifier :=
        injective otherLookup lookup rfl
      exact namesNodup.1 (identifier_eq ▸ List.mem_map_of_mem member)

/-! ## The parameter check -/

/--
The facts the function entry needs about the parameter `parameter`, lowered
to the C parameter `target` with the lowering bindings `locals`: its type is
the impure type of a row, the emitter context gives it that type and a C name
of the row's Surface-C type, and the lowering binds that name, as a variable,
to the identifier of `target`, whose type is the row's Clight type.
-/
def ParameterReady (directContext : Direct.Context) (locals : List ToClight.LocalBinding)
    (parameter : Param .impure) (target : Clight.Ident × Clight.CType) : Prop :=
  ∃ (row : ScalarRow) (name : String) (binding : ToClight.LocalBinding),
    parameter.type = row.impureType ∧
    directContext.localType parameter.fvarId = some row.impureType ∧
    directContext.local parameter.fvarId = .ok (.local name row.surfaceType) ∧
    ToClight.findLocal? name locals = some binding ∧
    binding.identifier = target.1 ∧ binding.type = row.ctype ∧
    binding.kind = .variable ∧ target.2 = row.ctype

/-- The check of `ParameterReady`. -/
def parameterReady (directContext : Direct.Context) (locals : List ToClight.LocalBinding)
    (parameter : Param .impure) (target : Clight.Ident × Clight.CType) : Bool :=
  match ScalarRow.ofImpureType? parameter.type, directContext.localType parameter.fvarId,
      directContext.local parameter.fvarId with
  | some row, some type, .ok (.local name _) =>
      ScalarRow.ofImpureType? type == some row &&
        match ToClight.findLocal? name locals with
        | some binding =>
            binding.identifier == target.1 && row.isCType binding.type &&
              binding.kind == .variable && row.isCType target.2
        | none => false
  | _, _, _ => false

/-- `parameterReady` is sound. -/
theorem of_parameterReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameter : Param .impure}
    {target : Clight.Ident × Clight.CType}
    (checked : parameterReady directContext locals parameter target = true) :
    ParameterReady directContext locals parameter target := by
  unfold parameterReady at checked
  split at checked
  · next row type name surfaceType parameterRow localType emitted =>
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨typeRow, bindingChecked⟩ := checked
      have type_eq := ScalarRow.eq_of_ofImpureType? typeRow
      subst type_eq
      have surface_eq : surfaceType = row.surfaceType := by
        have translated := Direct.Context.local_type emitted localType
        rw [ScalarRow.ofImpureType_eq] at translated
        cases translated
        rfl
      subst surface_eq
      split at bindingChecked
      · next binding lookup =>
          simp only [Bool.and_eq_true, beq_iff_eq] at bindingChecked
          obtain ⟨⟨⟨identifier_eq, bindingType⟩, kind_eq⟩, targetType⟩ := bindingChecked
          exact ⟨row, name, binding, ScalarRow.eq_of_ofImpureType? parameterRow, localType,
            emitted, lookup, identifier_eq, ScalarRow.eq_of_isCType bindingType, kind_eq,
            ScalarRow.eq_of_isCType targetType⟩
      · cases bindingChecked
  · cases checked

/-- The check of `ParameterReady` for each parameter and its lowered C parameter. -/
def parametersReady (directContext : Direct.Context) (locals : List ToClight.LocalBinding) :
    List (Param .impure) → List (Clight.Ident × Clight.CType) → Bool
  | [], [] => true
  | parameter :: parameters, target :: targets =>
      parameterReady directContext locals parameter target &&
        parametersReady directContext locals parameters targets
  | _, _ => false

/-- `parametersReady` is sound. -/
theorem of_parametersReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      parametersReady directContext locals parameters targets = true →
      List.Forall₂ (ParameterReady directContext locals) parameters targets
  | [], [], _ => .nil
  | [], _ :: _, checked => by simp [parametersReady] at checked
  | _ :: _, [], checked => by simp [parametersReady] at checked
  | _ :: _, _ :: _, checked => by
      simp only [parametersReady, Bool.and_eq_true] at checked
      exact .cons (of_parameterReady checked.1) (of_parametersReady checked.2)

/-! ## The entry facts -/

/-- Lowered C parameters checked by `ParameterReady` have by-value types. -/
theorem byValueType_of_parametersReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      List.Forall₂ (ParameterReady directContext locals) parameters targets →
      ∀ target ∈ targets, ClightSemantics.ByValueType target.2
  | [], [], .nil, _, member => by simp at member
  | _ :: _, _ :: _, .cons head tail, target, member => by
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨row, _, _, _, _, _, _, _, _, _, targetType⟩ := head
        rw [targetType]
        exact row.byValueType
      · exact byValueType_of_parametersReady tail target member

/--
The Clight values of typed scalar arguments are canonical for the by-value
types of the lowered C parameters.
-/
theorem canonical_of_parametersReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameters : List (Param .impure)}
    {targets : List (Clight.Ident × Clight.CType)}
    {arguments : List CertiLean.Runtime.Scalar}
    (ready : List.Forall₂ (ParameterReady directContext locals) parameters targets)
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = parameters.map (·.type)) :
    List.Forall₂
      (fun target value =>
        ∃ chunk, accessMode target.2 = .byValue chunk ∧ Scalar.CanonicalFor target.2 value)
      targets (arguments.map scalarValue) := by
  induction ready generalizing arguments with
  | nil =>
      cases arguments with
      | nil => exact .nil
      | cons _ _ => simp at typed
  | cons head _ inductionHypothesis =>
      cases arguments with
      | nil => simp at typed
      | cons argument arguments =>
          simp only [List.map_cons, List.cons.injEq] at typed ⊢
          obtain ⟨row, _, _, parameterType, _, _, _, _, _, _, targetType⟩ := head
          refine .cons ?_ (inductionHypothesis typed.2)
          rw [targetType]
          exact ⟨row.chunk, row.accessMode_eq,
            ScalarRow.canonical (ScalarRow.ofScalar_of_impureType (typed.1.trans parameterType))⟩

/--
The facts the entry needs about one parameter and its argument: the parameter
facts with its lowered C parameter, the argument's type, and the argument
stored in the parameter's local block.
-/
def ArgumentEntry (directContext : Direct.Context) (locals : List ToClight.LocalBinding)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (entryMemory : Memory.State) (parameter : Param .impure)
    (argument : CertiLean.Runtime.Scalar) : Prop :=
  argument.impureType = parameter.type ∧
    ∃ target, ParameterReady directContext locals parameter target ∧
      ∃ block, entryLocals target.1 = some (block, target.2) ∧
        Memory.dereference target.2 entryMemory block Offset.zero .full
          (scalarValue argument)

/-- The argument entries of the parameters at a function entry. -/
theorem argumentEntries {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryMemory : Memory.State}
    {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)}
    {arguments : List CertiLean.Runtime.Scalar}
    (ready : List.Forall₂ (ParameterReady directContext locals) parameters targets)
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = parameters.map (·.type))
    (stored :
      List.Forall₂
        (fun target value =>
          ∃ block, entryLocals target.1 = some (block, target.2) ∧
            Memory.dereference target.2 entryMemory block Offset.zero .full value)
        targets (arguments.map scalarValue)) :
    List.Forall₂ (ArgumentEntry directContext locals entryLocals entryMemory)
      parameters arguments := by
  induction ready generalizing arguments with
  | nil =>
      cases arguments with
      | nil => exact .nil
      | cons _ _ => simp at typed
  | cons head _ inductionHypothesis =>
      cases arguments with
      | nil => simp at typed
      | cons argument arguments =>
          simp only [List.map_cons, List.cons.injEq] at typed stored
          cases stored with
          | cons storedHead storedTail =>
              exact .cons ⟨typed.1, _, head, storedHead⟩
                (inductionHypothesis typed.2 storedTail)

/-! ## The root invariant's parameter data -/

/-- The lexical origins of the parameters checked by `ParameterReady`. -/
theorem entryOrigins {directContext : Direct.Context} {loweringState : ToClight.State} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      List.Forall₂ (ParameterReady directContext loweringState.locals) parameters targets →
      Nonempty
        (ParameterVariableData
          (LocalBindingOrigin directContext LP64ClightContext.context
            loweringState)
          parameters)
  | [], [], .nil => ⟨.nil⟩
  | _ :: _, _ :: _, .cons head tail => by
      obtain ⟨row, name, binding, _, _, emitted, lookup, _, bindingType, kind, _⟩ := head
      obtain ⟨rest⟩ := entryOrigins tail
      exact ⟨.cons {
        sourceName := name
        sourceSurfaceType := row.surfaceType
        binding := binding
        localEmission := emitted
        bindingLookup := lookup
        typeTranslation := by rw [bindingType]; exact row.ofType_eq
        variableKind := kind } rest⟩

/-- The captured reads of the parameters at a function entry. -/
noncomputable def entryReads
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {entryMemory : Memory.State}
    {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Scalar}
    (entries :
      List.Forall₂
        (ArgumentEntry directContext loweringState.locals entryLocals entryMemory)
        parameters arguments) :
    ScopedCapturedReadBoundary program runtime directContext
      (Scope.empty.addParams parameters) loweringState entryLocals entryTemps allocation
      entryMemory (entryState parameters arguments) where
  capture {_} {_} _ sourceRead := Classical.choice (by
    obtain ⟨parameter, argument, member, rfl, rfl⟩ := entryState_read sourceRead
    obtain ⟨_, ⟨identifier, type⟩, ⟨row, name, ⟨sourceName, bindingIdentifier, bindingType,
        bindingKind⟩, _, _, emitted, lookup, identifier_eq, bindingType_eq, kind, targetType⟩,
        block, localLookup, stored⟩ := forall₂_of_mem_zip entries member
    simp only at identifier_eq bindingType_eq kind targetType localLookup stored
    subst identifier_eq bindingType_eq targetType kind
    exact ⟨{
      sourceName := name
      sourceSurfaceType := row.surfaceType
      sourceBinding := ⟨sourceName, bindingIdentifier, row.ctype, .variable⟩
      readBlock := block
      targetValue := scalarValue argument
      argumentEmission := emitted
      sourceBindingLookup := lookup
      sourceTypeTranslation := row.ofType_eq
      sourceKind := rfl
      sourceLocalLookup := localLookup
      valueRelated := {
        representation := valueRelation_scalarValue _ argument
        allocated := trivial }
      targetObjectCasted := fun same => absurd same row.surfaceType_ne_leanObjectPointer
      evaluation := by
        cases row <;> exact .lvalue (.local localLookup) stored }⟩)

/-- The entry state of checked parameters is typed by the emitter context. -/
theorem entryState_typed {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryMemory : Memory.State}
    {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Scalar}
    (entries :
      List.Forall₂ (ArgumentEntry directContext locals entryLocals entryMemory)
        parameters arguments) :
    SourceStateTyped directContext (entryState parameters arguments) := by
  intro fvarId value read
  obtain ⟨parameter, argument, member, rfl, rfl⟩ := entryState_read read
  obtain ⟨argumentType, _, ⟨row, _, _, parameterType, localType, _⟩, _⟩ :=
    forall₂_of_mem_zip entries member
  refine ⟨row.impureType, localType, ?_⟩
  rw [← parameterType, ← argumentType]
  exact .scalar argument

/-! ## The emitter's local names -/

/-- The C names of the local table: each local with the C name of its binder. -/
def localCNames (locals : Resolve.LocalTable) : List (FVarId × String) :=
  locals.letDecls.map (fun entry => (entry.1, Direct.binderName entry.2.binderName)) ++
    locals.params.map (fun entry => (entry.1, Direct.binderName entry.2.binderName)) ++
    locals.funDecls.map (fun entry => (entry.1, Direct.binderName entry.2.binderName))

/-- The C name the local table gives a local is one of its C names. -/
theorem mem_localCNames {locals : Resolve.LocalTable} {fvarId : FVarId} {name : String}
    (found : Resolve.surfaceLocalName? locals fvarId = some name) :
    (fvarId, name) ∈ localCNames locals := by
  unfold Resolve.surfaceLocalName? Resolve.localBinderName? at found
  rw [Utf8.FVarId.bytesBEq_eq] at found
  unfold localCNames
  split at found
  · next declaration lookup =>
      simp only [Option.map_some, Option.some.injEq] at found
      subst found
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (f := fun entry : FVarId × LetDecl .impure =>
          (entry.1, Direct.binderName entry.2.binderName)) (mem_of_lookup lookup)))
  · split at found
    · next parameter lookup =>
        simp only [Option.map_some, Option.some.injEq] at found
        subst found
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun entry : FVarId × Param .impure =>
            (entry.1, Direct.binderName entry.2.binderName)) (mem_of_lookup lookup)))
    · split at found
      · next declaration lookup =>
          simp only [Option.map_some, Option.some.injEq] at found
          subst found
          exact List.mem_append_right _
            (List.mem_map_of_mem (f := fun entry : FVarId × FunDecl .impure =>
              (entry.1, Direct.binderName entry.2.binderName)) (mem_of_lookup lookup))
      · simp at found

/-- In a list of pairs without repeated second components, the second component determines the first. -/
theorem eq_of_mem_of_nodup_snd {α β : Type _} :
    ∀ {entries : List (α × β)}, (entries.map Prod.snd).Nodup →
      ∀ {left right : α} {value : β},
        (left, value) ∈ entries → (right, value) ∈ entries → left = right
  | [], _, _, _, _, member, _ => by simp at member
  | head :: tail, nodup, left, right, value, leftMember, rightMember => by
      simp only [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp leftMember with leftHead | leftTail <;>
        rcases List.mem_cons.mp rightMember with rightHead | rightTail
      · rw [← leftHead] at rightHead
        exact (Prod.mk.inj rightHead).1.symm
      · subst leftHead
        exact absurd (List.mem_map_of_mem (f := Prod.snd) rightTail) nodup.1
      · subst rightHead
        exact absurd (List.mem_map_of_mem (f := Prod.snd) leftTail) nodup.1
      · exact eq_of_mem_of_nodup_snd nodup.2 leftTail rightTail

/--
The emitter gives distinct locals distinct C names when its names are those
of a local table whose C names have no duplicates.
-/
theorem localNamesInjective_of_nodup {directContext : Direct.Context}
    {locals : Resolve.LocalTable}
    (localName_eq :
      ∀ fvarId, directContext.localName fvarId = Resolve.surfaceLocalName? locals fvarId)
    (nodup : ((localCNames locals).map Prod.snd).Nodup) :
    LocalNamesInjective directContext := by
  intro leftId rightId leftName rightName leftType rightType leftEmitted rightEmitted
    different same
  obtain ⟨_, _, _, leftShape, leftLookup, _⟩ := Direct.Context.local_certificate leftEmitted
  obtain ⟨_, _, _, rightShape, rightLookup, _⟩ := Direct.Context.local_certificate rightEmitted
  cases leftShape
  cases rightShape
  rw [localName_eq] at leftLookup rightLookup
  subst same
  exact different
    (eq_of_mem_of_nodup_snd nodup (mem_localCNames leftLookup) (mem_localCNames rightLookup))

/--
The emitter gives distinct locals distinct C names in the context of a declaration of a resolved
function section whose local C names have no duplicates.
-/
theorem localNamesInjective_forDeclaration {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary} {declaration : Decl .impure}
    (nodup : ((localCNames resolved.internalized.locals).map Prod.snd).Nodup) :
    LocalNamesInjective (FunctionContext.forDeclaration (resolved.context runtime) declaration) :=
  localNamesInjective_of_nodup (Resolve.FunctionSection.context_localName resolved runtime) nodup

/-! ## The lowering's identifiers -/

/-- The check that each lowering binding's identifier is the LP64 identifier of its name. -/
def identifiersAgree (state : ToClight.State) : Bool :=
  state.locals.all fun binding =>
    LP64ClightContext.context.identifier binding.sourceName == some binding.identifier

/-- A binding found by `findLocal?` is in the list and has the name looked up. -/
theorem findLocal?_spec {name : String} :
    ∀ {locals : List ToClight.LocalBinding} {binding : ToClight.LocalBinding},
      ToClight.findLocal? name locals = some binding →
        binding ∈ locals ∧ binding.sourceName = name
  | [], _, found => by simp [ToClight.findLocal?] at found
  | head :: tail, binding, found => by
      simp only [ToClight.findLocal?] at found
      split at found
      · next same =>
          cases found
          exact ⟨List.mem_cons_self .., same⟩
      · obtain ⟨member, same⟩ := findLocal?_spec found
        exact ⟨List.mem_cons_of_mem _ member, same⟩

/-- `identifiersAgree` is sound. -/
theorem sourceIdentifiersAgree_of_check {state : ToClight.State}
    (checked : identifiersAgree state = true) :
    state.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  obtain ⟨member, rfl⟩ := findLocal?_spec found
  exact beq_iff_eq.mp (List.all_eq_true.mp checked binding member)

end CertiLean.EndToEnd
