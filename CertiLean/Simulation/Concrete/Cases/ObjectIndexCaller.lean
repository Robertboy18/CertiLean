/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Memory.ActiveLocals
import CertiLean.Simulation.Concrete.Cases.ObjTagNat
import CertiLean.Simulation.Concrete.Heap.Call
import CertiLean.Simulation.Concrete.Layers.Includes
import CertiLean.Tactic.ClightSteps

/-!
# The LP64 caller of `lean_obj_tag_nat`

The caller passes only its final object pointer to `lean_obj_tag_nat` and returns the boxed result
through a local. `layout?` keeps the types of the ignored parameters; `Layout.Matches` also
requires the entire lowered function to agree. The execution uses the header with external
`lean_is_scalar` on both represented constructor pointers and tagged immediates. Its fresh local
blocks need not survive, but every block that existed before entry is preserved.
-/

namespace CertiLean.EmitC.ObjectIndexTarget

open CompCert.V318 Concrete

/-- Translate a C source name using the LP64 lowering's identifier map. -/
abbrev ident := LP64ClightContext.sourceIdentifier
/-- Object-pointer ABI type of the discriminant, result local and return value. -/
abbrev pointer := UIntHeaderClight.objectPointer (ident "lean_object")
/-- Global name the caller resolves, not the caller's own name. -/
abbrev symbol := ident "lean_obj_tag_nat"
/-- Internal unary callee as lowered from the C header. -/
abbrev wrapper := ObjectTagNatClight.objectTagNatFunction ident

/-- The emitted caller's ignored formals, discriminant, and local names. -/
structure Layout where
  ignored : List (Clight.Ident × Clight.CType)
  argument : Clight.Ident
  result : Clight.Ident
  temporary : Clight.Ident
  start : Clight.Ident

/-- Reconstruct the complete Clight function, including its call temporary and result local. -/
def Layout.function (layout : Layout) : Clight.Function :=
  let arg := Clight.Expr.variable layout.argument pointer
  let dst := Clight.Expr.variable layout.result pointer
  let callee := Clight.Expr.variable symbol (.function [pointer] pointer Clight.defaultCallingConvention)
  let save := Clight.Statement.makeSeq [.call (some layout.temporary) callee [arg],
    .assign dst (.tempVariable layout.temporary pointer)]
  { returnType := pointer, callingConvention := Clight.defaultCallingConvention,
    parameters := layout.ignored ++ [(layout.argument, pointer)],
    variables := [(layout.result, pointer)], temporaries := [(layout.temporary, pointer)],
    body := .label layout.start (.sequence save (.sequence .skip (.return (some dst)))) }

/-- Parameters and variables occupy the local environment; temporaries and labels do not. -/
def Layout.names (layout : Layout) := layout.ignored.map Prod.fst ++ [layout.argument, layout.result]

private instance (type : Clight.CType) : Decidable (ClightSemantics.ByValueType type) :=
  match type with
  | .int .. => isTrue (.int _ _ _)
  | .long .. => isTrue (.long _ _)
  | .float .. => isTrue (.float _ _)
  | .pointer .. => isTrue (.pointer _ _)
  | .void | .array .. | .function .. | .struct .. | .union .. => isFalse fun absent => nomatch absent

/-- Exact function equality, by-value entry, and local-name conditions for global resolution. -/
def Layout.Matches (layout : Layout) (fn : Clight.Function) : Prop :=
  fn = layout.function ∧ layout.names.Nodup ∧ symbol ∉ layout.names ∧
    ∀ param ∈ layout.ignored, ClightSemantics.ByValueType param.2

/-- Recover distinct names and a by-value prefix; the call operand is checked separately. -/
def layout? (fn : Clight.Function) : Option Layout := do
  let (argument, _) :: reversed ← pure fn.parameters.reverse | none
  let [(result, _)] := fn.variables | none
  let [(temporary, _)] := fn.temporaries | none
  let .label start _ := fn.body | none
  let layout := Layout.mk reversed.reverse argument result temporary start
  if layout.names.Nodup ∧ symbol ∉ layout.names ∧
      ∀ param ∈ layout.ignored, ClightSemantics.ByValueType param.2 then some layout else none

/-- Combine the name checks from `layout?` with an independent check of the complete function. -/
theorem matches_of_layout? {fn layout} (found : layout? fn = some layout)
    (body : fn = layout.function) : layout.Matches fn := by
  refine ⟨body, ?_⟩
  unfold layout? at found
  simp only [pure, bind, Option.bind] at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> cases found
  assumption

open ClightSemantics GeneratedMain Concrete.Runtime IsScalarRuntimeLayer
open CertiLean.Simulation.Concrete.Heap (HeapBoundary)

/-- Identifiers supplied by the generated-main inline header. -/
abbrev headerIds := Program.GeneratedMainInlineHeader.identifiers
/-- The definition required by the caller's internal call to `lean_obj_tag_nat`. -/
abbrev wrapperEntry : Clight.Ident × Clight.GlobDef := (symbol, .function (.internal wrapper))

/-- The unary callee and the `lean_obj_tag`/`lean_box` slice belong to the same checked program. -/
structure Bindings (program : CheckedProgram) : Prop where
  member : wrapperEntry ∈ program.input.definitions
  header : ∃ boxIds, ident "lean_box" = boxIds.box ∧ Clight1ObjectTagNatSlice program headerIds boxIds

private theorem lastMember {model : Model} {params : List (Clight.Ident × Clight.CType)}
    {values : List model.Value} (length : params.length = values.length)
    (argument : Clight.Ident) (value : model.Value) :
    ParameterValueMember (model := model) argument pointer value
      (params ++ [(argument, pointer)]) (values ++ [value]) := by
  induction params generalizing values with
  | nil => cases values <;> simp_all; exact .head [] []
  | cons param params ih =>
    cases values with
    | nil => simp at length
    | cons head tail => exact .tail param.1 param.2 head (ih (by simpa using length))

/-- Seven caller steps precede the unary call's execution and six follow it. The last step returns
the boxed tag; resuming an enclosing caller is a separate `returnState` step. -/
def Runs (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) (fn : Clight.Function)
    (arguments : List Value) (initial final : Memory.State) (tag : Nat) : Prop :=
  let silent := (clightModel program runtime).emptyTrace
  ∃ innerTraces, ∀ continuation,
    Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
      (.calling (.internal fn) arguments continuation initial)
      (List.replicate 7 silent ++ (innerTraces ++ List.replicate 6 silent))
      (.returning (.long (taggedWord tag)) continuation.callContinuation final)

/-- Run the caller and preserve every pre-entry block. Only the final argument is read;
an ignored argument may alias it, and the ignored prefix may be empty. -/
theorem framed {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (included : Includes runtime) (bindings : Bindings program) {layout : Layout} {fn : Clight.Function}
    (matched : layout.Matches fn) {projectionIds reserved allocation state memory}
    (world : AllocationStateRelation projectionIds reserved allocation state memory)
    {source : CertiLean.Runtime.Value} {target : Value} (related : allocation.ValueRelation source target)
    {tag : Nat} (read : Source.Model.objectTag? state source = some tag) (ignored : List Value)
    (arity : layout.ignored.length = ignored.length) :
    allocation.ValueRelation (.tagged tag) (.long (taggedWord tag)) ∧
      ∃ final, memory.PreservesExistingBlocks final ∧ Runs program runtime fn (ignored ++ [target]) memory final tag := by
  suffices ∀ base, allocation.ValueRelation (.tagged tag) (.long (taggedWord tag)) ∧
      ∃ final, memory.PreservesExistingBlocks final ∧ Runs program (extend base) fn (ignored ++ [target]) memory final tag by
    simpa only [extend_eq_of_includes included] using this runtime
  intro base
  obtain ⟨rfl, distinct, unshadowed, prefixByValue⟩ := matched
  let rt := extend base
  let fn := layout.function
  let args := ignored ++ [target]
  have names : (fn.parameters ++ fn.variables).map Prod.fst = layout.names := by
    simp [fn, Layout.function, Layout.names]
  obtain ⟨locals, temps, body, entry⟩ := Laws.functionEntry_nonempty program rt fn args memory
    (names ▸ distinct) (by
      intro param member
      change param ∈ layout.ignored ++ [(layout.argument, pointer)] at member
      rcases List.mem_append.mp member with prefixMember | last
      · exact prefixByValue param prefixMember
      · obtain rfl := List.mem_singleton.mp last
        exact .pointer _ _)
    (by simp [fn, Layout.function, args, arity])
  obtain ⟨discriminant, caseTag⟩ := Source.Model.objectTag?_eq_some.1 read
  have cast : CastedValue (clightModel program rt) pointer target := by
    cases discriminant <;> cases related.representation <;> exact fun _ => rfl
  let byValue := Laws.byValueAssignment program rt
  have argMember : ParameterValueMember (model := clightModel program rt) layout.argument pointer target
      fn.parameters args := lastMember (model := clightModel program rt) (params := layout.ignored)
        (values := ignored) arity layout.argument target
  obtain ⟨_, lookup, loaded⟩ := entry.parameterDereference (Laws.assignmentSeparation program rt)
    (Memory.functionEntry_localBlocksInjective program rt entry) argMember
    (byValue.byValueReadback (.pointer _ _) cast)
  obtain ⟨_, resultLookup⟩ := entry.localLookup (show (layout.result, pointer) ∈ fn.parameters ++ fn.variables
    from List.mem_append_right _ (List.mem_singleton_self _))
  let frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨_, extension, _, bodyWorld⟩ := world.preserveTarget frame.preserved
  obtain ⟨boxIds, boxName, slice⟩ := bindings.header
  obtain ⟨resultRelation, returned, ⟨inner⟩, preserved⟩ := exists_clight1ObjectTagNatCallee program base slice
    LP64ClightContext.sourceIdentifier_injective rfl boxName rfl bodyWorld (related.transport extension)
    discriminant caseTag layout.temporary locals temps
  have tagFits : tag < 2 ^ 63 := by cases resultRelation.representation; assumption
  refine ⟨⟨.tagged tag tagFits, trivial⟩, ?_⟩
  let resolve := (Laws.globalEnvironment program rt body).resolveFunctionMember slice.objectTag.namesNodup
    bindings.member locals (entry.localAbsent (names ▸ unshadowed))
  obtain ⟨stored, assign, last⟩ := (frame.afterCall preserved).store entry resultLookup (.pointer _ _)
    (.long (taggedWord tag))
  have resultRead := byValue.byValueReadback (type := pointer) (.pointer _ _) (fun _ => rfl) assign
  obtain ⟨final, freed, framePreserved⟩ := last.free entry
  refine ⟨final, framePreserved, inner.traces, fun continuation => ?_⟩
  refine .cons (.internalFunction entry) <| .cons .label <| .cons .sequence <| .cons .sequence <|
    .cons .sequence <| .cons .skipSequence <| .cons (.call (argumentTypes := [pointer]) (resultType := pointer)
      (convention := Clight.defaultCallingConvention) rfl (resolve.evaluation temps)
      (.cons (.lvalue (.local lookup) loaded) (cast body) .nil) resolve.findFunction rfl) ?_
  refine (inner.execute fn _).trans ?_
  exact .cons .skipSequence <| .cons (.assign (.local resultLookup)
    Tactic.ClightSteps.EvalExpr.temp_set_self rfl assign) <| .cons .skipSequence <|
    .cons .sequence <| .cons .skipSequence <| .single (.returnSome (.lvalue (.local resultLookup) resultRead) rfl freed)

/-- The physical run preserves the heap boundary, source frontier and count headroom.
The concrete frontier may advance when the caller allocates its locals. -/
theorem counted {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (included : Includes runtime) (bindings : Bindings program) {layout : Layout} {fn : Clight.Function}
    (matched : layout.Matches fn) {projectionIds reserved shapes headroom allocation state memory}
    (world : HeapBoundary projectionIds reserved shapes headroom allocation state memory)
    {source : CertiLean.Runtime.Value} {target : Value} (related : allocation.ValueRelation source target)
    {tag : Nat} (read : Source.Model.objectTag? state source = some tag) (ignored : List Value)
    (arity : layout.ignored.length = ignored.length) :
    ∃ final later, memory.PreservesExistingBlocks final ∧
      Runs program runtime fn (ignored ++ [target]) memory final tag ∧
      allocation.Extends later ∧ later.sourceNext = allocation.sourceNext ∧
      HeapBoundary projectionIds reserved shapes headroom later state final ∧
      later.ValueRelation (.tagged tag) (.long (taggedWord tag)) := by
  obtain ⟨value, final, frame, run⟩ := framed included bindings matched world.relation related read ignored arity
  obtain ⟨later, extension, next, boundary⟩ := world.preserveTarget frame
  exact ⟨final, later, frame, run, extension, next, boundary, value.transport extension⟩

private theorem splitArguments {allocation : BlockAllocation} {value : CertiLean.Runtime.Value}
    (prefixArgs : List CertiLean.Runtime.Value) {targets : List Value}
    (related : allocation.ArgumentsRelation (prefixArgs ++ [value]) targets) :
    ∃ front last, targets = front ++ [last] ∧ prefixArgs.length = front.length ∧
      allocation.ValueRelation value last := by
  induction prefixArgs generalizing targets with
  | nil => cases related with | cons head tail => cases tail; exact ⟨[], _, rfl, rfl, head⟩
  | cons first rest ih =>
    cases related with
    | cons firstRelated tail =>
      obtain ⟨front, last, rfl, length, valueRel⟩ := ih tail
      exact ⟨_ :: front, last, rfl, congrArg Nat.succ length, valueRel⟩

/-- Resume an arbitrary caller with the represented tag, without changing the source state. -/
theorem clightCallRun {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (included : Includes runtime) (bindings : Bindings program) {layout : Layout} {fn : Clight.Function}
    (matched : layout.Matches fn) {projectionIds : ProjectionHeaderClight.Identifiers}
    (ignored : List CertiLean.Runtime.Value) (arity : layout.ignored.length = ignored.length)
    {state value tag} (read : Source.Model.objectTag? state value = some tag)
    {resultTyped : CertiLean.Runtime.Value → Prop} (typed : resultTyped (.tagged tag)) :
    ClightCallRun program runtime projectionIds fn resultTyped (ignored ++ [value]) state state (.tagged tag) := by
  intro reserved allocation memory arguments caller locals temps continuation temporary world valid related _casted
  obtain ⟨front, target, rfl, length, valueRel⟩ := splitArguments ignored related
  obtain ⟨result, final, frame, traces, run⟩ := framed included bindings matched world valueRel read front
    (arity.trans length)
  obtain ⟨later, extension, _, laterWorld⟩ := world.preserveTarget frame
  exact ⟨_, final, later, _, (run (.call (some temporary) caller locals temps continuation)).trans
    (.single .returnState), extension, frame.preservesReservedBlocks valid, laterWorld, result.transport extension, typed⟩

/-- Return with the incoming count headroom unchanged, without a heap-shape premise.
Apply `CountedClightCallReturn.callRun` to resume the enclosing caller. -/
theorem countedReturn {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (included : Includes runtime) (bindings : Bindings program) {layout : Layout} {fn : Clight.Function}
    (matched : layout.Matches fn) {projectionIds : ProjectionHeaderClight.Identifiers} (headroom : Nat)
    (ignored : List CertiLean.Runtime.Value) (arity : layout.ignored.length = ignored.length)
    {state value tag} (read : Source.Model.objectTag? state value = some tag)
    {resultTyped : CertiLean.Runtime.Value → Prop} (typed : resultTyped (.tagged tag)) :
    CountedClightCallReturn program runtime projectionIds fn resultTyped headroom headroom (ignored ++ [value])
      state state (.tagged tag) := by
  intro reserved allocation memory arguments world counts valid related _casted
  obtain ⟨front, target, rfl, length, valueRel⟩ := splitArguments ignored related
  obtain ⟨result, final, frame, traces, run⟩ := framed included bindings matched world valueRel read front
    (arity.trans length)
  obtain ⟨later, extension, _, laterWorld⟩ := world.preserveTarget frame
  exact ⟨_, final, later, _, run .stop, extension, frame.preservesReservedBlocks valid, laterWorld,
    counts.preserveTarget world extension frame, result.transport extension, typed⟩

end CertiLean.EmitC.ObjectIndexTarget
