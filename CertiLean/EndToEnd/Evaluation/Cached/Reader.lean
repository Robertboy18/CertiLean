/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Once.ObjectCold
public import CertiLean.Source.Claim.FixedCall
public import CertiLean.Source.Claim.Memory

/-! # Reading filled object cells in a live frame and in a nullary getter -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

open ClightSemantics

/-- The pointer type of the Lean object returned by `lean_obj_once`. -/
def objectType := OnceHeaderClight.objectPointerType
  (lp64OnceIds "lean_obj_once" "lean_obj_once_cold")

variable {input : Closing.Input}

/-- The body of the nullary getter. The persistent increment, if emitted, is a skip. -/
def body (read : input.ObjectColdRead) (label dest tmp : Clight.Ident) (skip : Bool) :
    Clight.Statement :=
  let ids := lp64OnceIds "lean_obj_once" "lean_obj_once_cold"
  let dst := Clight.Expr.variable dest objectType
  let ret := Clight.Statement.return (some dst)
  .label label (.sequence
    (.sequence (.sequence .skip (typedOnceReadCall ids objectType read.slot read.cell read.init tmp))
      (.assign dst (.tempVariable tmp objectType)))
    (if skip then .sequence .skip ret else ret))

/-- Everything needed at the C entry. The identifiers are those of the lowered file. -/
structure Getter (read : input.ObjectColdRead)
    (label dest tmp : Clight.Ident) (skip : Bool) : Prop where
  initializer : read.initFunction.parameters = []
  params : input.function.parameters = []
  vars : input.function.variables = [(dest, objectType)]
  result : input.function.returnType = objectType
  code : input.function.body = body read label dest tmp skip

/-- Both branches of the shape check return the same local. -/
private theorem suffix {p : CheckedProgram} {rt : Runtime.Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel p rt)}
    {temps : TempEnvironment (clightModel p rt)} {m m' : Memory.State} {v : Value} {e : Clight.Expr}
    (skip : Bool) (eval : EvalExpr (clightModel p rt) locals temps m e v)
    (cast : (clightModel p rt).cast v e.typeOf fn.returnType m = some v)
    (free : (clightModel p rt).freeLocals ((clightModel p rt).blocksOfLocals locals) m m') :
    ∃ traces, Steps (clightModel p rt) (Clight1FunctionEntry p rt)
      (.executing fn (if skip then .sequence .skip (.return (some e)) else .return (some e))
        .stop locals temps m) traces (.returning v .stop m') := by
  cases skip
  · exact ⟨_, .cons (.returnSome eval cast free) (.refl _)⟩
  · exact ⟨_, .cons .sequence (.cons .skipSequence (.cons (.returnSome eval cast free) (.refl _)))⟩

/-- The identifiers shared by an object slot and its once-cell reader. -/
def objectIds := lp64OnceIds "lean_obj_once" "lean_obj_once_cold"

/-- Execute the inline reader in any caller frame. A filled cell takes
the warm branch, so no condition on the initializer's behavior is needed.
The returned word may denote either a scalar or a heap object. -/
theorem readWord {rt : Runtime.Interface} {xs : List Value} {m start t : Memory.State}
    {locals : LocalEnvironment (clightModel input.program rt)}
    {initial : TempEnvironment (clightModel input.program rt)}
    {slot cell init dest tmp : Clight.Ident} {sb cb ib block : Block} {v : Value}
    (entry : FunctionEntry1 (clightModel input.program rt) (allocator input.program rt)
      input.function xs m locals initial start)
    (frame : Memory.ActiveLocals input.program rt locals m t)
    (temps : TempEnvironment (clightModel input.program rt))
    (lookup : locals.lookup dest = some (block, objectType))
    (defined : (objectIds.once, .function (.internal
        (OnceHeaderClight.clight1TypedFunction objectIds objectType))) ∈
      input.program.input.definitions)
    (absent : ∀ x ∈ [objectIds.once, slot, cell, init], locals x = none)
    (slotSymbol : (Global.ofProgram input.program.input).findSymbol slot = some sb)
    (cellSymbol : (Global.ofProgram input.program.input).findSymbol cell = some cb)
    (initSymbol : (Global.ofProgram input.program.input).findSymbol init = some ib)
    (slotValid : m.validBlock sb) (cellValid : m.validBlock cb)
    (ready : m.load .int32 cb 0 = some (.int 1))
    (cached : m.load .int64 sb 0 = some v)
    (cast : CastedValue (clightModel input.program rt) objectType v)
    (tail : Clight.Statement) :
    ∃ later u, t.PreservesExistingBlocks later ∧
      Memory.assign input.program.composites objectType later block Offset.zero .full v u ∧
      Memory.ActiveLocals input.program rt locals m u ∧
      ∃ tr, Steps (clightModel input.program rt) (Clight1FunctionEntry input.program rt)
        (.executing input.function
          (.sequence (.sequence (.sequence .skip (typedOnceReadCall objectIds objectType slot cell init tmp))
            (.assign (.variable dest objectType) (.tempVariable tmp objectType))) tail)
          .stop locals temps t) tr
        (.executing input.function tail .stop locals (temps.set tmp v) u) := by
  have names := input.programCertificate.definitionNamesNodup
  let resolved := typedOnceResolution (program := input.program) (runtime := rt) (ids := objectIds)
    (valueType := objectType) t locals names defined (absent _ (by simp))
  have args := typedOnceReadArguments_evaluation (program := input.program) (runtime := rt)
    (ids := objectIds) (valueType := objectType) (temps := temps) (memory := t)
    (absent _ (by simp)) (absent _ (by simp)) (absent _ (by simp)) slotSymbol cellSymbol initSymbol
  have kept := frame.preserved
  obtain ⟨later, more, call⟩ := typedOnceReadStatement_warm
    (program := input.program) (runtime := rt) (ids := objectIds) (valueType := objectType)
    (chunk := .int64) (temporary := tmp) (caller := input.function)
    (slotOffset := Offset.zero) (cellOffset := Offset.zero) (target := v)
    rfl (lp64OnceIds_separated _ _)
    (lp64OnceIds_stateOffset _ _ input.inlineClosure)
    (kept.validBlock slotValid) (kept.validBlock cellValid)
    ((kept.load cellValid .int32 0).symm.trans ready)
    ((kept.load slotValid .int64 0).symm.trans cached)
    (fun m => cast m) resolved args
  obtain ⟨assigned, assign, next⟩ := (frame.afterCall more).store entry lookup (.pointer _ _) v
  obtain ⟨_, left⟩ := call (.variable dest objectType) (.sequence tail .stop)
    (.local lookup) (cast later) assign
  exact ⟨later, assigned, more, assign, next, _,
    .cons .sequence <| left.trans <| .single .skipSequence⟩

/-- On the warm path the only assignments go into the frames of the getter and the
inline header. In particular the returned pointer still refers to the same bytes. -/
theorem Getter.run {read : input.ObjectColdRead} {label dest tmp : Clight.Ident} {skip : Bool}
    (getter : Getter read label dest tmp skip) (rt : Runtime.Interface)
    {m : Memory.State} {slot cell root : Block}
    (slotSymbol : (Global.ofProgram input.program.input).findSymbol read.slot = some slot)
    (cellSymbol : (Global.ofProgram input.program.input).findSymbol read.cell = some cell)
    (slotValid : m.validBlock slot) (cellValid : m.validBlock cell)
    (ready : m.load .int32 cell 0 = some (.int 1))
    (cached : m.load .int64 slot 0 = some (.pointer root Offset.zero)) :
    ∃ last traces, m.PreservesExistingBlocks last ∧
      Steps (clightModel input.program rt) (Clight1FunctionEntry input.program rt)
        (.calling (.internal input.function) [] .stop m) traces
        (.returning (.pointer root Offset.zero) .stop last) := by
  let ids := lp64OnceIds "lean_obj_once" "lean_obj_once_cold"
  let dst := Clight.Expr.variable dest objectType
  let target := Value.pointer root Offset.zero
  let mdl := clightModel input.program rt
  obtain ⟨locals, temps, first, entry⟩ :=
    functionEntry_nonempty input.program rt input.function [] m
      (by simp [getter.params, getter.vars]) (by simp [getter.params]) (by simp [getter.params])
  obtain ⟨block, lookup⟩ := entry.variableLookup (identifier := dest) (type := objectType)
    (by rw [getter.vars]; exact .head _)
  have absent : ∀ x ∈ [ids.once, read.slot, read.cell, read.init], locals x = none :=
    fun x mem => entry.localAbsent ((Closing.Input.of_onceReadCheck read.checked).notLocal x mem)
  have names := input.programCertificate.definitionNamesNodup
  let init := (globalEnvironment input.program rt first).resolveFunctionMemberWithoutLocals names
    (input.lowered_function_mem read.initDefined
      (Program.isModuleInitializer_of_parameters_eq_nil getter.initializer))
  have cast : CastedValue mdl objectType target :=
    (pointerMemory input.program rt).pointerCasted _ _ root Offset.zero
  let ret := Clight.Statement.return (some dst)
  let tail := if skip then Clight.Statement.sequence .skip ret else ret
  obtain ⟨later, assigned, _, assign, next, _, left⟩ := readWord (input := input) (tmp := tmp)
    entry (.ofEntry entry) temps lookup (input.lowered_function_mem read.onceDefined rfl)
    absent slotSymbol cellSymbol init.symbol slotValid cellValid ready cached cast tail
  obtain ⟨last, free, preserve⟩ := Memory.functionEntry_freeLocalsOfInvariant input.program rt entry
    next.allocated rfl next.preserved
  have eval : EvalExpr mdl locals (temps.set tmp target) assigned dst target :=
    .lvalue (.local lookup) ((pointerMemory input.program rt).pointerAssignmentReadback _ _ root Offset.zero assign)
  obtain ⟨_, right⟩ := suffix (fn := input.function) skip eval
    (by rw [getter.result]; exact cast assigned) free
  have bodyRun : ∃ traces, Steps mdl (Clight1FunctionEntry input.program rt)
      (.executing input.function input.function.body .stop locals temps first) traces
      (.returning target .stop last) := by
    rw [getter.code]
    exact ⟨_, .cons .label (left.trans right)⟩
  obtain ⟨_, bodySteps⟩ := bodyRun
  exact ⟨last, _, preserve, Steps.internal_function _ _ _ _ _ _ _ _ _ entry bodySteps⟩

end CertiLean.EndToEnd.Cached
