/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.GroundSwitch
public import CertiLean.Simulation.Concrete.Cases.ObjTagSlice
public import CertiLean.Simulation.Concrete.Layers.Includes

/-! # Static objects selected by the tag of a Lean object

The lowered code calls the actual inline header function `lean_obj_tag`.
Its parameter may be a tagged scalar or a pointer with a readable tag.
The callee preserves the caller's locals and the global being selected.
-/

@[expose] public section
namespace CertiLean.EmitC.StaticTag
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
open CompCert.V318.Concrete.Global ToClight GroundSwitch
local notation "ctx" => LP64ClightContext.context
local notation "ids" => Program.GeneratedMainInlineHeader.identifiers
local notation "u32" => ToClight.intType Clight.Signedness.unsigned

/-- The observation used by the header. The pointer must be at offset zero.
Reading a tag makes no claim about the contents of the other fields. -/
inductive Observes (m : Memory.State) (b : UInt8) : Value → Prop
  | immediate : Observes m b (.long (taggedWord b.toNat))
  | heap {block : Block} (valid : m.validBlock block)
      (read : Memory.dereference ScalarClight.signedIntType m block (Offset.ofInt 4)
        (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat b.toNat))) :
      Observes m b (.pointer block Offset.zero)

variable {m later : Memory.State} {arg : Value} {b : UInt8}

theorem Observes.keep (h : Observes m b arg) (kept : m.PreservesExistingBlocks later) :
    Observes later b arg := by
  cases h with
  | immediate => exact .immediate
  | heap valid read =>
    exact .heap (kept.validBlock valid)
      (IsScalarRuntimeLayer.tagRead_preserved valid kept read)

/-- The called header, selector temporary, and returned local are
checked against the lowered body. -/
structure Layout where
  start : Clight.Ident
  arg : Clight.Ident
  temp : Clight.Ident
  test : GroundSwitch.Test
  dst : Clight.Ident

def inspect (fn : Clight.Function) (b : UInt8) : Option Layout := do
  let .label start (.sequence (.sequence .skip (.call (some temp) _ [.variable arg _])) body) :=
    fn.body | none
  let test ← match body with
    | .switch _ rows => some (Test.switch rows)
    | .ifThenElse (.binary .equal _ (.constInt n _) _) yes no =>
      some (Test.binary n.toNat yes no)
    | _ => none
  let some (.sequence (.sequence .skip (.assign (.variable dst _) _)) _) := test.selected b | none
  return ⟨start, arg, temp, test, dst⟩

def branch (tmp : Clight.Ident) : Test → Clight.Statement
  | .switch rows => .switch (.tempVariable tmp u32) rows
  | .binary n yes no => .ifThenElse
    (.binary .equal (.tempVariable tmp u32) (emittedNatLiteralClightExpr ctx n) (intType .signed))
    yes no

def body (l : Layout) : Clight.Statement :=
  .label l.start <| .sequence (.sequence .skip <| .call (some l.temp)
    (LeanObjectTagClight.functionExpression (ids).objectTag
      (InlineHeaderClight.objectTagIdentifiers ids) u32)
    [.variable l.arg object]) (branch l.temp l.test)

structure Checked (i : Closing.Input) (l : Layout) (b : UInt8) (name : String) : Prop where
  inline : i.inlineClosure = true
  bodyEq : i.function.body = body l
  params : i.function.parameters = [(l.arg, object)]
  returns : i.function.returnType = object
  unique : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  dst : i.function.variables.find? (·.1 == l.dst) = some (l.dst, object)
  temp : i.function.temporaries.find? (·.1 == l.temp) = some (l.temp, u32)
  free : LP64ClightContext.sourceIdentifier name ∉
    (i.function.parameters ++ i.function.variables).map Prod.fst
  helper : (ids).objectTag ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  literal : (Surface.integerLiteralType (ctx).target.integers l.test.pivot .none).isSome = true
  selected : l.test.selected b = some (arm l.dst name)

private theorem fits (u : UInt8) : u.toNat < UInt32.size :=
  Nat.lt_trans u.toNat_lt (by decide)

/-- Execute the object-tag callee at the newly allocated frame. -/
private theorem Observes.callee {p : CheckedProgram} {rt : Interface}
    (h : Observes m b arg)
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice p ids) (temp : Clight.Ident)
    (locals : LocalEnvironment (clightModel p (IsScalarRuntimeLayer.extend rt)))
    (temps : TempEnvironment (clightModel p (IsScalarRuntimeLayer.extend rt))) :
    ∃ final, Nonempty (InternalCalleeExecution (clightModel p (IsScalarRuntimeLayer.extend rt))
      (Laws.Clight1FunctionEntry p (IsScalarRuntimeLayer.extend rt))
      (Clight1Header.objectTagFunction ids) arg (.int (UInt32.ofNat b.toNat))
      temp locals temps m final) ∧ m.PreservesExistingBlocks final := by
  cases h with
  | immediate =>
    exact IsScalarRuntimeLayer.exists_clight1ObjectTagTaggedCallee p rt slice m
      (fits b) temp locals temps
  | heap valid read =>
    exact IsScalarRuntimeLayer.exists_clight1ObjectTagHeapCallee p rt slice valid read
      temp locals temps

variable {i : Closing.Input} {l : Layout} {name : String}
  {block : Block} {word : Value} {rt : Interface}

/-- Both the binary and multiway forms continue with the selected arm.
The tag call may have extended memory before the selected global is read. -/
private theorem Checked.dispatch (ok : Checked i l b name)
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)} {start current : Memory.State}
    (entry : Laws.Clight1FunctionEntry i.program rt i.function [arg] m locals temps start)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (valid : m.validBlock block) (read : m.load .int64 block 0 = some word)
    (objectWord : Partial.Word word) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (branch l.temp l.test) .stop locals
          (temps.set l.temp (.int (UInt32.ofNat b.toNat))) current) tr
        (.returning word .stop final) := by
  let p := i.program
  let e := (clightModel p rt).emptyTrace
  let now := temps.set l.temp (.int (UInt32.ofNat b.toNat))
  have value : EvalExpr (clightModel p rt) locals now current (.tempVariable l.temp u32)
      (.int (UInt32.ofNat b.toNat)) := .temp (by simp [now, TempEnvironment.set])
  have load := GroundSwitch.readArm ok.returns ok.dst ok.free entry frame now
    address valid read objectWord
  have supported : EmittedNatLiteralSupported ctx l.test.pivot :=
    Option.isSome_iff_exists.mp ok.literal
  have selected := ok.selected
  generalize l.test = t at selected supported ⊢
  cases t with
  | binary n yes no =>
    obtain ⟨cond, cmp⟩ := exists_equal_uint32_literal p rt (UInt32.ofNat b.toNat)
      (pivotTag := n) supported current
    have decision := (Laws.CaseOperators.laws p rt).toUnsignedCaseOperatorLaws.equal_uint32
      (UInt32.ofNat b.toNat) (pivotTag := n) supported cmp
    rw [UInt32.toNat_ofNat_of_lt' (fits b), natBEq_eq_decide] at decision
    obtain ⟨_, tr, kept, run⟩ := load .stop
    refine ⟨_, e :: tr, kept, .cons (.ifThenElse
      (.binary value (evalEmittedNatLiteral _ _ _ _ _ n) cmp) decision) ?_⟩
    by_cases same : n = b.toNat <;>
      simp [Test.selected, same, now] at selected run ⊢ <;> rw [selected] <;> exact run
  | switch rows =>
    simp only [Test.selected] at selected
    split at selected <;> try contradiction
    rename_i label chosen rest eq
    obtain ⟨_, tr, kept, run⟩ := load
      (.sequence (sequenceOfLabeledStatements rest) (.switch .stop))
    have control := (Laws.CaseOperators.laws p rt).switch_uint32 (UInt32.ofNat b.toNat)
    rw [UInt32.toNat_ofNat_of_lt' (fits b)] at control
    refine ⟨_, e :: e :: tr, kept, .cons (.switch value control) ?_⟩
    rw [eq, Option.some.inj selected]
    exact .cons .sequence run

/-- Execute the exact header call and the return from the selected
branch. Only the adapted scalar-test operation is needed from the runtime. -/
theorem Checked.executes (ok : Checked i l b name) (rt : Interface)
    (includes : IsScalarRuntimeLayer.Includes rt) (observed : Observes m b arg)
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (valid : m.validBlock block) (read : m.load .int64 block 0 = some word)
    (objectWord : Partial.Word word) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.calling (.internal i.function) [arg] .stop m) tr (.returning word .stop final) := by
  rw [← IsScalarRuntimeLayer.extend_eq_of_includes includes]
  let p := i.program
  let base := IsScalarRuntimeLayer.extend rt
  have slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice i.program ids :=
    i.program_eq_headerProgram ok.inline ▸
      IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate i.programCertificate []
        (i.inlineHeader_build_eq ok.inline)
  obtain ⟨locals, temps, start, entry⟩ := Laws.functionEntry_nonempty p base i.function
    [arg] m ok.unique (by
      intro param mem
      rw [ok.params] at mem
      cases List.mem_singleton.mp mem
      exact .pointer _ _) (by rw [ok.params]; rfl)
  have frame := Memory.ActiveLocals.ofEntry entry
  have cast := Partial.Word.cast (i := i) (v := arg) (by cases observed <;> trivial) base
  have source : ParameterValueMember (model := clightModel p base) l.arg object arg
      i.function.parameters [arg] := by rw [ok.params]; exact .head _ _
  obtain ⟨_, localRead, load⟩ := entry.parameterDereference (Laws.assignmentSeparation p base)
    (Memory.functionEntry_localBlocksInjective p base entry) source
    ((Laws.byValueAssignment p base).byValueReadback (.pointer _ _) cast)
  have args : EvalExprList (clightModel p base) locals temps start [.variable l.arg object]
      [object] [arg] := .cons (.lvalue (.local localRead) load) (cast _) .nil
  obtain ⟨later, ⟨callee⟩, preserved⟩ := (observed.keep frame.preserved).callee
    (rt := rt) slice l.temp locals temps
  let resolution := ((Laws.globalEnvironment p base start).toProgramGlobalEnvironment
    slice.namesNodup).resolveInternal locals (ids).objectTag
      ((InlineHeaderClight.objectTagIdentifiers ids).unaryFunctionType u32)
      (Clight1Header.objectTagFunction ids) (entry.localAbsent ok.helper) rfl
      slice.objectTagMember
  obtain ⟨_, tr, kept, rest⟩ := ok.dispatch entry (frame.afterCall preserved)
    address valid read objectWord
  let e := (clightModel p base).emptyTrace
  refine ⟨_, e :: e :: e :: e :: e :: e :: (callee.traces ++ e :: tr), kept,
    .cons (.internalFunction entry) ?_⟩
  rw [ok.bodyEq]
  refine .cons .label <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call (resultType := u32) (convention := Clight.defaultCallingConvention) ?_
      (resolution.evaluation temps) args resolution.findFunction ?_) ?_
  · rfl
  · rfl
  · exact (callee.execute _ _).trans (.cons .skipSequence rest)

end CertiLean.EmitC.StaticTag
