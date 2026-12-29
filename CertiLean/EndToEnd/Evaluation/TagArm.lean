/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.TagPayload
public import CertiLean.EndToEnd.Evaluation.SwitchReturn
import all CertiLean.EndToEnd.Evaluation.StaticTag

/-! # Executing a tag switch before a numeric field comparison

Check the header call, discriminant, temporary and branch statement.
The call preserves the caller's frame, including the other argument.
The chosen arm may therefore test the second input or read both fields.
-/

@[expose] public section
namespace CertiLean.EmitC.TagPair
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
open CompCert.V318.Concrete.Global ToClight CompareBranch
local notation "ctx" => LP64ClightContext.context
local notation "ids" => Program.GeneratedMainInlineHeader.identifiers
local notation "u32" => ToClight.intType Clight.Signedness.unsigned

structure Arm where
  tmp : Clight.Ident
  test : GroundSwitch.Test

def Arm.body (arm : Arm) (arg : Clight.Ident) : Clight.Statement :=
  .sequence (.sequence .skip <| .call (some arm.tmp)
    (LeanObjectTagClight.functionExpression (ids).objectTag
      (InlineHeaderClight.objectTagIdentifiers ids) u32)
    [.variable arg object]) (StaticTag.branch arm.tmp arm.test)

def arm? (stmt : Clight.Statement) : Option Arm := do
  let .sequence (.sequence .skip (.call (some tmp) _ _)) body := stmt | none
  let test ← match body with
    | .switch _ rows => some (GroundSwitch.Test.switch rows)
    | .ifThenElse (.binary .equal _ (.constInt n _) _) yes no =>
      some (GroundSwitch.Test.binary n.toNat yes no)
    | _ => none
  return ⟨tmp, test⟩

structure Arm.Valid (fn : Clight.Function) (arm : Arm) : Prop where
  temp : fn.temporaries.find? (·.1 == arm.tmp) = some (arm.tmp, u32)
  literal : (Surface.integerLiteralType (ctx).target.integers arm.test.pivot .none).isSome = true

variable {i : Closing.Input} {p : CheckedProgram} {rt : Interface} {fn : Clight.Function}
  {a : Arm} {b o : UInt8} {arg : Value} {next : Clight.Statement}
  {m start current : Memory.State}

private theorem callee (includes : IsScalarRuntimeLayer.Includes rt)
    (observed : StaticTag.Observes current b arg)
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice p ids) (tmp : Clight.Ident) :
    ∀ (locals : LocalEnvironment (clightModel p rt)) (temps : TempEnvironment (clightModel p rt)),
    ∃ final, Nonempty (InternalCalleeExecution (clightModel p rt)
      (Laws.Clight1FunctionEntry p rt) (Clight1Header.objectTagFunction ids)
      arg (.int (UInt32.ofNat b.toNat)) tmp locals temps current final) ∧
      current.PreservesExistingBlocks final := by
  rw [← IsScalarRuntimeLayer.extend_eq_of_includes includes]
  exact observed.callee slice tmp

private theorem dispatch (ok : a.Valid fn)
    (selected : a.test.selected b = some next)
    {locals : LocalEnvironment (clightModel p rt)}
    {temps : TempEnvironment (clightModel p rt)}
    (load : Returns p rt fn locals m next (temps.set a.tmp (.int (UInt32.ofNat b.toNat)))
      current o) :
    Returns p rt fn locals m (StaticTag.branch a.tmp a.test)
      (temps.set a.tmp (.int (UInt32.ofNat b.toNat))) current o := by
  let e := (clightModel p rt).emptyTrace
  let now := temps.set a.tmp (.int (UInt32.ofNat b.toNat))
  have value : EvalExpr (clightModel p rt) locals now current (.tempVariable a.tmp u32)
      (.int (UInt32.ofNat b.toNat)) := .temp (by simp [now, TempEnvironment.set])
  have supported : EmittedNatLiteralSupported ctx a.test.pivot :=
    Option.isSome_iff_exists.mp ok.literal
  have fits : b.toNat < UInt32.size := Nat.lt_trans b.toNat_lt (by decide)
  obtain ⟨final, kept, tr, run⟩ := load
  unfold CompareBranch.Returns
  generalize a.test = t at selected supported ⊢
  cases t with
  | binary n yes no =>
    obtain ⟨cond, cmp⟩ := exists_equal_uint32_literal p rt (UInt32.ofNat b.toNat)
      (pivotTag := n) supported current
    have decision := (Laws.CaseOperators.laws p rt).toUnsignedCaseOperatorLaws.equal_uint32
      (UInt32.ofNat b.toNat) (pivotTag := n) supported cmp
    rw [UInt32.toNat_ofNat_of_lt' fits, natBEq_eq_decide] at decision
    refine ⟨final, kept, e :: tr, .cons (.ifThenElse
      (.binary value (evalEmittedNatLiteral _ _ _ _ _ n) cmp) decision) ?_⟩
    by_cases same : n = b.toNat <;>
      simp [GroundSwitch.Test.selected, same] at selected run ⊢ <;> rw [selected] <;> exact run
  | switch rows =>
    simp only [GroundSwitch.Test.selected] at selected
    split at selected <;> try contradiction
    rename_i label chosen rest eq
    have control := (Laws.CaseOperators.laws p rt).switch_uint32 (UInt32.ofNat b.toNat)
    rw [UInt32.toNat_ofNat_of_lt' fits] at control
    refine ⟨final, kept, e :: e :: tr, .cons (.switch value control) ?_⟩
    rw [eq, Option.some.inj selected]
    exact .cons .sequence (run.underSwitch (by intro h; cases h) rfl)

/-- Inline object-tag dispatch, with the selected continuation run on
the actual updated temporary environment and memory. -/
theorem Arm.run {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)} {xs : List Value} {id : Clight.Ident}
    (ok : a.Valid i.function) (inline : i.inlineClosure = true)
    (helper : (ids).objectTag ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (includes : IsScalarRuntimeLayer.Includes rt)
    (entry : Laws.Clight1FunctionEntry i.program rt i.function xs m locals temps start)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (latest : TempEnvironment (clightModel i.program rt))
    (observed : StaticTag.Observes m b arg)
    (read : Reads i.program rt locals current id arg)
    (selected : a.test.selected b = some next)
    (finish : ∀ later ts, Memory.ActiveLocals i.program rt locals m later →
      (∀ {x v}, Reads i.program rt locals current x v → Reads i.program rt locals later x v) →
      Returns i.program rt i.function locals m next ts later o) :
    Returns i.program rt i.function locals m (a.body id) latest current o := by
  let p := i.program
  have slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice i.program ids :=
    i.program_eq_headerProgram inline ▸
      IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate i.programCertificate []
        (i.inlineHeader_build_eq inline)
  have cast := Partial.Word.cast (i := i) (v := arg) (by cases observed <;> trivial) rt
  obtain ⟨_, localRead, load⟩ := read
  have args : EvalExprList (clightModel p rt) locals latest current [.variable id object]
      [object] [arg] := .cons (.lvalue (.local localRead) load) (cast _) .nil
  obtain ⟨later, ⟨exec⟩, keep⟩ := callee includes (observed.keep frame.preserved) slice
    a.tmp locals latest
  let resolution := ((Laws.globalEnvironment p rt current).toProgramGlobalEnvironment
    slice.namesNodup).resolveInternal locals (ids).objectTag
      ((InlineHeaderClight.objectTagIdentifiers ids).unaryFunctionType u32)
      (Clight1Header.objectTagFunction ids) (entry.localAbsent helper) rfl slice.objectTagMember
  have move : ∀ {x v}, Reads p rt locals current x v → Reads p rt locals later x v := by
    rintro x v ⟨loc, atLocal, value⟩
    refine ⟨loc, atLocal, ?_⟩
    unfold Memory.dereference
    rw [← keep.dereferenceLocation (frame.allocated.blockValid atLocal)]
    exact value
  obtain ⟨_, kept, tr, rest⟩ := dispatch ok selected (temps := latest)
    (finish later _ (frame.afterCall keep) move)
  let e := (clightModel p rt).emptyTrace
  refine ⟨_, kept, e :: e :: e :: e :: (exec.traces ++ e :: tr),
    .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call (resultType := u32) (convention := Clight.defaultCallingConvention) ?_
      (resolution.evaluation latest) args resolution.findFunction ?_) ?_⟩
  · rfl
  · rfl
  · exact (exec.execute _ _).trans (.cons .skipSequence rest)

end CertiLean.EmitC.TagPair
