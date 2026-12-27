/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ObjectIndexTotal
public import CertiLean.EndToEnd.EntryCheck
public import CertiLean.Contract.Rows.EnumTag
import CertiLean.CompCert.V318.Semantics.Rebase

/-!
# Boolean decisions on the constructor of an object

The generated function reads the tag of the last argument, compares it
with an integer literal and returns a byte. Any ignored prefix of the
correct length is allowed, including arguments that alias the object.
The proof also handles a forwarding wrapper around the test, and
checks every representative when the source type uses a quotient.
-/

@[expose] public section

namespace CertiLean.EmitC.TagTest

open CompCert.V318 Concrete Concrete.Runtime
open ClightSemantics GeneratedMain IsScalarRuntimeLayer
open EndToEnd Source.Claim ObjectIndexTarget

open RuntimeRefinement

/-- The two results of testing the tag. A result may be constant on
either branch. The literal is the number from the lowered C comparison. -/
structure Test where
  pivot : Nat
  yes : Bool
  no : Bool

/-- The answer on a source constructor index. -/
def Test.answer (t : Test) (tag : Nat) : Bool :=
  if t.pivot = tag then t.yes else t.no

/-- A caller of the tag helper, with a separate result local for the
other branch of the comparison. -/
structure Caller where
  layout : Layout
  other : Clight.Ident
  test : Test

/-- All names that shadow a global when looking up a function. -/
def Caller.names (c : Caller) := c.layout.names ++ [c.other]

/-- An arm stores a byte and returns it through the caller's local. -/
def arm (dst : Clight.Ident) (answer : Bool) : Clight.Statement :=
  let v := Clight.Expr.variable dst ScalarClight.uint8Type
  .sequence (.sequence .skip
    (.assign v (.constInt answer.toUInt8.toUInt32 (ToClight.intType .signed))))
    (.sequence .skip (.return (some v)))

/-- The conditional after the call of lean_obj_tag. -/
def Caller.condition (c : Caller) : Clight.Expr :=
  .binary .equal (.tempVariable c.layout.temporary (ToClight.intType .unsigned))
    (emittedNatLiteralClightExpr LP64ClightContext.context c.test.pivot) (ToClight.intType .signed)

/-- Reconstruct the lowered Clight function, including all temporaries
and both branches. -/
def Caller.function (c : Caller) : Clight.Function :=
  let callee := Clight.Expr.variable headerIds.objectTag
    (.function [pointer] (ToClight.intType .unsigned) Clight.defaultCallingConvention)
  let call := Clight.Statement.call (some c.layout.temporary) callee
    [.variable c.layout.argument pointer]
  { returnType := ScalarClight.uint8Type
    callingConvention := Clight.defaultCallingConvention
    parameters := c.layout.ignored ++ [(c.layout.argument, pointer)]
    variables := [(c.layout.result, ScalarClight.uint8Type), (c.other, ScalarClight.uint8Type)]
    temporaries := [(c.layout.temporary, ToClight.intType .unsigned)]
    body := .label c.layout.start (.sequence (.sequence .skip call)
      (.ifThenElse c.condition (arm c.layout.result c.test.yes) (arm c.other c.test.no))) }

/-- The exact body, fresh local names, and a by-value entry signature. -/
def Caller.Matches (c : Caller) (fn : Clight.Function) : Prop :=
  fn = c.function ∧ c.names.Nodup ∧ headerIds.objectTag ∉ c.names ∧
    (∀ param ∈ c.layout.ignored, ByValueType param.2) ∧
    EmittedNatLiteralSupported LP64ClightContext.context c.test.pivot

/-- Reading the tag into the temporary determines which result is returned.
The two comparison operands are typed exactly as in the generated C. -/
theorem condition {p : CheckedProgram} {rt : Interface} (c : Caller)
    (supported : EmittedNatLiteralSupported LP64ClightContext.context c.test.pivot)
    {tag : Nat} (fits : tag < UInt32.size)
    (locals : LocalEnvironment (clightModel p rt))
    (temps : TempEnvironment (clightModel p rt)) (memory : Memory.State) :
    ∃ v, EvalExpr (clightModel p rt) locals
        (temps.set c.layout.temporary (.int (UInt32.ofNat tag))) memory c.condition v ∧
      (clightModel p rt).boolValue v c.condition.typeOf memory = some (decide (c.test.pivot = tag)) := by
  obtain ⟨v, binary⟩ := exists_equal_uint32_literal p rt (UInt32.ofNat tag) supported memory
  have comparison := (Laws.CaseOperators.laws p rt).toUnsignedCaseOperatorLaws.equal_uint32
    (UInt32.ofNat tag) supported binary
  rw [UInt32.toNat_ofNat_of_lt' fits, natBEq_eq_decide] at comparison
  exact ⟨v, .binary Tactic.ClightSteps.EvalExpr.temp_set_self
    (evalEmittedNatLiteral _ _ _ _ _ c.test.pivot) binary, comparison⟩

/-- Each arm writes its local before loading it. Freeing those locals
preserves the original caller memory. -/
theorem arm_returns {program : CheckedProgram} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel program rt)}
    {temps : TempEnvironment (clightModel program rt)} {args : List Value}
    {start after current : Memory.State}
    (entry : Laws.Clight1FunctionEntry program rt fn args start locals temps after)
    (frame : Memory.ActiveLocals program rt locals start current)
    (result : fn.returnType = ScalarClight.uint8Type) (dst : Clight.Ident) (yes : Bool)
    (mem : (dst, ScalarClight.uint8Type) ∈ fn.parameters ++ fn.variables)
    (latest : TempEnvironment (clightModel program rt)) (k : Continuation (clightModel program rt)) :
    ∃ final, start.PreservesExistingBlocks final ∧ ∃ tr, Steps (clightModel program rt) (Laws.Clight1FunctionEntry program rt)
      (.executing fn (arm dst yes) k locals latest current) tr
      (.returning (.int yes.toUInt8.toUInt32) k.callContinuation final) := by
  obtain ⟨_, dstLoc⟩ := entry.localLookup mem
  obtain ⟨stored, assign, last⟩ := frame.store entry dstLoc (.int _ _ _) (.int yes.toUInt8.toUInt32)
  have cast : ∀ m, (clightModel program rt).cast (.int yes.toUInt8.toUInt32)
      ScalarClight.uint8Type ScalarClight.uint8Type m = some (.int yes.toUInt8.toUInt32) :=
    fun _ => by cases yes <;> rfl
  have read := (Laws.byValueAssignment program rt).byValueReadback
    (type := ScalarClight.uint8Type) (.int _ _ _) cast assign
  obtain ⟨final, free, kept⟩ := last.free entry
  refine ⟨final, kept, _, .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.assign (.local dstLoc) .constInt ?_ assign) <| .cons .skipSequence <|
    .cons .sequence <| .cons .skipSequence <|
    .single (.returnSome (.lvalue (.local dstLoc) read) ?_ free)⟩
  · cases yes <;> rfl
  · rw [result]
    exact cast _

/-- Select the correct byte arm after an arbitrary discriminant read.
Neither the helper nor the comparison changes the local identifiers. -/
private theorem chosen {p : CheckedProgram} {rt : Interface} {c : Caller}
    {locals : LocalEnvironment (clightModel p rt)}
    {temps : TempEnvironment (clightModel p rt)} {args : List Value}
    {start after current : Memory.State}
    (entry : Laws.Clight1FunctionEntry p rt c.function args start locals temps after)
    (frame : Memory.ActiveLocals p rt locals start current)
    (latest : TempEnvironment (clightModel p rt)) (tag : Nat) :
    ∃ final, start.PreservesExistingBlocks final ∧ ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.executing c.function (if decide (c.test.pivot = tag) then arm c.layout.result c.test.yes
        else arm c.other c.test.no) .stop locals latest current) tr
      (.returning (.int (c.test.answer tag).toUInt8.toUInt32) .stop final) := by
  by_cases same : c.test.pivot = tag
  · simp only [same, Test.answer, decide_true, ite_true]
    exact arm_returns entry frame rfl _ _ (List.mem_append_right _ (.head _)) latest .stop
  · simp only [same, Test.answer, decide_false, Bool.false_eq_true, ite_false]
    exact arm_returns entry frame rfl _ _ (List.mem_append_right _ (.tail _ (.head _))) latest .stop

/-- Execute the actual internal tag call, including the test for a
tagged object. No payload projection or reference-count update occurs.
The proof works with any byte-valued answer on either arm. -/
theorem executes {program : CheckedProgram} {runtime : Interface}
    (included : Includes runtime) (slice : Clight1ObjectTagSlice program headerIds)
    {c : Caller} {fn : Clight.Function} (matched : c.Matches fn)
    {projectionIds reserved allocation state memory}
    (world : AllocationStateRelation projectionIds reserved allocation state memory)
    {source : CertiLean.Runtime.Value} {target : Value} (related : allocation.ValueRelation source target)
    {tag : Nat} (read : Source.Model.objectTag? state source = some tag)
    (ignored : List Value) (arity : c.layout.ignored.length = ignored.length) :
    ∃ final, memory.PreservesExistingBlocks final ∧ ∃ tr, Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
      (.calling (.internal fn) (ignored ++ [target]) .stop memory) tr
      (.returning (.int (c.test.answer tag).toUInt8.toUInt32) .stop final) := by
  let runs : Interface → Prop := fun rt => ∃ final,
    memory.PreservesExistingBlocks final ∧ ∃ tr,
    Steps (clightModel program rt) (Laws.Clight1FunctionEntry program rt)
      (.calling (.internal fn) (ignored ++ [target]) .stop memory) tr
      (.returning (.int (c.test.answer tag).toUInt8.toUInt32) .stop final)
  change runs runtime
  suffices ∀ base, runs (IsScalarRuntimeLayer.extend base) by
    simpa only [extend_eq_of_includes included] using this runtime
  intro base
  unfold runs
  obtain ⟨rfl, distinct, unshadowed, byValue, literal⟩ := matched
  let rt := IsScalarRuntimeLayer.extend base
  let fn := c.function
  let args := ignored ++ [target]
  have names : (fn.parameters ++ fn.variables).map Prod.fst = c.names := by
    simp [fn, Caller.function, Caller.names, Layout.names]
  obtain ⟨locals, temps, body, entry⟩ := Laws.functionEntry_nonempty program rt fn args memory
    (names ▸ distinct) (by
      intro param member
      change param ∈ c.layout.ignored ++ [(c.layout.argument, pointer)] at member
      rcases List.mem_append.mp member with front | last
      · exact byValue param front
      · obtain rfl := List.mem_singleton.mp last
        exact .pointer _ _)
    (by simp [fn, Caller.function, args, arity])
  obtain ⟨disc, caseTag⟩ := Source.Model.objectTag?_eq_some.1 read
  have cast : CastedValue (clightModel program rt) pointer target := by
    cases disc <;> cases related.representation <;> exact fun _ => rfl
  have last : ParameterValueMember (model := clightModel program rt) c.layout.argument pointer
      target fn.parameters args := lastMember (model := clightModel program rt)
        (params := c.layout.ignored) (values := ignored) arity c.layout.argument target
  obtain ⟨_, lookup, loaded⟩ := entry.parameterDereference (Laws.assignmentSeparation program rt)
    (Memory.functionEntry_localBlocksInjective program rt entry) last
    ((Laws.byValueAssignment program rt).byValueReadback (.pointer _ _) cast)
  let frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨_, extension, _, bodyWorld⟩ := world.preserveTarget frame.preserved
  obtain ⟨fits, middle, ⟨inner⟩, preserved⟩ := exists_clight1ObjectTagCallee program base slice
    bodyWorld (related.transport extension) disc caseTag c.layout.temporary locals temps
  let resolve := (Laws.globalEnvironment program rt body).resolveFunctionMember slice.namesNodup
    slice.objectTagMember locals (entry.localAbsent (names ▸ unshadowed))
  obtain ⟨v, cmp, decided⟩ := condition (p := program) (rt := rt) c literal fits locals temps middle
  obtain ⟨final, kept, traces, branch⟩ := chosen (c := c) entry (frame.afterCall preserved)
    (temps.set c.layout.temporary (.int (UInt32.ofNat tag))) tag
  exact ⟨final, kept, _, .cons (.internalFunction entry) <| .cons .label <| .cons .sequence <|
    .cons .sequence <| .cons .skipSequence <|
    .cons (.call (argumentTypes := [pointer]) (resultType := ToClight.intType .unsigned)
      (convention := Clight.defaultCallingConvention) rfl (resolve.evaluation temps)
      (.cons (.lvalue (.local lookup) loaded) (cast body) .nil) resolve.findFunction rfl) <|
      (inner.execute fn _).trans (.cons .skipSequence (.cons (.ifThenElse cmp decided) branch))⟩

/-- Recover a candidate from the lowered function. A match here is
only a suggestion. The theorem checks equality with the entire caller,
including every identifier, expression, type and byte on each branch. -/
@[no_expose] def caller? (fn : Clight.Function) : Option Caller := do
  let (argument, _) :: reversed ← pure fn.parameters.reverse | none
  let [(result, _), (other, _)] := fn.variables | none
  let [(temporary, _)] := fn.temporaries | none
  let .label start (.sequence _ (.ifThenElse (.binary .equal _ (.constInt pivot _) _) yes no)) :=
    fn.body | none
  let value := fun (s : Clight.Statement) => match s with
    | .sequence (.sequence _ (.assign _ (.constInt v _))) _ => some (v == 1)
    | _ => none
  let test : Test := ⟨pivot.toNat, ← value yes, ← value no⟩
  return ⟨⟨reversed.reverse, argument, result, temporary, start⟩, other, test⟩

attribute [local instance] ObjectIndexTarget.byValue

/-- The final argument's type and the result locals are fixed by
reconstruction. Check that each ignored argument is passed by value. -/
@[no_expose] def localsGood (l : Layout) (names : List Clight.Ident) (target : Clight.Ident) : Bool :=
  decide (names.Nodup ∧ target ∉ names ∧ ∀ param ∈ l.ignored, ByValueType param.2)

/-- An exact match and the identifier and literal checks suffice to
apply the generic call theorem. -/
theorem Caller.agrees {c : Caller} {fn : Clight.Function}
    (body : fn = c.function) (checked : localsGood c.layout c.names headerIds.objectTag = true)
    (literal : Surface.integerLiteralType LP64ClightContext.context.target.integers
      c.test.pivot .none = some (.int .signed)) : c.Matches fn := by
  unfold localsGood at checked
  obtain ⟨names, global, front⟩ := of_decide_eq_true checked
  exact ⟨body, names, global, front, _, literal⟩

/-- A declaration may test the object directly, or pass it to an
internal worker after dropping arguments erased by the compiler.
The second form checks both definitions in the very same program. -/
inductive Call (i : Closing.Input) : Layout → Test → List Clight.Ident → Prop where
  | direct (c : Caller) (matched : c.Matches i.function) : Call i c.layout c.test []
  | forward (l : Layout) (j : Closing.Input) (c : Caller)
      (entry : EntryCheck.memberCheck j = true)
      (linked : j.program = i.program)
      (matched : c.Matches j.function)
      (unary : c.layout.ignored = [])
      (body : i.function = l.forward j.identifier ScalarClight.uint8Type)
      (valid : localsGood l l.names j.identifier = true) :
      Call i l c.test [j.identifier]

/-- The entry frame of the wrapper preserves the heap seen by the
worker. Resume that frame with the worker's return value, including
the step that restores its continuation and assigns the temporary. -/
theorem Call.run {i : Closing.Input} {l : Layout} {t : Test} {helpers}
    (call : Call i l t helpers) {rt : Interface}
    (included : Includes rt) (slice : Clight1ObjectTagSlice i.program headerIds)
    {projectionIds reserved allocation state memory}
    (world : AllocationStateRelation projectionIds reserved allocation state memory)
    {source : CertiLean.Runtime.Value} {target : Value} (related : allocation.ValueRelation source target)
    {tag : Nat} (read : Source.Model.objectTag? state source = some tag)
    (ignored : List Value) (arity : l.ignored.length = ignored.length) :
    ∃ final tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
      (.calling (.internal i.function) (ignored ++ [target]) .stop memory) tr
      (.returning (.int (t.answer tag).toUInt8.toUInt32) .stop final) := by
  cases call with
  | direct c matched =>
    obtain ⟨final, _, run⟩ := executes included slice matched world related read ignored arity
    exact ⟨final, run⟩
  | forward _ j c checked linked matched unary body valid =>
    obtain ⟨disc, _⟩ := Source.Model.objectTag?_eq_some.1 read
    have cast : CastedValue (clightModel i.program rt) pointer target := by
      cases disc <;> cases related.representation <;> exact fun _ => rfl
    have resultCast : CastedValue (clightModel i.program rt) ScalarClight.uint8Type
        (.int (c.test.answer tag).toUInt8.toUInt32) := by
      intro m
      cases c.test.answer tag <;> rfl
    have signature : fundefType (.internal j.function) =
        .function [pointer] ScalarClight.uint8Type Clight.defaultCallingConvention := by
      rw [matched.1]
      simp only [fundefType, functionType, Caller.function, unary, List.nil_append, List.map_cons, List.map_nil]
    have member := j.function_mem (of_decide_eq_true checked)
    rw [linked] at member
    unfold localsGood at valid
    obtain ⟨distinct, unshadowed, front⟩ := of_decide_eq_true valid
    have inside : ∀ m, memory.PreservesExistingBlocks m → ∀ locals temps, True ∧ ∃ final,
        Nonempty (InternalCalleeExecution (clightModel i.program rt)
          (Laws.Clight1FunctionEntry i.program rt) j.function target
          (.int (c.test.answer tag).toUInt8.toUInt32) l.temporary locals temps m final) ∧
        m.PreservesExistingBlocks final := by
      intro m preserved locals temps
      obtain ⟨_, extension, _, next⟩ := world.preserveTarget preserved
      obtain ⟨final, kept, trace, run⟩ := executes included slice matched next
        (related.transport extension) read [] (by simp only [unary, List.length_nil])
      exact ⟨trivial, final, ⟨trace ++ [(clightModel i.program rt).emptyTrace],
        fun caller k => run.callReturn _ caller locals temps k⟩, kept⟩
    obtain ⟨_, final, _, traces, run⟩ := Layout.forwarded (layout := l)
      distinct unshadowed front arity slice.namesNodup member signature cast (.int _ _ _)
      resultCast inside
    rw [body]
    exact ⟨final, _, run .stop⟩

/-- The closed graph includes the optional worker, the tag helpers
and a single external scalar test. -/
def functions (name : Clight.Ident) (helpers : List Clight.Ident) : List Clight.Ident :=
  name :: (helpers ++ [headerIds.objectTag, headerIds.unbox, headerIds.pointerTag])

/-- The observable result is the unsigned byte encoding of the source
Boolean. A memory is supplied for every discriminant by the index proof. -/
def Computes {A : Type} (p : CheckedProgram) (fn : Clight.Function) (layout : Layout)
    (shape : A → Discriminant) (spec : A → Bool) : Prop :=
  TotalCorrect (clightSystem p (dispatcher p) fn)
    ((inputs p layout shape).atCalls fun _ _ h => h)
    (clightValueOutputs p (dispatcher p)
      (fun b v => v = .int b.toUInt8.toUInt32)
      (fun b b' _ h g => boolValue_injective b b' (h.symm.trans g))) spec

/-- All executions of the emitted caller terminate and return the source
Boolean. The shape is computed from constructor ordinals independently
of the test. The agreement proof relates them to the source definition. -/
theorem total (i : Closing.Input) (inline : i.inlineClosure = true)
    {layout : Layout} {test : Test} {helpers} (call : Call i layout test helpers)
    (entry : EndToEnd.EntryCheck.memberCheck i = true)
    (closed : callsClosedCheckKey i.program (functions i.identifier helpers) = true)
    (checked : calledExternalsCheckKey i.program (functions i.identifier helpers)
      [AdaptedHeader.isScalar] = true)
    (A : Type) (shape : A → Discriminant) (spec : A → Bool)
    (agree : ∀ x, test.answer (shape x).index = spec x) :
    Computes i.program i.function layout shape spec := by
  have names : (i.program.input.definitions.map Prod.fst).Nodup :=
    i.programCertificate.definitionNamesNodup
  have tag := (Tactic.Header.EnumTag.input_slice i inline names).objectTag
  obtain ⟨S, E, callee, graph, functional, member⟩ :=
    callGraphOfChecks (program := i.program) (caller := i.identifier)
      (callees := helpers ++ [headerIds.objectTag, headerIds.unbox, headerIds.pointerTag])
      names (EndToEnd.ObjectIndex.lookupKey_of_member names
        (i.function_mem (of_decide_eq_true entry))) closed checked
  apply (clightSystem_projection i.program (dispatcher i.program) i.function).totalCorrect
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed graph functional
      member hx.2) ?_
  rintro a x ⟨⟨front, v, reserved, allocation, state, source, args, arity, world, related, read⟩, hk⟩
  obtain ⟨final, _, run⟩ := call.run (dataRuntimeIncludes_dispatcher i.program).isScalar tag
    world related read front arity
  rw [← args, agree] at run
  exact ⟨(_, final), clightMemorySystem_ends_of_externalCallsSteps graph hk
    (.internal (.calling (continuation := .stop) member
      (Continuation.IsCall.callsWithinTo_self trivial))) run, rfl⟩

/-- A quotient representation need not have a canonical choice of
constructor. Every source value has a representative and the returned
Boolean agrees with the source for *each* representative, at all calls. -/
def Covers {A : Sort u} {B : Sort v} (p : CheckedProgram) (fn : Clight.Function)
    (layout : Layout) (pack : B → A) (shape : B → Discriminant) (spec : A → Bool) : Prop :=
  Function.Surjective pack ∧ ∀ b, Computes p fn layout
    (fun _ : Unit => shape b) (fun _ => spec (pack b))

/-- Apply the same call theorem at each representative. No choice of
representative and no invariance of its internal layout are required. -/
theorem covers {A : Sort u} {B : Sort v} {p : CheckedProgram} {fn : Clight.Function} {layout : Layout} {test : Test}
    (calls : ∀ (D : Type) (shape : D → Discriminant) (spec : D → Bool),
      (∀ x, test.answer (shape x).index = spec x) → Computes p fn layout shape spec)
    (pack : B → A) (onto : Function.Surjective pack) (shape : B → Discriminant)
    (spec : A → Bool) (agree : ∀ x, test.answer (shape x).index = spec (pack x)) :
    Covers p fn layout pack shape spec :=
  ⟨onto, fun b => calls Unit _ _ (fun _ => agree b)⟩

end CertiLean.EmitC.TagTest
