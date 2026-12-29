/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Comparison

/-!
# Branches controlled by a numerical comparison

Execute the comparison call, its assignment and the test of the resulting
byte. A continuation can reuse the original operands after the call, including
when both stand for the same large number.
-/

@[expose] public section

namespace CertiLean.EmitC.CompareBranch

open Lean CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement Contract
open Tactic.Header.Inline.Numbers (Args Codec)
open NatCompareClight (Identifiers)

local notation "byte" => ScalarClight.uint8Type
local notation "sint" => ToClight.intType Clight.Signedness.signed

/-- The comparison function, temporary and local assigned its result. -/
structure Test where
  dec : Clight.Ident
  tmp : Clight.Ident
  dst : Clight.Ident

/-- The generated test branches on whether the returned byte is zero. -/
def Test.branch (t : Test) (x y : Clight.Ident) (yes no : Clight.Statement) : Clight.Statement :=
  let fn := Clight.Expr.variable t.dec
    (.function [object, object] byte Clight.defaultCallingConvention)
  let call := Clight.Statement.call (some t.tmp) fn [.variable x object, .variable y object]
  let dst := Clight.Expr.variable t.dst byte
  .sequence (.sequence (.sequence .skip call) (.assign dst (.tempVariable t.tmp byte)))
    (.sequence .skip (.ifThenElse (.binary .equal dst (.constInt 0 sint) sint) no yes))

/-- Store and return a byte literal. -/
def arm (dst : Clight.Ident) (o : UInt8) : Clight.Statement :=
  let v := Clight.Expr.variable dst byte
  .sequence (.sequence .skip (.assign v (.constInt o.toUInt32 sint)))
    (.sequence .skip (.return (some v)))

variable {p : CheckedProgram} {rt : Interface} {locals : LocalEnvironment (clightModel p rt)}
  {fn : Clight.Function} {xs : List Value} {temps : TempEnvironment (clightModel p rt)}
  {m initial current : Memory.State}

/-- A parameter still holds the object passed to this function. -/
def Reads (p : CheckedProgram) (rt : Interface) (locals : LocalEnvironment (clightModel p rt))
    (mem : Memory.State) (name : Clight.Ident) (v : Value) : Prop :=
  ∃ b, locals.lookup name = some (b, object) ∧
    Memory.dereference object mem b .zero .full v

/-- A preserving call and an assignment to a different local leave
the parameter available for the next test. -/
theorem Reads.after {n dst : Clight.Ident} {v w : Value} {exit stored : Memory.State} {block}
    (h : Reads p rt locals current n v)
    (entry : Laws.Clight1FunctionEntry p rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p rt locals m current)
    (ext : current.PreservesExistingBlocks exit)
    (found : locals.lookup dst = some (block, byte))
    (assign : (clightModel p rt).assign byte exit block .zero .full w stored) :
    Reads p rt locals stored n v := by
  obtain ⟨b, atLocal, load⟩ := h
  refine ⟨b, atLocal, Memory.assign_preserves_other_dereference ?_ assign ?_⟩
  · intro same
    have eq := Memory.functionEntry_localBlocksInjective p rt entry found atLocal same
    subst n
    rw [found] at atLocal
    cases atLocal
  · unfold Memory.dereference
    rw [← ext.dereferenceLocation (frame.allocated.blockValid atLocal)]
    exact load

/-- An execution ending at the caller's return with the specified byte. -/
def Returns (p : CheckedProgram) (rt : Interface) (fn : Clight.Function)
    (locals : LocalEnvironment (clightModel p rt)) (m : Memory.State)
    (s : Clight.Statement) (ts : TempEnvironment (clightModel p rt))
    (current : Memory.State) (o : UInt8) : Prop :=
  ∃ final, m.PreservesExistingBlocks final ∧ ∃ tr,
    Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.executing fn s .stop locals ts current) tr (.returning (.int o.toUInt32) .stop final)

/-- A return writes exactly one byte and frees only the fresh caller frame. -/
theorem returnsArm {dst : Clight.Ident}
    (entry : Laws.Clight1FunctionEntry p rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p rt locals m current)
    (result : fn.returnType = byte) (mem : (dst, byte) ∈ fn.parameters ++ fn.variables)
    (latest : TempEnvironment (clightModel p rt)) (o : UInt8) :
    Returns p rt fn locals m (arm dst o) latest current o := by
  obtain ⟨_, dstLoc⟩ := entry.localLookup mem
  obtain ⟨stored, assign, last⟩ := frame.store entry dstLoc (.int _ _ _) (.int o.toUInt32)
  have cast : CastedValue (clightModel p rt) byte (.int o.toUInt32) :=
    (UIntWidth.uint8.canonical o).cast_eq
  have read := (Laws.byValueAssignment p rt).byValueReadback
    (type := byte) (.int _ _ _) cast assign
  obtain ⟨final, free, kept⟩ := last.free entry
  refine ⟨final, kept, _, .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.assign (.local dstLoc) .constInt ?_ assign) <| .cons .skipSequence <|
    .cons .sequence <| .cons .skipSequence <|
    .single (.returnSome (.lvalue (.local dstLoc) read) ?_ free)⟩
  · exact cast current
  · rw [result]
    exact cast _

/-- Check that the comparison and its helper chain belong to the actual
translation unit and are not hidden by a local name. -/
structure Valid (p : CheckedProgram) (fn : Clight.Function) (t : Test) (c : NatComparison)
    (ids : Identifiers) : Prop where
  absent : t.dec ∉ (fn.parameters ++ fn.variables).map Prod.fst
  localVar : (t.dst, byte) ∈ fn.parameters ++ fn.variables
  slice : c.Slice p ids
  member : (t.dec, .function (.internal
    (NatCompareClight.clight1DecFunction object ids))) ∈ p.input.definitions

/-- The selected continuation returns a specified word. Its postcondition
may describe an updated count when the word is retained. -/
def Completes (p : CheckedProgram) (rt : Interface) (fn : Clight.Function)
    (locals : LocalEnvironment (clightModel p rt))
    (s : Clight.Statement) (ts : TempEnvironment (clightModel p rt))
    (current : Memory.State) (answer : Value) (post : Memory.State → Prop) : Prop :=
  ∃ final, post final ∧ ∃ tr,
    Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.executing fn s .stop locals ts current) tr (.returning answer .stop final)

/-- The test itself preserves earlier blocks and all object locals.
The selected continuation establishes the remaining effects. -/
theorem branchThen {t : Test} {c : NatComparison} {ids : Identifiers}
    {x y : Clight.Ident} {a b : Int} {u v : Value} {answer : Value}
    {post : Memory.State → Prop}
    {yes no : Clight.Statement}
    (ok : Valid p fn t c ids)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (left : BinaryTest.Stable c m u a) (right : BinaryTest.Stable c m v b)
    (entry : Laws.Clight1FunctionEntry p rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p rt locals m current)
    (first : Reads p rt locals current x u) (second : Reads p rt locals current y v)
    (latest : TempEnvironment (clightModel p rt))
    (next : ∀ stored ts, Memory.ActiveLocals p rt locals m stored →
      (∀ {n w}, Reads p rt locals current n w → Reads p rt locals stored n w) →
      (∃ loc, locals.lookup t.dst = some (loc, byte) ∧
        Memory.dereference byte stored loc .zero .full (.int (if c.test a b then 1 else 0))) →
      Completes p rt fn locals (if c.test a b then yes else no) ts stored answer post) :
    Completes p rt fn locals (t.branch x y yes no) latest current answer post := by
  obtain ⟨exit, ext, resume⟩ := NatComparison.dec_callReturn ok.slice scalar contracts
    (x := u) (y := v) (a := a) (b := b) current
    (fun z h => left z (frame.preserved.trans h)) (fun z h => right z (frame.preserved.trans h))
  let test := c.test a b
  let value := Value.int (if test then 1 else 0)
  obtain ⟨_, found⟩ := entry.localLookup ok.localVar
  obtain ⟨stored, assign, last⟩ := (frame.afterCall ext).store entry found (.int _ _ _) value
  have cast : CastedValue (clightModel p rt) byte value := by
    unfold value
    cases test <;> intro <;> rfl
  have read := (Laws.byValueAssignment p rt).byValueReadback (type := byte) (.int _ _ _) cast assign
  let ts := latest.set t.tmp value
  obtain ⟨final, kept, tr, rest⟩ := next stored ts last
    (fun h => h.after entry frame ext found assign) ⟨_, found, read⟩
  let cond := Clight.Expr.binary .equal (.variable t.dst byte) (.constInt 0 sint) sint
  let k : Continuation (clightModel p rt) :=
    .sequence (.assign (.variable t.dst byte) (.tempVariable t.tmp byte))
      (.sequence (.sequence .skip (.ifThenElse cond no yes)) .stop)
  obtain ⟨_, steps⟩ := resume fn t.tmp locals latest k
  have target := (Laws.globalEnvironment p rt current).resolveFunctionMember ok.slice.namesNodup
    ok.member locals (entry.localAbsent ok.absent)
  obtain ⟨_, lu, ru⟩ := first
  obtain ⟨_, lv, rv⟩ := second
  have lcast := NatComparison.cast_of_read (program := p) (runtime := rt) (c := c)
    (left m (.refl m)) current
  have rcast := NatComparison.cast_of_read (program := p) (runtime := rt) (c := c)
    (right m (.refl m)) current
  have evaluates : ∃ r, EvalExpr (clightModel p rt) locals ts stored cond r ∧
      (clightModel p rt).boolValue r cond.typeOf stored = some (!test) := by
    refine ⟨.int (if test then 0 else 1), .binary (.lvalue (.local found) read) .constInt ?_, ?_⟩
    · unfold value
      cases test <;> rfl
    · cases test <;> rfl
  obtain ⟨_, cmp, decided⟩ := evaluates
  have targetBranch : (if !test then no else yes) = (if c.test a b then yes else no) := by
    unfold test
    cases c.test a b <;> rfl
  rw [← targetBranch] at rest
  exact ⟨final, kept, _, .cons .sequence <| .cons .sequence <| .cons .sequence <|
    .cons .skipSequence <|
    .cons (.call (argumentTypes := [object, object]) (resultType := byte)
      (convention := Clight.defaultCallingConvention) rfl (target.evaluation latest)
      (.cons (.lvalue (.local lu) ru) lcast (.cons (.lvalue (.local lv) rv) rcast .nil))
      target.findFunction rfl) <| steps.trans <| .cons .skipSequence <|
      .cons (.assign (.local found) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) assign) <|
      .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
      .cons (.ifThenElse cmp decided) rest⟩

/-- A comparison changes its own byte local and preserves all object
locals. The selected arm can return that byte or inspect other fields. -/
theorem branchRead {t : Test} {c : NatComparison} {ids : Identifiers}
    {x y : Clight.Ident} {a b : Int} {u v : Value} {o : UInt8}
    {yes no : Clight.Statement}
    (ok : Valid p fn t c ids)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (left : BinaryTest.Stable c m u a) (right : BinaryTest.Stable c m v b)
    (entry : Laws.Clight1FunctionEntry p rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p rt locals m current)
    (first : Reads p rt locals current x u) (second : Reads p rt locals current y v)
    (latest : TempEnvironment (clightModel p rt))
    (next : ∀ stored ts, Memory.ActiveLocals p rt locals m stored →
      (∀ {n w}, Reads p rt locals current n w → Reads p rt locals stored n w) →
      (∃ loc, locals.lookup t.dst = some (loc, byte) ∧
        Memory.dereference byte stored loc .zero .full (.int (if c.test a b then 1 else 0))) →
      Returns p rt fn locals m (if c.test a b then yes else no) ts stored o) :
    Returns p rt fn locals m (t.branch x y yes no) latest current o := by
  exact branchThen (answer := .int o.toUInt32) (post := m.PreservesExistingBlocks)
    ok scalar contracts left right entry frame first second latest next

/-- One short-circuiting branch. The selected continuation may make a
second call with the same two parameters. -/
theorem branch {t : Test} {c : NatComparison} {ids : Identifiers}
    {x y : Clight.Ident} {a b : Int} {u v : Value} {o : UInt8}
    {yes no : Clight.Statement}
    (ok : Valid p fn t c ids)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (left : BinaryTest.Stable c m u a) (right : BinaryTest.Stable c m v b)
    (entry : Laws.Clight1FunctionEntry p rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p rt locals m current)
    (first : Reads p rt locals current x u) (second : Reads p rt locals current y v)
    (latest : TempEnvironment (clightModel p rt))
    (next : ∀ stored ts, Memory.ActiveLocals p rt locals m stored →
      Reads p rt locals stored x u → Reads p rt locals stored y v →
      Returns p rt fn locals m (if c.test a b then yes else no) ts stored o) :
    Returns p rt fn locals m (t.branch x y yes no) latest current o := by
  apply branchRead ok scalar contracts left right entry frame first second latest
  intro stored ts active move _
  exact next stored ts active (move first) (move second)

/-- Read a comparator operand at the beginning of the frame. -/
theorem initialRead {n : Clight.Ident} {v : Value}
    (entry : Laws.Clight1FunctionEntry p rt fn xs m locals temps initial)
    (member : ParameterValueMember (model := clightModel p rt) n object v fn.parameters xs)
    (cast : CastedValue (clightModel p rt) object v) :
    Reads p rt locals initial n v :=
  entry.parameterDereference (Laws.assignmentSeparation p rt)
    (Memory.functionEntry_localBlocksInjective p rt entry) member
    ((Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast)

end CertiLean.EmitC.CompareBranch
