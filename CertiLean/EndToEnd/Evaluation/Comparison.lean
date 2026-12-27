/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Retain
public import CertiLean.EndToEnd.Claim.ComparisonHeader

/-!
# Compiled numerical predicates

A wrapper passes the final two arguments to a comparison and returns its byte.
The theorem checks the caller's code, the comparison and its helper functions
in the same program. It covers tagged and heap arguments, including aliases.
-/

@[expose] public section

namespace CertiLean.EmitC.BinaryTest

open Lean CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement Contract
open Tactic.Header.Inline.Numbers (Args Codec)
open NatCompareClight (Identifiers)

local notation "byte" => ScalarClight.uint8Type

/-- Names and arguments of a binary test in the emitted program. -/
structure Layout where
  ignored : List (Clight.Ident × Clight.CType)
  left : Clight.Ident
  right : Clight.Ident
  dec : Clight.Ident
  start : Clight.Ident
  dst : Clight.Ident
  tmp : Clight.Ident

/-- The variables and the target signature, including the intermediate byte. -/
def Layout.function (l : Layout) : Clight.Function :=
  let callee := Clight.Expr.variable l.dec
    (.function [object, object] byte Clight.defaultCallingConvention)
  let call := Clight.Statement.call (some l.tmp) callee
    [.variable l.left object, .variable l.right object]
  let dest := Clight.Expr.variable l.dst byte
  { returnType := byte
    callingConvention := Clight.defaultCallingConvention
    parameters := l.ignored ++ [(l.left, object), (l.right, object)]
    variables := [(l.dst, byte)]
    temporaries := [(l.tmp, byte)]
    body := .label l.start <| .sequence
      (.sequence (.sequence .skip call) (.assign dest (.tempVariable l.tmp byte)))
      (.sequence .skip (.return (some dest))) }

/-- The complete local namespace. No local may hide the comparison. -/
def Layout.names (l : Layout) :=
  (l.function.parameters ++ l.function.variables).map Prod.fst

/-- Check all parameter positions and the whole function against the layout. -/
def Layout.Matches (l : Layout) (fn : Clight.Function) : Prop :=
  fn = l.function ∧ l.names.Nodup ∧ l.dec ∉ l.names ∧
    (fn.parameters.map Prod.snd).all byValue = true

/-- Read the candidate identifiers only. The caller must also prove `Layout.Matches`. -/
def inspect (fn : Clight.Function) : Option Layout := do
  let (y, _) :: (x, _) :: rest := fn.parameters.reverse | none
  let [(dst, _)] := fn.variables | none
  let [(tmp, _)] := fn.temporaries | none
  let .label start (.sequence (.sequence (.sequence _
    (.call _ (.variable dec _) _)) _) _) := fn.body | none
  return ⟨rest.reverse, x, y, dec, start, dst, tmp⟩

/-- The numeral read by the runtime still has the same value when the
caller and its callees have allocated their local variables. -/
def Stable (c : NatComparison) (m : Memory.State) (v : Value) (a : Int) : Prop :=
  ∀ t, m.PreservesExistingBlocks t → c.domain.read MpzGhost.ofExtent t v = some a

/-- Run the compiler-generated wrapper. A nonempty prefix of ignored parameters
can include indices of dependent types. The comparison itself handles both fast
and big-number paths, and both reads may refer to the same object. -/
theorem executes {p : CheckedProgram} {rt : Interface} {l : Layout} {fn : Clight.Function}
    {c : NatComparison} {ids : Identifiers} {x y : Value} {a b : Int} {m : Memory.State}
    (shape : l.Matches fn) (slice : c.Slice p ids)
    (defined : (l.dec, .function (.internal
      (NatCompareClight.clight1DecFunction object ids))) ∈ p.input.definitions)
    (scalar : IsScalarRuntimeLayer.Includes rt) (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (first : Stable c m x a) (second : Stable c m y b)
    (front : List Value) (length : l.ignored.length = front.length) :
    ∃ final, m.PreservesExistingBlocks final ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) (front ++ [x, y]) .stop m) tr
        (.returning (.int (c.test a b).toUInt8.toUInt32) .stop final) := by
  obtain ⟨rfl, distinct, absent, byval⟩ := shape
  let fn := l.function
  let args := front ++ [x, y]
  obtain ⟨locals, temps, body, entry⟩ := Laws.functionEntry_nonempty p rt fn args m distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp byval param.2 (List.mem_map_of_mem member)))
    (by simp [fn, Layout.function, args, length])
  have sep := Laws.assignmentSeparation p rt
  have rx := first m (.refl m)
  have ry := second m (.refl m)
  obtain ⟨_, left, readL⟩ := entry.parameterDereference sep
    (Memory.functionEntry_localBlocksInjective p rt entry)
    (Keep.middle (model := clightModel p rt) length l.left x [(l.right, object)] [y])
    (NatComparison.readback_of_read (c := c) rx)
  have last : ParameterValueMember (model := clightModel p rt) l.right object y
      fn.parameters args := by
    have same : (l.ignored ++ [(l.left, object)]).length = (front ++ [x]).length := by
      simp [length]
    have h := Keep.middle (model := clightModel p rt) same l.right y [] []
    change ParameterValueMember (model := clightModel p rt) l.right object y
      ((l.ignored ++ [(l.left, object)]) ++ [(l.right, object)]) ((front ++ [x]) ++ [y]) at h
    rw [List.append_assoc, List.append_assoc] at h
    exact h
  obtain ⟨_, right, readR⟩ := entry.parameterDereference sep
    (Memory.functionEntry_localBlocksInjective p rt entry) last
    (NatComparison.readback_of_read (c := c) ry)
  have frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨middle, ext, run⟩ := NatComparison.dec_callReturn slice scalar contracts
    (x := x) (y := y) (a := a) (b := b) body
    (fun t h => first t (frame.preserved.trans h))
    (fun t h => second t (frame.preserved.trans h))
  have target := (Laws.globalEnvironment p rt body).resolveFunctionMember slice.namesNodup
    defined locals (entry.localAbsent absent)
  let dest := Clight.Expr.variable l.dst byte
  let k : Continuation (clightModel p rt) :=
    .sequence (.assign dest (.tempVariable l.tmp byte))
      (.sequence (.sequence .skip (.return (some dest))) .stop)
  obtain ⟨_, steps⟩ := run fn l.tmp locals temps k
  let result := Value.int (c.test a b).toUInt8.toUInt32
  have word : Value.int (if c.test a b then 1 else 0) = result := by
    unfold result
    cases c.test a b <;> rfl
  rw [word] at steps
  obtain ⟨_, dst⟩ := entry.localLookup (show (l.dst, byte) ∈ fn.parameters ++ fn.variables from
    List.mem_append_right _ List.mem_cons_self)
  obtain ⟨stored, assign, last⟩ := (frame.afterCall ext).store entry dst (.int _ _ _) result
  have cast : ∀ t, (clightModel p rt).cast result byte byte t = some result := by
    intro t
    unfold result
    cases c.test a b <;> rfl
  have load := (Laws.byValueAssignment p rt).byValueReadback
    (type := byte) (.int _ _ _) cast assign
  obtain ⟨final, free, kept⟩ := last.free entry
  exact ⟨final, kept, _, .cons (.internalFunction entry) <| .cons .label <| .cons .sequence <|
    .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call (argumentTypes := [object, object]) (resultType := byte)
      (convention := Clight.defaultCallingConvention) rfl (target.evaluation temps)
      (.cons (.lvalue (.local left) readL) (NatComparison.cast_of_read (c := c) rx body)
        (.cons (.lvalue (.local right) readR) (NatComparison.cast_of_read (c := c) ry body) .nil))
      target.findFunction rfl) <| steps.trans <| .cons .skipSequence <|
      .cons (.assign (.local dst) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) assign) <|
      .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
      .single (.returnSome (.lvalue (.local dst) load) (cast _) free)⟩

open Tactic.Header.Inline

/-- The two inputs can be encoded together in one memory. Only the number
of earlier arguments matters, as the comparison never inspects them. -/
def inputs {A : Type} (p : CheckedProgram) (rt : Interface) (l : Layout)
    (e : Codec A) (a b : A) : Inputs Unit (ClightCall p rt) where
  Rep _ x := ∃ front args, x.arguments = front ++ args ∧ l.ignored.length = front.length ∧
    Args e MpzGhost.ofExtent x.memory args [a, b]
  covers _ := by
    obtain ⟨m, xs, _, args⟩ := Numbers.covers e Numbers.extent [a, b] Memory.empty
    let front := List.replicate l.ignored.length (Value.long 1)
    exact ⟨⟨front ++ xs, m, .stop⟩, front, xs, rfl, (List.length_replicate ..).symm, args⟩

/-- A decision uses the same two byte values as a Boolean. -/
def answer : MemRep Bool :=
  .scalar (fun b => .uint8 b.toUInt8) boolValue_injective

/-- The compiled function terminates on every call representing the two
numbers, with the exact byte selected by the source decision. -/
def Computes {A : Type} (i : Closing.Input) (l : Layout) (e : Codec A) (a b : A) (result : Bool) :
    Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt l e a b).atCalls fun _ _ h => h)
    (answer.outputs i.program rt) (fun _ => result)

/-- A complete certificate for the entry, the comparison wrapper and the
helpers reached in this particular translation unit. -/
structure Checked (i : Closing.Input) (l : Layout) (c : NatComparison)
    (ids : Identifiers) (functions : List Clight.Ident) : Prop where
  shape : l.Matches i.function
  slice : c.Slice i.program ids
  wrapper : (l.dec, .function (.internal
    (NatCompareClight.clight1DecFunction object ids))) ∈ i.program.input.definitions
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: functions) = true

/-- Use the same checked call graph for every input, and every representation
read by the numerical domain. The caller may choose a nontrivial continuation. -/
theorem total {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers} {fs}
    (ok : Checked i l c ids fs) {A : Type} (e : Codec A) (lift : A → Int)
    (read : ∀ m x, c.domain.read MpzGhost.ofExtent m x =
      (e.read MpzGhost.ofExtent m x).map lift)
    (a b : A) (result : Bool) (eqn : c.test (lift a) (lift b) = result) :
    Computes i l e a b result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have names := i.programCertificate.definitionNamesNodup
  have root : DefinedFunctions i.program (i.identifier :: fs) i.function :=
    ⟨i.identifier, List.mem_cons_self, lookup_of_lookupKey
      (EndToEnd.ObjectIndex.lookupKey_of_member names (i.function_mem (of_decide_eq_true ok.member)))⟩
  have layer : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  refine Numbers.totalCalls
    (externalCallsClosed_of_callsClosedCheck names (callsClosedCheck_of_key ok.closed))
    ((oneResult_chosenBase _ _).externalsFunctional _ _) root (inputs p rt l e a b)
    (fun _ _ h => h) answer (fun _ => result) ?_
  rintro _ x ⟨front, args, he, len, rep⟩
  obtain ⟨u, v, rfl, left, right⟩ := rep.pair
  obtain ⟨final, _, tr, run⟩ := executes ok.shape ok.slice ok.wrapper layer
    (Tactic.Header.Inline.Code.registry _ _) (x := u) (y := v)
    (a := lift a) (b := lift b) (m := x.memory)
    (fun t h => by rw [read, (left.preserved Numbers.extent.framed h).value]; rfl)
    (fun t h => by rw [read, (right.preserved Numbers.extent.framed h).value]; rfl) front len
  rw [← he, eqn] at run
  exact ⟨_, final, tr, rfl, run⟩

/-- Integers range over the whole of `Int`, including heap-allocated negatives. -/
theorem signed {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers} {fs}
    (ok : Checked i l c ids fs) (domain : c.domain = .int)
    (a b : Int) (result : Bool) (eqn : c.test a b = result) :
    Computes i l Numbers.int a b result :=
  total ok Numbers.int id (fun _ _ => by rw [domain, Option.map_id]; rfl) a b result eqn

/-- Naturals use the corresponding nonnegative integer comparison. -/
theorem natural {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers} {fs}
    (ok : Checked i l c ids fs) (domain : c.domain = .nat)
    (a b : Nat) (result : Bool) (eqn : Tactic.Header.NatCompare.natTest c a b = result) :
    Computes i l Numbers.nat a b result :=
  total ok Numbers.nat (fun n => n) (fun _ _ => by rw [domain]; rfl) a b result
    ((Tactic.Header.NatCompare.natTest_eq_test c a b).symm.trans eqn)

end CertiLean.EmitC.BinaryTest
