/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.OwnedArithmetic
public import CertiLean.EndToEnd.Evaluation.CompareResult

/-!
# Calling an arithmetic header inside a larger computation

The new local holds a tagged word or a fresh MPZ. The other local
variables, the caller's inputs and any heap blocks allocated by previous
calls survive the store.
-/

@[expose] public section

namespace CertiLean.EmitC.OwnedNumber

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch

/-- The call and the assignment performed by a single instruction. -/
def statement (t : Test) (types : List Clight.CType) (args : List Clight.Expr) :
    Clight.Statement :=
  let call := t.call.call object types args
  .sequence (.sequence .skip call)
    (.assign (.variable t.dst object) (.tempVariable t.tmp object))

/-- The binary case takes two local object words. -/
def instruction (t : Test) (x y : Clight.Ident) : Clight.Statement :=
  statement t [object, object] [.variable x object, .variable y object]

/-- Check one call in the translation unit. -/
structure Site (p : CheckedProgram) (fn : Clight.Function)
    (t : Test) (callee : Clight.Function) : Prop where
  member : (t.dec, .function (.internal callee)) ∈ p.input.definitions
  absent : t.dec ∉ (fn.parameters ++ fn.variables).map Prod.fst
  dst : (t.dst, object) ∈ fn.parameters ++ fn.variables

/-- The postcondition retains the allocation frontier before the call
and the entry frontier just after the caller allocated its own locals. -/
structure Stored {A : Type} (p : CheckedProgram) (d : DigitTable)
    (locals : LocalEnvironment (clightModel p (chosenBase p d.ghost)))
    (m initial current stored : Memory.State) (dst : Clight.Ident) (w : Value)
    (e : Numbers.Codec A) (r : A) : Prop where
  frame : Memory.ActiveLocals p (chosenBase p d.ghost) locals m stored
  next : current.nextBlock.toNat ≤ stored.nextBlock.toNat
  stable : ∀ b, ¬ initial.validBlock b → current.validBlock b → current.AgreesAt stored b
  keep : ∀ {n v}, n ≠ dst →
    Reads p (chosenBase p d.ghost) locals current n v →
    Reads p (chosenBase p d.ghost) locals stored n v
  read : Reads p (chosenBase p d.ghost) locals stored dst w
  fresh : Fresh current stored w
  value : e.read d.ghost stored w = some r

variable {A : Type} {e : Numbers.Codec A} {p : CheckedProgram} {d : DigitTable}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {fn callee : Clight.Function} {t : Test} {m initial current : Memory.State}
  {xs : List Value} {x y : Clight.Ident} {u v : Value} {a b r : A}

/-- Store any fresh result of an arithmetic header, preserving all
other locals and the blocks allocated by earlier calls. -/
theorem step {types : List Clight.CType} {args : List Clight.Expr} {vs : List Value}
    (op : Builds p d callee vs current e r)
    (abi : fundefType (.internal callee) =
      .function types object Clight.defaultCallingConvention)
    (names : (p.input.definitions.map Prod.fst).Nodup) (site : Site p fn t callee)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p (chosenBase p d.ghost) locals m current)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost)))
    (passed : EvalExprList (clightModel p (chosenBase p d.ghost)) locals latest current
      args types vs) :
    let rt := chosenBase p d.ghost
    ∃ stored w, Stored p d locals m initial current stored t.dst w e r ∧
      ∀ tail, ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (.sequence (statement t types args) tail) .stop locals latest current) tr
        (.executing fn tail .stop locals (latest.set t.tmp w) stored) := by
  let rt := chosenBase p d.ghost
  obtain ⟨exit, w, ext, made, value, resume⟩ := op
  obtain ⟨block, dst⟩ := entry.localLookup site.dst
  obtain ⟨stored, put, last⟩ := (frame.afterCall ext).store entry dst (.pointer _ _) w
  have cast : CastedValue (clightModel p rt) object w := made.canonical.cast_eq
  have read := (Laws.byValueAssignment p rt).byValueReadback
    (type := object) (.pointer _ _) cast put
  have next : stored.nextBlock = exit.nextBlock := Memory.nextBlock_assignLocation put
  have agrees : ∀ b, ¬ current.validBlock b → exit.validBlock b → exit.AgreesAt stored b :=
    fun _ fresh _ => Memory.assignLocation_agreesAt_of_ne
      (by rintro rfl; exact fresh (frame.allocated.blockValid dst)) put
  refine ⟨stored, w, ⟨last, by rw [next]; exact ext.frontierMonotone, ?_, ?_,
    ⟨_, dst, read⟩, made.after (by rw [next]; exact Nat.le_refl _) agrees,
    made.read value agrees⟩, ?_⟩
  · intro b fresh valid
    have earlier := (Memory.ActiveLocals.ofEntry entry).allocated.blockValid dst
    exact (ext.agrees _ valid).trans (Memory.assignLocation_agreesAt_of_ne
      (by rintro rfl; exact fresh earlier) put)
  · rintro n v other ⟨b, found, load⟩
    refine ⟨b, found, Memory.assign_preserves_other_dereference ?_ put ?_⟩
    · intro eq
      have same := Memory.functionEntry_localBlocksInjective p rt entry dst found eq
      exact other same.symm
    · unfold Memory.dereference
      rw [← ext.dereferenceLocation (frame.allocated.blockValid found)]
      exact load
  intro tail
  let k : Continuation (clightModel p rt) :=
    .sequence (.assign (.variable t.dst object) (.tempVariable t.tmp object))
      (.sequence tail .stop)
  obtain ⟨_, run⟩ := resume fn t.tmp locals latest k
  have target := (Laws.globalEnvironment p rt current).resolveFunctionMember names site.member
    locals (entry.localAbsent site.absent)
  exact ⟨_, .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call (argumentTypes := types) (resultType := object)
      (convention := Clight.defaultCallingConvention) rfl (abi ▸ target.evaluation latest)
      passed target.findFunction abi) <| run.trans <| .cons .skipSequence <|
      .cons (.assign (.local dst) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) put) <|
      .single .skipSequence⟩

/-- A call needs exactly the two words read from the specified locals,
in the order selected by the caller. -/
theorem Binary.step (op : Binary p e callee a b r)
    (names : (p.input.definitions.map Prod.fst).Nodup) (site : Site p fn t callee)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p (chosenBase p d.ghost) locals m current)
    (left : Reads p (chosenBase p d.ghost) locals current x u)
    (right : Reads p (chosenBase p d.ghost) locals current y v)
    (first : Numbers.Reads e d.ghost current u a) (second : Numbers.Reads e d.ghost current v b)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    let rt := chosenBase p d.ghost
    ∃ stored w, Stored p d locals m initial current stored t.dst w e r ∧
      ∀ tail, ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (.sequence (instruction t x y) tail) .stop locals latest current) tr
        (.executing fn tail .stop locals (latest.set t.tmp w) stored) := by
  obtain ⟨_, lx, rx⟩ := left
  obtain ⟨_, ly, ry⟩ := right
  exact OwnedNumber.step (op.run first second) op.abi names site entry frame latest
    (args := [.variable x object, .variable y object])
    (.cons (.lvalue (.local lx) rx) ((op.cast first).cast_eq _)
      (.cons (.lvalue (.local ly) ry) ((op.cast second).cast_eq _) .nil))

end CertiLean.EmitC.OwnedNumber
