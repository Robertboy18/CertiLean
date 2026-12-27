/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Exact.String
public import CertiLean.Contract.String.Tests
public import CertiLean.Tactic.Certify.Calls.Name

/-! # Borrowed string tests in the counted simulation -/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StringTestOp)
open CertiLean.Tactic.Certify.StringCall (StringTie)

namespace CertiLean.Tactic.Certify.StringTests

open Contract.StringTests

variable {ids : ProjectionHeaderClight.Identifiers}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

private theorem boolWord (b : Bool) : Scalar.valueOfBool b = .int b.toUInt8.toUInt32 := by
  cases b <;> rfl

private theorem orderWord (x y : String) :
    Contract.orderingCode (String.compare x y) = (StringTestOp.order x y).toUInt32 := by
  unfold StringTestOp.order
  cases String.compare x y <;> rfl

/-- Both arguments are borrowed. A heap natural fails the position test
because it exceeds the string's end, without a read of its digits. -/
theorem refines [ObjectReading] {op : StringTestOp} {args s later r}
    (strings : ∀ {w m}, good w s m → StringTie w s m)
    (step : op.Step args s later r) :
    RuleRefines good ids (Call op) args s later r := by
  intro _ w m _ rel tied _ related
  obtain ⟨_, _, t, _, rfl, first, second, rfl, rfl⟩ := step
  rcases related with _ | ⟨left, _ | ⟨right, _ | _⟩⟩
  have fst := first.holds (strings tied) left
  refine ⟨_, w, m, ?_, .refl rel tied, ⟨.uint8 _, trivial⟩⟩
  cases op with
  | valid =>
    obtain ⟨n, rep, big, rfl⟩ := second
    refine ⟨_, _, t, rfl, fst, rfl, ?_⟩
    rcases rep with ⟨small, rfl⟩ | ⟨large, _, _, rfl, -⟩
    · exact .inl ⟨n, small, right.representation.eq_long_of_tagged, (boolWord _).symm⟩
    · obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp right
      have invalid : String.Pos.Raw.isValid t ⟨n⟩ = false :=
        String.Pos.Raw.isValid_eq_false_iff.mpr fun h =>
          Nat.not_le_of_gt (big large) (String.Pos.Raw.le_iff.mp h.le_rawEndPos)
      rw [invalid]
      exact .inr ⟨_, rfl, rfl⟩
  | lt =>
    obtain ⟨y, snd, rfl⟩ := second
    exact ⟨_, _, t, y, rfl, fst, snd.holds (strings tied) right, (boolWord _).symm, rfl⟩
  | cmp =>
    obtain ⟨y, snd, rfl⟩ := second
    exact ⟨_, _, t, y, rfl, fst, snd.holds (strings tied) right,
      congrArg Value.int (orderWord _ _).symm, rfl⟩

def entries : List Contract.Entry := StringTestOp.all.map entry

def callee (op : StringTestOp) : Clight.Fundef :=
  (entry op).fundef

def Externals (program : CheckedProgram) : Prop :=
  ∀ op : StringTestOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- String reads whose C function is one of `definitions` refine at any tie that represents the strings
of the heap. -/
theorem callsRefineAt [ObjectReading] {program : CheckedProgram}
    {definitions : List (Clight.Ident × Clight.GlobDef)} {ghost : MpzGhost}
    {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (defined : ∀ (op : StringTestOp) (id : Clight.Ident) (f : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some id →
        (id, .function f) ∈ definitions → f = callee op ∧
        ∀ {w s m}, good w s m → StringTie w s m)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable StringTestOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt StringTestOp.table good program runtime ids P primitives
      directContext caller R (definitions := definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun op _ _ _ _ step => ?_)
    (fun _ _ _ _ _ => id) (fun op i f h mem => (defined op i f h mem).1) closed ?_
  · obtain ⟨_, _, _, _, -, -, -, rfl, -⟩ := step
    exact fun _ => rfl
  intro op i f named member _ _ _ _ _ step typed
  rw [presentBy_eq_self (dropped := StringTestOp.table.dropped op) (by cases op <;> decide)]
  have rule : RuleRefines good ids ((entry op).rule ghost) _ _ _ _ :=
    refines (op := op) (defined op i f named member).2 step
  have included : entry op ∈ entries := List.mem_map_of_mem (StringTestOp.mem_all op)
  exact (rule.externalCallRunAt available included typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.StringTests
