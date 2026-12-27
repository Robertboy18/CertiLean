/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.PushFunction
public import CertiLean.Tactic.Certify.ArrayPersistent.PushSource

/-! # Decidable checks for the two-read initializer -/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open Contract
open CertiLean.EndToEnd.Closing
open CertiLean.Source.Claim


variable {input : Input} {runtime : Runtime.Interface} {program : CheckedProgram}
  {callee : GeneratedCallee program runtime} {table : Table program}
  {item array : Name} {code : Code .impure}

/-- Check a ground pointer read or a read of any once target of the table. -/
def checkRead (callee : GeneratedCallee program runtime) (table : Table program)
    (d : LetDecl .impure) : Bool :=
  table.checkGroundReadAt callee.directContext callee.lowered.function d ||
    (List.range table.onces.length).any fun i =>
      table.checkOnceReadAt callee.directContext callee.lowered.function i d

/-- Extend a checked tail with the successful read. -/
theorem readyRead {d : LetDecl .impure} (ok : checkRead callee table d = true)
    (tail : Ready callee table code) : Ready callee table (.let d code) := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact .ground h tail
  · obtain ⟨_, _, h⟩ := List.any_eq_true.mp h
    exact .once h tail

/-- Run the ordinary read and extern checks on the shape identified by Builder. -/
def check (callee : GeneratedCallee program runtime) (table : Table program) :
    Code .impure → Bool
  | .let d (.let e (.inc _ _ _ true (.inc _ _ _ true (.let ret _)))) =>
    checkRead callee table d && checkRead callee table e &&
      checkExternCall callee.toJoinedCallee [callee.declaration] ret (.return ret.fvarId)
        ``Array.push #[.erased, .fvar e.fvarId, .fvar d.fvarId] pushId (ArrayCall.callee .push)
        "lean_array_push" [true, false, false] none
  | _ => false

/-- The Boolean checks certify the body identified by the source builder. -/
theorem ready {code : Code .impure} (builder : Builder item array code)
    (ok : check callee table code = true) : Ready callee table code := by
  cases builder with
  | make _ _ _ _ _ shape _ =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at ok
    exact readyRead ok.1.1 (readyRead ok.1.2 (.inc (.inc (.push shape ok.2))))

/-- Reject a static or once entry shadowing the array primitive. -/
def apart {program : CheckedProgram} (t : Table program) : Bool :=
  t.statics.all (·.1 != ``Array.push) && t.cells.all (·.1 != ``Array.push)

/-- Combine line readiness and kernel reductions into a checked initializer. -/
theorem Checked.ofChecks {input : Input} {table : Table input.program} {item array : Name}
    (line : input.LineCalleeReady)
    (builder : Builder item array input.code)
    (empty : input.declaration.params.toList = [])
    (parameters : input.function.parameters = [])
    (defined : functionAt input.program.input.definitions pushId = some (ArrayCall.callee .push))
    (other : apart table = true)
    (ok : check (line.callee input.program runtime) table input.code = true) :
    Checked input runtime table := by
  rw [apart, Bool.and_eq_true] at other
  refine ⟨line, empty, parameters, defined, ?_, ?_, PersistentPush.ready builder ok⟩
  · exact fun e h => by simpa using List.all_eq_true.mp other.1 e h
  · exact fun e h => by simpa using List.all_eq_true.mp other.2 e h

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
