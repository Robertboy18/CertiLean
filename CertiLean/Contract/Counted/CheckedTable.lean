/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Run
public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Simulation.Concrete.Heap.TableKeeping

/-!
# A checked standard extern from an arbitrary table

`CheckedTable.step` uses an existing proof of `TableCallsRefineAt` for a table
disjoint from the caller's other primitives. The check uses the actual
declaration, symbol, erased arguments and result type. Matching the program
definition against the selected function is a separate lookup. The counted
body's recursive simulation carries the same invariant through setup, the
callee, the return and the store to the destination.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {ids : ProjectionHeaderClight.Identifiers}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- Add the same count requirement to both sides of the setup and store laws. -/
theorem TieSteps.withCounts (keeps : TieSteps ids good) (headroom : Nat) :
    TieSteps ids (WithCounts headroom good) where
  preserve _ _ _ _ _ _ := keeps.preserveCounts
  write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := keeps.writeCounts
  freeList _ _ _ _ _ _ := keeps.freeListCounts
  heap _ _ _ _ both same := ⟨fun _ _ found => both.1 _ _ (same ▸ found), keeps.heap both.2 same⟩

namespace CheckedTable

variable {Op : Type} {T : Source.Model.CallTable Op} {op : Op}
  {program : CheckedProgram} {runtime : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- A linked operation can change the heap arbitrarily provided it preserves
the two invariants used to justify in-place updates in the caller. -/
theorem keepsOfEffects (safe : primitives.KeepsInPlace)
    (change : ∀ op args s t v, T.Step op args s t v →
      s.KeepsCounted t ∧ s.KeepsConstructors t) :
    (primitives.withTable T).KeepsInPlace := by
  have update {name args state later result} (call : T.Call name args state later result) :
      state.KeepsCounted later ∧ state.KeepsConstructors later := by
    obtain ⟨op, _, step⟩ := call
    exact change op _ _ _ _ step
  exact ⟨{ safe.counted with
      call := fun call => call.elim safe.counted.call (fun read => (update read).1) },
    { safe.constructors with
      call := fun call => call.elim safe.constructors.call (fun read => (update read).2) }⟩

/-- The standard heap changes of a table preserve both invariants. -/
theorem keepsInPlace (safe : primitives.KeepsInPlace)
    (change : ∀ op args s t v, T.Step op args s t v → s.TableStep t) :
    (primitives.withTable T).KeepsInPlace :=
  keepsOfEffects safe fun op args s t v step =>
    let changes := change op args s t v step
    ⟨changes.keepsCounted, changes.keepsConstructors⟩

/-- Transfer the update and deletion guards to the recursive call relation. -/
theorem keepsClosed (safe : (primitives.withTable T).KeepsInPlace)
    (closed : ∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P (primitives.withTable T).call
        Source.Model.enter Source.Model.leave f args s t v) :
    CertiLean.Runtime.Primitives.KeepsInPlace { primitives with call := R } :=
  safe.closedCall (P := P) (R := R)
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d found code value _ _ _ _ _ bound =>
        body d found code value _ _ _ _ _
          ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
            (primitives.withTable T).call _ _ _).trans bound)

/-- Check the full application and its emitted erased standard extern call. -/
def check (T : Source.Model.CallTable Op) (op : Op) (fundef : Clight.Fundef)
    (resultScalar : Option Name) (callee : JoinedCallee program runtime) (P : List (Decl .impure))
    (decl : LetDecl .impure) (next : Code .impure) : Bool :=
  match decl.value with
  | .fap name args =>
      decide (name = T.name op) &&
        checkExternCall callee P decl next name args
          (LP64ClightContext.sourceIdentifier (T.symbol op)) fundef
          (T.symbol op) (T.dropped op) resultScalar
  | _ => false

variable {callee : JoinedCallee program runtime} {decl : LetDecl .impure} {next : Code .impure}
  {frame : Option RootFrame} {fieldReads : CertiLean.Runtime.DeleteReads}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {joins : JoinEnv}
  {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
  {resultRelation : ExecResult (CertiLean.Runtime.model { primitives with call := R }) →
    ClightSemantics.State (clightModel program runtime) → Prop}
  {tail : List Clight.Statement} {root : Option LexicalRoot}

/-- Compose a checked table call with a counted continuation. Only the
operation's own declaration needs to be present in the program and in the
list of definitions covered by the call proof. -/
theorem step {fundef : Clight.Fundef} {resultScalar : Option Name}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (keeps : TieSteps ids good)
    (safe : CertiLean.Runtime.Primitives.KeepsInPlace { primitives with call := R })
    (absent : ∀ args state later result, ¬ primitives.call (T.name op) args state later result)
    (closed : ∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P (primitives.withTable T).call
        Source.Model.enter Source.Model.leave f args s t v)
    (runs : TableCallsRefineAt T good program runtime ids P primitives callee.directContext
      callee.lowered.function R (definitions := definitions))
    (resultType : ExternResultType resultScalar decl.type →
      ∀ args state later result, T.Step op args state later result → GeneratedValueType result decl.type)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : (LP64ClightContext.sourceIdentifier (T.symbol op), .function fundef) ∈
      program.input.definitions)
    (listed : (LP64ClightContext.sourceIdentifier (T.symbol op), .function fundef) ∈ definitions)
    (checked : check T op fundef resultScalar callee P decl next = true)
    (rest : LocatedRecursiveWith frame
      (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads joins state next)
      program runtime { primitives with call := R } ids callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation joins sourceResult
      resultRelation next tail root [good]) :
    LocatedRecursiveWith frame
      (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads joins state (.let decl next))
      program runtime { primitives with call := R } ids callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation joins sourceResult
      resultRelation (.let decl next) tail root [good] := by
  unfold check at checked
  split at checked
  · rename_i name args shape
    obtain ⟨eq, accepted⟩ := Bool.and_eq_true_iff.mp checked
    obtain rfl : name = T.name op := of_decide_eq_true eq
    obtain ⟨call, named, symbol, notTail, outside, dropped, variables, typed⟩ :=
      checkExternCall_sound shape member nodup rfl accepted
    have id : call.identifier = LP64ClightContext.sourceIdentifier (T.symbol op) := by
      have eq := call.identifierResolution
      rw [symbol] at eq
      exact (Option.some.inj eq).symm
    have present : (call.identifier, .function call.fundef) ∈ definitions := by
      have found := functionAt_of_mem nodup call.member
      rw [id] at found
      rw [id, Option.some.inj (found.symm.trans (functionAt_of_mem nodup member))]
      exact listed
    rw [← named] at absent
    exact LocatedRecursiveWith.presentCallLetStep_of_lowering
      (nextInvariant := some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads joins state next)
      (pre := good) (post := good) (afterStore := good) (P := P)
      (fun _ _ _ _ _ relation _ _ extension _ existing tied =>
        keeps.preserve tied relation.runtime extension existing)
      call.toPresentLetTarget
      (fun _ _ _ _ _ => runs call op named symbol outside absent dropped present _ _ _ _)
      notTail (fun d mem same => absurd same (outside d mem))
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes variables)
      (fun destination _ _ _ emission _ lowering fresh =>
        call.callLowering destination emission lowering fresh)
      (fun _ _ _ _ called _ => resultType typed _ _ _ _
        (Source.Model.CallTable.step_of_closedCall named outside absent (closed _ _ _ _ _ called)))
      (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
        keeps.write tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
      (fun _ _ _ guarded evaluation =>
        CertiLean.Runtime.InPlaceAtWith.letStep guarded safe evaluation)
      rest
  · cases checked

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
