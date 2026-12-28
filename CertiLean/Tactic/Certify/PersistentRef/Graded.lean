/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Full
public import CertiLean.Tactic.Certify.CheckedTable.CallbackSteps

/-! # Nested closure applications in a scheduled reader

For functions whose entries the file certifies, the recursive proof
checks every application starting at a smaller depth. Calls through
other pointers must preserve the installed reference representations
in addition to the ordinary warm frame.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef.Scheduled

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.EndToEnd.Closing
open CertiLean.Source.Model (ForeignAnswers)

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {input : Closing.Input} {file : CheckedTable.File input}
  {gives : ForeignAnswers} {codes : Name → Value} {asked : List Contract.Entry}
  {rt : MpzGhost → Runtime.Interface} {built : List Name} {value : Name → SourceValue}
  {calls : Nat → SourceCalls} {depth : Nat}

/-- The obligation for the caller's closures, at a single nesting
depth. Every call of an unchecked name needs a run in each warm frame
that also preserves the writable slots at full persistent references. -/
structure Callbacks (file : CheckedTable.File input) (value : Name → SourceValue)
    (rt : MpzGhost → Runtime.Interface) (codes : Name → Value)
    (built : List Name) (call : SourceCalls) (depth : Nat) : Prop where
  keeps : CertiLean.Runtime.KeepInPlace call
  objects : ∀ {name args s t v}, call name args s t v → v.IsObject
  runs : ∀ entry heap,
    CalleesRunWithin input.program
      (nestedRouteBase input.program rt depth (MpzGhost.withMalloc entry heap).headed)
      ids codes (fun n args s t r => n ∉ built ∧ call n args s t r)
      (Along (file.tie codes entry heap)) (file.warm value)

/-- Keep all the ordinary primitives, static values, answers and
interleavings when computing a closure's source calls. -/
noncomputable def original (file : CheckedTable.File input) (gives : ForeignAnswers)
    (value : Name → SourceValue) :=
  source file gives value (Source.Model.primsAt file.smallTags).applyClosure

/-- Every file member refines its C function at depth one greater
than the closure calls it uses, under the very same slot invariant. -/
theorem Valid.usingCalls (valid : Valid file asked)
    (typed : file.TypedCells value)
    (ready : RouteRuntime input.program rt (.tables gives) asked)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    {applied : SourceCalls} {entry : BlockAllocation} {heap : CertiLean.Runtime.Heap}
    (keeps : CertiLean.Runtime.KeepInPlace applied)
    (objects : ∀ ⦃n xs x y v⦄, applied n xs x y v → v.IsObject)
    (runs : CalleesRunWithin input.program
      (nestedRouteBase input.program (runtime gives rt) depth (MpzGhost.withMalloc entry heap).headed)
      ids codes applied (Along (file.tie codes entry heap)) (file.warm value))
    {decl : Decl .impure} {fn : Clight.Function} {body : Code .impure}
    (member : decl ∈ file.declarations) (isCode : decl.value = .code body)
    (lookup : file.functions decl.name = some fn) :
    file.WarmRun value
      (nestedRouteBase input.program (runtime gives rt) (depth + 1)
        (MpzGhost.withMalloc entry heap).headed)
      ((original file gives value).withApplyClosure (MatchedApplyClosure applied))
      (Along (file.tie codes entry heap)) fn decl body := by
  have step := preserved.step (need := file.need) (code := codes) (initial := entry)
    (strings := RouteStrings input.program) («ids» := ids) (MpzGhost.withMalloc_framed entry heap).headed
  refine valid.runMember (apply := MatchedApplyClosure applied) member isCode lookup typed
    (CheckedTable.nested (runtime_ready gives ready) (depth + 1))
    (nestedRouteBase_contracts (CheckedTable.added ready (entries gives)).contracts _ _) ?_ ?_
  · exact keepsSource (((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _).withApplyClosure keeps)
  · exact CheckedTable.File.ApplicationsAt.ofCalleesWithin step
      (fun enabled _ _ _ held => held.1.closureHeap (by rw [enabled]; exact Bool.or_true _))
      keeps objects runs pointers (fun fact => fact)

/-- Every checked closure call has the required run at its actual
nesting depth. The premise on outside calls discharges no member call. -/
theorem Valid.graded (valid : Valid file asked)
    (typed : file.TypedCells value)
    (ready : RouteRuntime input.program rt (.tables gives) asked)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (closures : file.need.closures = true)
    (checked : BuiltCode input.program Runtime.Interface.empty file.functions file.declarations codes built)
    (callbacks : ∀ n ≤ depth, Callbacks file value (runtime gives rt) codes built (calls n) n) :
    ∀ entry heap,
      CalleesRunWithin input.program
        (nestedRouteBase input.program (runtime gives rt) depth (MpzGhost.withMalloc entry heap).headed)
        ids codes (gradedCalls (original file gives value) file.globals file.declarations built calls depth)
        (Along (file.tie codes entry heap)) (file.warm value) := by
  have safe : (original file gives value).KeepsInPlace :=
    keepsSource ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _)
  have keep := fun n (le : n ≤ depth) =>
    keepInPlace_gradedCalls (globals := file.globals) (P := file.declarations)
      (built := built) safe fun i h => (callbacks i (Nat.le_trans h le)).keeps
  intro entry heap
  refine calleesRun_gradedCalls (ι := BlockAllocation × CertiLean.Runtime.Heap)
    (tablesWarm_transport _ _ _ _ _) (tablesWarm_mono _ _ _ _ _)
    (good := fun i => Along (file.tie codes i.1 i.2))
    (fun _ _ _ _ held => held.1.closureHeap (by rw [closures]; exact Bool.or_true _))
    (runtimes := fun i n => nestedRouteBase input.program (runtime gives rt) n
      (MpzGhost.withMalloc i.1 i.2).headed)
    (fun _ n => nestedRouteBase_silent (runtime_ready gives ready).silent n _) checked
    (fun n le i => (callbacks n le).runs i.1 i.2) ?_ (entry, heap)
  intro n lt runs i decl member _ body isCode fn lookup args s t v call
  obtain ⟨params, bound, final, binding, execution, rfl⟩ := call
  have le := Nat.le_of_lt lt
  exact valid.usingCalls typed ready pointers (keep n le)
    (fun _ _ _ _ _ h => gradedCalls_results
      (fun lower h {_ _ _ _ _} => (callbacks lower (Nat.le_trans h le)).objects) h)
    (runs i) member isCode lookup args s bound v final params binding execution

end CertiLean.Tactic.Certify.PersistentRef.Scheduled
