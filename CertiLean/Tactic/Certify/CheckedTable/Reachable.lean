/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.World

/-!
# The callbacks a checked file can reach

The additional table may give the program access to values other than
the call arguments, stored values and communication with other threads.
A table states which roots suffice. In a closed world the executions of
callbacks outside those reachable from the enlarged roots do not matter.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

/-- A step uses only the given roots, its arguments and new addresses.
It can share, mutate or allocate objects provided the indicated part of
the heap and its permitted set of closure names are preserved. -/
def ReadsFrom {Op : Type} (T : Source.Model.CallTable Op) (roots : SourceValue → Prop) : Prop :=
  ∀ ⦃S : SourceAddress → Prop⦄ ⦃N : Name → Prop⦄ ⦃op args state later result⦄,
    (∀ v : SourceValue, roots v → v.In S) → T.Step op args state later result →
    CertiLean.Runtime.State.Within S N state → (∀ v ∈ args, v.In S) →
    later.Within S N ∧ result.In S

namespace File

variable {input : Closing.Input} {file : File input} {member : Closing.Input}
  {value : Name → SourceValue} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {roots : SourceValue → Prop}
  {base : MpzGhost → Runtime.Interface} {w : HeaderWorld file.need input.program base}
  {foreign : Nat → SourceCalls} {depth : Nat}

/-- Values the file can read without first allocating them. The supplied
methods can also read their own closed terms and foreign stores. -/
def Roots (file : File input) (value : Name → SourceValue)
    (gives : Source.Model.ForeignAnswers) (roots : SourceValue → Prop)
    (w : HeaderWorld file.need input.program base) (args : List SourceValue) (v : SourceValue) : Prop :=
  v ∈ args ∨ roots v ∨ (∃ name, file.stored value name = some v) ∨
    gives.Stores v ∨ ∃ f, w.functions f ∧ f.Finds v

/-- The same source as `file.source`, before choosing its application relation. -/
noncomputable def primitives (file : File input) (T : Source.Model.CallTable Op)
    (value : Name → SourceValue) (gives : Source.Model.ForeignAnswers) :=
  ((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
    (file.stored value)).withTable T

/-- The additional external operations preserve the same invariant as
warm reads and the ordinary tables on the larger set of roots. -/
theorem stepsWithin {S : SourceAddress → Prop} {N : Name → Prop}
    (access : ReadsFrom T roots) (extra : ∀ v : SourceValue, roots v → v.In S)
    (stored : ∀ name v, file.stored value name = some v → v.In S)
    (received : ∀ v : SourceValue, gives.Stores v → v.In S) :
    (file.primitives T value gives).StepsWithin (file.primitives T value gives) S N := by
  have old := (Source.Model.routePrims_stepsWithin (.tables gives) file.smallTags S N
    received).withWarmCells stored
  exact { old with
    call := fun step inside held => by
      refine ⟨step, ?_⟩
      rcases step with ordinary | ⟨op, _, added⟩
      · exact (old.call ordinary inside held).2
      · exact access extra added inside held }

/-- Close the calls of the file over the supplied application relation. -/
noncomputable def applied (file : File input) (T : Source.Model.CallTable Op)
    (value : Name → SourceValue) (gives : Source.Model.ForeignAnswers) (calls : SourceCalls) :=
  (file.source T value (MatchedApplyClosure calls) gives).closeCallsAt
    file.globals file.declarations

/-- The execution of the member, at the given arguments and initial state. -/
def Body (member : Closing.Input) (p : CertiLean.Runtime.Primitives) (args : List SourceValue)
    (s entry : CertiLean.Runtime.State) (result : SourceValue) (final : CertiLean.Runtime.State) : Prop :=
  bindParams (CertiLean.Runtime.model p) member.declaration.params.toList args
      (Source.Model.enter s) = some entry ∧
    Exec (CertiLean.Runtime.model p) .empty entry member.code (.returned result final)

/-- Every run with arbitrary implementations of outside functions is a
run of the certified functions alone. This keeps both the entry and the
final state, so it applies to a call from any caller without changing the
result or the reference counts. -/
theorem bodyOfWorld (access : ReadsFrom T roots) (declared : member.declaration ∈ file.declarations)
    (code : member.declaration.value = .code member.code) (closed : w.Closed)
    (appliedNames : ∀ name ∈ modulePaps file.declarations, w.Names name)
    (apart : w.Apart foreign)
    {args : List SourceValue} {s entry final : CertiLean.Runtime.State} {result : SourceValue}
    (bounded : s.HeapBelowNext)
    (known : s.ClosuresOf (file.Roots value gives roots w args) w.Names)
    (run : Body member (file.applied T value gives (w.callsWith foreign depth))
      args s entry result final) :
    Body member (file.applied T value gives (w.calls depth)) args s entry result final := by
  have held {v : SourceValue} (root : file.Roots value gives roots w args v) :=
    CertiLean.Runtime.State.Reaches.in (state := s) root
  have steps := stepsWithin (file := file) (value := value) (gives := gives) (N := w.Names)
    access (fun _ h => held (.inr (.inl h)))
    (fun name _ h => held (.inr (.inr (.inl ⟨name, h⟩))))
    (fun _ h => held (.inr (.inr (.inr (.inl h)))))
  have agree := worldCalls_of_apart (N := w.Names)
    (S := fun a => s.Reaches (file.Roots value gives roots w args) a ∨ s.next ≤ a)
    (functions := fun source => ∃ f, w.functions f ∧ f.source = source)
    (by
      rintro _ ⟨f, member, rfl⟩
      exact f.primitives_stepsWithin fun _ h => held (.inr (.inr (.inr (.inr ⟨f, member, h⟩)))))
    (by
      rintro _ ⟨f, member, rfl⟩
      exact ⟨(w.certified member).declared, (w.certified member).isCode⟩)
    (by
      rintro _ ⟨f, member, rfl⟩
      exact closed member) apart depth
  exact (bodyRun_within (globals := file.globals) steps appliedNames agree declared code
    run.1 run.2 (known.within bounded) (fun _ h => held (.inl h))).1

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
