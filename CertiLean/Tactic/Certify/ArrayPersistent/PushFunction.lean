/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Warm.Tables
public import CertiLean.Tactic.Certify.ArrayPersistent.PushBody

/-! # Running the generated Clight initializer in a warm world -/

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

variable {input : Input} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {w : BlockAllocation} {s last : CertiLean.Runtime.State} {m : Memory.State}
    {reserved : Block → Prop} {value : Name → SourceValue}
    {a : SourceAddress} {cap : Nat} {vs : List SourceValue} {v : SourceValue}

/-- The checked calls and parameter-free entry point of a copying initializer. -/
structure Checked (input : Input) (runtime : Runtime.Interface) (table : Table input.program) :
    Prop where
  line : input.LineCalleeReady
  empty : input.declaration.params.toList = []
  parameters : input.function.parameters = []
  defined : functionAt input.program.input.definitions pushId = some (ArrayCall.callee .push)
  noStatic : ∀ e ∈ table.statics, e.1 ≠ ``Array.push
  noCell : ∀ e ∈ table.cells, e.1 ≠ ``Array.push
  ready : Ready (line.callee input.program runtime) table input.code

/-- Source and target calls, with all reserved blocks and every object of the entry heap
preserved. The one fresh source address distinguishes the entry image from the ready-to-mark
return image. -/
theorem Checked.run {table : Table input.program} (checked : Checked input runtime table)
    (includes : ContractLayer.IncludesOf [arrayPushCopyEntry] runtime ghost)
    (relation : AllocationStateRelation ids reserved w s m)
    (counts : CountsReady 0 w s m)
    (valid : ∀ b, reserved b → m.validBlock b)
    (image : Image w s m a cap vs)
    (warm : TablesWarm [input] input.program.input table.statics table.cells value reserved w m)
    (typed : ∀ e ∈ table.cells, GeneratedValueType (value e.1) e.2.1)
    (execution : Exec (CertiLean.Runtime.model
      (primitives (tablesStored table.statics table.cells value) a cap vs))
      JoinEnv.empty (CertiLean.Source.Model.enter s) input.code (.returned (.heap s.next) last))
    (restored : CertiLean.Source.Model.leave s last = pushed s cap vs v)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel input.program runtime))
    (k : ClightSemantics.Continuation (clightModel input.program runtime)) (dst : Clight.Ident) :
    ∃ target n next traces,
      ClightSemantics.Steps (clightModel input.program runtime)
        (Clight1FunctionEntry input.program runtime)
        (.calling (.internal input.function) [] (.call (some dst) caller locals temps k) m)
        traces (.executing caller .skip k locals (temps.set dst target) n) ∧
      w.Extends next ∧ m.PreservesReservedBlocks reserved n ∧
      MarkState ids reserved next 0 (pushed s cap vs v) n ∧
      next.ValueRelation (.heap s.next) target ∧ Entry.Kept ⟨s, w, m⟩ next (pushed s cap vs v) n := by
  let callee := checked.line.callee input.program runtime
  let good := fun (u : BlockAllocation) (t : CertiLean.Runtime.State) (n : Memory.State) =>
    (t.next = s.next → Before ⟨s, w, m⟩ a cap vs u t n) ∧ (t.next ≠ s.next → After ⟨s, w, m⟩ u t n)
  have advanced : (pushed s cap vs v).next ≠ s.next := Nat.succ_ne_self _
  have empty : callee.declaration.params.toList = [] := checked.empty
  have parameters : callee.lowered.function.parameters = [] := checked.parameters
  obtain ⟨target, n, next, traces, steps, extension, frame, related, holds, result, _⟩ :=
    ClightCallRunAt.of_locatedRecursive_warm callee (projectionIds := ids)
      (primitives := primitives (tablesStored table.statics table.cells value) a cap vs)
      (good := good) (pre := Before ⟨s, w, m⟩ a cap vs) (premise := After ⟨s, w, m⟩)
      (warm := fun rs w m =>
        TablesWarm [input] input.program.input table.statics table.cells value rs w m ∧
        ∀ b, rs b → m.validBlock b)
      (arguments := []) (state := s) (entryState := CertiLean.Source.Model.enter s)
      (fun rs _ mem _ ⟨start, valid⟩ _ _ _ ext =>
        have root := tablesWarm_transport _ _ _ _ _ _ _ _ _ _ start ext
          (Memory.State.PreservesReservedBlocks.refl _ _)
        checked.ready.located input.programCertificate.definitionNamesNodup checked.defined includes
          (root.1 input (List.mem_singleton_self _))
          (fun e h => ⟨checked.noStatic e h, tablesStored_of_static h⟩)
          typed
          (fun member => fun sym => RootFrame.OnceFilled.of_warm root.2
            (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) valid sym)
          (fun e h => ⟨checked.noCell e h, tablesStored_of_cell h⟩) callee.returnTypesReady)
      (by rw [empty]; rfl) (SourceStateTyped.enter callee.directContext s)
      (fun _ _ _ _ _ rel h ext kept => (h.1 rfl).preserve rel ext kept rfl)
      execution
      (fun _ _ h => ⟨fun eq => absurd (restored ▸ eq) advanced, fun _ => ⟨h.counts, h.kinds, h.kept⟩⟩)
      reserved w m [] caller locals temps k dst relation
      ⟨fun _ => image.before counts, fun ne => (ne rfl).elim⟩ valid ⟨warm, valid⟩
      (by rw [empty]; exact .nil)
      (by rw [parameters]; exact .nil)
  rw [restored] at related holds
  have after := holds.2 advanced
  exact ⟨target, n, next, traces, steps, extension, frame,
    ⟨related, after.counts, after.kinds⟩, result, after.kept⟩

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
