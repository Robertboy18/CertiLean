module
import all Init.System.IO
import all Init.System.ST
import all Lake.Build.Job.Basic
import all Lake.Build.Trace
import CertiLean.Tactic.Axioms

/-!
# Dependency traces and incremental builds

The first results concern Lake's own operations. The graph results describe
selective rebuilding on arbitrary well-founded dependencies and relate public
imports to all imports in Lean module metadata.
The graph, build functions and evidence for each actual decision are inputs.
-/

namespace CertiLean.Toolchain.Dependencies
open Lake

/-- A left fold stores the traces in reverse order for constant-time insertion.
The digest still uses the original order. This holds for any starting trace. -/
theorem foldTrace (xs : List BuildTrace) (seed : BuildTrace) :
    let t := xs.foldl BuildTrace.mix seed
    t.inputs = xs.reverse ++ seed.inputs ∧
    t.hash = (xs.map BuildTrace.hash).foldl Hash.mix seed.hash ∧
    t.mtime = (xs.map BuildTrace.mtime).foldl max seed.mtime := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.map_cons, BuildTrace.mix] using ih (seed.mix x)

/-- Lake's list and array entry points combine the same ordered dependencies. -/
theorem array_eq_list (xs : Array BuildTrace) :
    mixTraceArray xs = mixTraceList xs.toList := by
  simp [mixTraceArray, mixTraceList, Array.foldl_toList]

/-- Folding the actual state merger cannot lose a request for a rebuild or
a cancellation. It accumulates the same dependency traces as a direct fold. -/
theorem mergeJobs (jobs : List JobState) (seed : JobState) :
    let final := jobs.foldl JobState.merge seed
    final.trace = (jobs.map JobState.trace).foldl BuildTrace.mix seed.trace ∧
    (final.wantsRebuild = true ↔ seed.wantsRebuild = true ∨ ∃ j ∈ jobs, j.wantsRebuild = true) ∧
    (final.canceled = true ↔ seed.canceled = true ∨ ∃ j ∈ jobs, j.canceled = true) := by
  induction jobs generalizing seed with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    obtain ⟨trace, wants, canceled⟩ := ih (seed.merge j)
    refine ⟨trace, ?_, ?_⟩
    · rw [wants]
      simp [JobState.merge, or_assoc]
    · rw [canceled]
      simp [JobState.merge, or_assoc]

#assert_axioms foldTrace array_eq_list mergeJobs

/-- If Lake accepts a saved aggregate hash, an intact artifact can be used
for the current inputs. Each trace in the list contributes exactly one hash.
Only the two lists in this decision must be distinguished by the digest. -/
theorem reuseInputs {A B ι : Type} [CheckExists ι] (info : ι)
    (world : ST.Internal.Void IO.RealWorld) (build : List A → B)
    (trace : A → BuildTrace) (saved current : List A) (artifact : B)
    (intact : (checkExists info world).val = true → artifact = build saved)
    (distinguish : mixTraceList (saved.map fun a => (trace a).hash) =
      mixTraceList (current.map fun a => (trace a).hash) → saved = current)
    (accepted : ((mixTraceList (current.map trace)).checkAgainstHash info
      (mixTraceList (saved.map trace)).hash world).val = true) :
    artifact = build current := by
  have digest (xs : List A) : (mixTraceList (xs.map trace)).hash =
      mixTraceList (xs.map fun a => (trace a).hash) := by
    have eq := (foldTrace (xs.map trace) (.nil)).2.1
    rw [List.map_map] at eq
    exact eq
  by_cases same : (mixTraceList (saved.map trace)).hash = (mixTraceList (current.map trace)).hash
  · have inputs := distinguish ((digest saved).symm.trans (same.trans (digest current)))
    simp [BuildTrace.checkAgainstHash, same, andM] at accepted
    exact (intact accepted).trans (congrArg build inputs)
  · have noMatch : ((mixTraceList (saved.map trace)).hash ==
        (mixTraceList (current.map trace)).hash) = false := by simp [same]
    simp [BuildTrace.checkAgainstHash, noMatch, andM] at accepted
    contradiction

/-- Evidence for a single target in a fixed build. The recipe captures all
local inputs and the list contains the values of all dependencies in order.
An intact file must come from the same recipe on the saved dependency values. -/
inductive Decision {A ι : Type} [CheckExists ι] (build : List A → A)
    (trace : A → BuildTrace) (info : ι) (current : List A) (output : A) : Prop
  | rebuilt (computed : output = build current)
  | reused (saved : List A) (world : ST.Internal.Void IO.RealWorld)
      (intact : (checkExists info world).val = true → output = build saved)
      (distinguish : mixTraceList (saved.map fun a => (trace a).hash) =
        mixTraceList (current.map fun a => (trace a).hash) → saved = current)
      (accepted : ((mixTraceList (current.map trace)).checkAgainstHash info
        (mixTraceList (saved.map trace)).hash world).val = true)

/-- Rebuild every dependency recursively. The definition uses each dependency
at its position in the recipe, so repeated edges and argument order matter. -/
noncomputable def rebuild {Key A : Type} (deps : Key → List Key)
    (wf : WellFounded (fun i j => i ∈ deps j)) (recipe : Key → List A → A) : Key → A :=
  wf.fix fun k rec => recipe k ((deps k).attach.map fun i => rec i.val i.property)

/-- A clean build needs no external correctness hypothesis. Unfolding the
well-founded recursion gives the ordinary recipe equation at every target. -/
theorem rebuild_eq {Key A : Type} (deps : Key → List Key)
    (wf : WellFounded (fun i j => i ∈ deps j)) (recipe : Key → List A → A) (k : Key) :
    rebuild deps wf recipe k = recipe k ((deps k).map (rebuild deps wf recipe)) := by
  unfold rebuild
  rw [WellFounded.fix_eq]
  simp

/-- A changed input reaches a target along zero or more dependency edges.
Edges point from a target to its ordered inputs. No tree or unique-parent
condition is needed. -/
inductive Affected {K : Type} (deps : K → List K) (changed : K → Prop) : K → Prop
  | here {k} : changed k → Affected deps changed k
  | via {i k} : i ∈ deps k → Affected deps changed i → Affected deps changed k

/-- Outside the affected set, even a different graph gives the same result.
At each unmarked node either we track all original inputs of the same recipe,
or we can drop the edges if an independent proof shows equal outputs. This cuts off propagation
at a stable interface, provided the output captures everything callers see. -/
theorem unaffected {K A : Type} {deps next tracked : K → List K}
    (wf : WellFounded (fun i k => i ∈ deps k)) (wf' : WellFounded (fun i k => i ∈ next k))
    {changed : K → Prop} {old new : K → List A → A}
    (same : ∀ k, ¬changed k → (deps k = next k ∧ old k = new k ∧ tracked k = deps k) ∨
      rebuild deps wf old k = rebuild next wf' new k)
    (k : K) (outside : ¬Affected tracked changed k) :
    rebuild deps wf old k = rebuild next wf' new k := by
  induction k using wf.induction with
  | h k ih =>
    obtain ⟨edges, recipe, follow⟩ | stable := same k fun edit => outside (.here edit)
    case inr => exact stable
    rw [rebuild_eq deps wf old k, rebuild_eq next wf' new k, ← edges, ← recipe]
    exact congrArg (old k) (List.map_congr_left fun i mem =>
      ih i mem fun path => outside (.via (follow.symm ▸ mem) path))

/-- Reachability is exact for possible influence. Even one-bit outputs suffice
to distinguish every reachable target, by propagating a change with OR.
A particular compiler can of course ignore an input. -/
theorem influence_iff {K : Type} (deps : K → List K)
    (wf : WellFounded (fun i k => i ∈ deps k)) (changed : K → Prop) (k : K) :
    Affected deps changed k ↔ ∃ old new : K → List Bool → Bool,
      (∀ i, ¬changed i → old i = new i) ∧ rebuild deps wf old k ≠ rebuild deps wf new k := by
  classical
  let old := fun (_ : K) (xs : List Bool) => xs.any id
  let new := fun (i : K) (xs : List Bool) => decide (changed i) || xs.any id
  constructor
  · intro path
    refine ⟨old, new, fun i h => by simp [old, new, h], ?_⟩
    have off (j : K) : rebuild deps wf old j = false := by
      induction j using wf.induction with
      | h j ih =>
        rw [rebuild_eq]
        simpa [old, List.any_map, List.any_eq_false] using ih
    have on : rebuild deps wf new k = true := by
      induction path with
      | here edit => rw [rebuild_eq]; simp [new, edit]
      | @via i j mem _ ih =>
        rw [rebuild_eq]
        exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
          ⟨_, List.mem_map_of_mem mem, ih⟩))
    rw [off, on]
    decide
  · rintro ⟨a, b, same, diff⟩
    exact Classical.byContradiction fun outside =>
      diff (unaffected wf wf (fun i h => .inl ⟨rfl, same i h, rfl⟩) k outside)

/-- A selective build needs decision evidence only at affected targets.
Outside that set, retaining the old clean output is sufficient, even after
edits to the import graph. The two builds can have different recipes. -/
theorem selective_eq_clean {K A ι : Type} [CheckExists ι] {deps next tracked : K → List K}
    (wf : WellFounded (fun i k => i ∈ deps k)) (wf' : WellFounded (fun i k => i ∈ next k))
    {changed : K → Prop} {old new : K → List A → A}
    (same : ∀ k, ¬changed k → (deps k = next k ∧ old k = new k ∧ tracked k = deps k) ∨
      rebuild deps wf old k = rebuild next wf' new k)
    (trace : A → BuildTrace) (info : K → ι) (actual : K → A)
    (keep : ∀ k, ¬Affected tracked changed k → actual k = rebuild deps wf old k)
    (steps : ∀ k, Affected tracked changed k →
      Decision (new k) trace (info k) ((next k).map actual) (actual k)) :
    actual = rebuild next wf' new := by
  funext k
  induction k using wf'.induction with
  | h k ih =>
    by_cases hit : Affected tracked changed k
    · rw [rebuild_eq, ← List.map_congr_left ih]
      cases steps k hit with
      | rebuilt computed => exact computed
      | reused saved world intact distinguish accepted =>
        exact reuseInputs (info k) world (new k) trace saved _ _ intact distinguish accepted
    · exact (keep k hit).trans (unaffected wf wf' same k hit)

/-- Local evidence composes over any well-founded dependency graph, including
shared dependencies. Every mix of verified cache hits and fresh computations
agrees at every target with the clean build obtained by recursion. -/
theorem incremental_eq_clean {Key A ι : Type} [CheckExists ι]
    (deps : Key → List Key) (wf : WellFounded (fun i j => i ∈ deps j))
    (recipe : Key → List A → A) (trace : A → BuildTrace) (info : Key → ι)
    (actual : Key → A)
    (steps : ∀ k, Decision (recipe k) trace (info k) ((deps k).map actual) (actual k)) :
    actual = rebuild deps wf recipe := by
  exact selective_eq_clean (tracked := deps) (changed := fun _ => True) (old := recipe) wf wf
    (fun _ _ => .inl ⟨rfl, rfl, rfl⟩) trace info actual
    (fun _ outside => (outside (.here trivial)).elim) (fun k _ => steps k)

/-- On Lean module metadata, every chain of public imports is a dependency
chain. The converse can fail because private imports also affect compilation. -/
theorem exported_subset (data : Lean.Name → Lean.ModuleData) (changed : Lean.Name → Prop)
    (k : Lean.Name) (path : Affected (fun i =>
      ((data i).imports.toList.filter Lean.Import.isExported).map Lean.Import.module) changed k) :
    Affected (fun i => (data i).imports.toList.map Lean.Import.module) changed k := by
  induction path with
  | here edit => exact .here edit
  | via mem _ ih =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    exact .via (List.mem_map_of_mem (List.mem_filter.mp he).1) ih

#assert_axioms reuseInputs rebuild_eq incremental_eq_clean
#assert_axioms unaffected influence_iff selective_eq_clean exported_subset

end CertiLean.Toolchain.Dependencies
