/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.Reuse

/-!
# Checking the pipeline one stage at a time

Each equality below can be proved by kernel reduction independently of the
others. The definitions stage checks the exact sequence of bodies and their
string tables. Emission and both lowerings can reuse the checked results. The
equations may use other forms of the parts of the pipeline, each with a
theorem that it is the same function.
-/

@[expose] public section

namespace CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.CompCert.V318

/-- A successful phase returns one of its expected results. -/
private theorem phase_ok {ε α : Type} {x : Except ε α} (h : x.isOk = true) :
    ∃ value, x = .ok value := by
  cases x with
  | ok value => exact ⟨value, rfl⟩
  | error _ => contradiction

/-- Assemble the pipeline's original equation from its exact stages. The
two levels of lowering use the emitted unit and that unit with the checked
initialization sections. Each group can be checked separately by the kernel.
The stages use the forms `ready`, `functions`, `text`, `build` and `lower`, which
are the parts of the pipeline themselves when the five equations are `rfl`. -/
theorem evaluate_of_phases (cfg : Config) (r : Recording) (e : Evaluation)
    {ready : type_of% @FunctionSectionReadiness.check}
    {functions : type_of% evaluateFunctions}
    {text : type_of% Initialization.initializationAndMainText}
    {build : type_of% Clight.build}
    {lower : type_of% lowerWithDefinitions}
    (ready_eq : ready = @FunctionSectionReadiness.check)
    (functions_eq : functions = evaluateFunctions)
    (text_eq : text = Initialization.initializationAndMainText)
    (build_eq : build = Clight.build)
    (lower_eq : lower = lowerWithDefinitions)
    (resolved : Resolve.resolveFunctionTable r.emitEnvironment r.internalized.declarations
      r.otherModuleDeclarations = .ok e.functions)
    (definitions : functions cfg.context
      ((r.functionSection e.functions resolved).context r.runtime)
      r.internalized.declarations.toList {} = .ok e.definitions)
    (emitted :
      ((ready (r.functionSection e.functions resolved) r.runtime).isSome,
        emitWithDefinitions (r.functionSection e.functions resolved) r.runtime e.definitions,
        (PartialApplicationCallableReadiness.check (r.functionSection e.functions resolved)
          r.runtime e.unit).isOk) = (true, .ok e.unit, true))
    (initialized :
      ((text r.moduleName r.emitEnvironment r.localDeclarations).isOk,
        build r.moduleName r.emitEnvironment r.localDeclarations,
        (PartialApplicationCallableReadiness.check (r.functionSection e.functions resolved)
          r.runtime (e.fileUnit cfg)).isOk) = (true, .ok e.sections, true))
    (lowered :
      ((lower cfg.context
          (declarationPrefix e.unit e.definitions)
          e.definitions []).isOk,
        lower cfg.context
          (declarationPrefix e.unit e.definitions)
          e.definitions (e.sections.nonWindowsSurfaceUnit cfg.context.target.charSignedness).items)
        = (true, .ok e.lowered)) :
    evaluate cfg r = .ok e := by
  subst ready_eq functions_eq text_eq build_eq lower_eq
  simp only [Prod.mk.injEq] at emitted initialized lowered
  obtain ⟨ready, used, callable⟩ := emitted
  have emit := (emitWithDefinitions_eq definitions).trans used
  obtain ⟨init, build, file⟩ := initialized
  obtain ⟨lowers, final⟩ := lowered
  obtain ⟨_, ready⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨_, callable⟩ := phase_ok callable
  obtain ⟨_, init⟩ := phase_ok init
  obtain ⟨_, file⟩ := phase_ok file
  obtain ⟨_, lowers⟩ := phase_ok lowers
  have items := emitWithDefinitions_items used
  have lowers := lowerWithDefinitions_ok (unit := e.unit) definitions
    (by rw [items, List.append_nil]) lowers
  have final := lowerWithDefinitions_ok (unit := e.fileUnit cfg) definitions
    (by simp only [Evaluation.fileUnit, Clight.GeneratedSections.withFunctionSection, items,
      List.append_assoc]) final
  unfold Evaluation.fileUnit at file final
  have step : evaluate cfg r = evaluateSection cfg.context r e.functions
      (r.functionSection e.functions resolved) := by
    unfold evaluate
    split
    · rename_i bad
      cases bad.symm.trans resolved
    · rename_i table good
      cases Except.ok.inj (good.symm.trans resolved)
      rfl
  rw [step]
  simp only [evaluateSection, ready, emit, callable, lowers, init, build, file, final, definitions]

end CertiLean.EndToEnd
