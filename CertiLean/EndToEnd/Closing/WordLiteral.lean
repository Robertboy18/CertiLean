/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing
public import CertiLean.EndToEnd.Evaluation.WordRun
public import CertiLean.Simulation.Concrete.SelfTail.Entry
public import CertiLean.Simulation.Concrete.WordProgramStore

/-!
# Returning a tagged word literal

The nonallocating branch that returns a tagged literal refines the recorded
impure LCNF body under the word program boundary.
-/

@[expose] public section

namespace CertiLean.EndToEnd.WordLiteral

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation Concrete.Laws CertiLean.Source
local notation "objectType" => RuntimeHeaderClight.objectPointerType LP64ClightContext.context
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Exact lowering of a single word literal followed by a return. -/
def bodyOf (n : Nat) (label x tmp : Clight.Ident) : Clight.Statement :=
  .label label (.sequence
    (.sequence (.sequence .skip (.call (some tmp) WordNatural.functionExpression
      [WordNatural.argument n]))
      (.assign (.variable x objectType) (.tempVariable tmp objectType)))
    (.sequence .skip (.return (some (.variable x objectType)))))

/-- A literal in the tagged range takes the nonallocating branch of the actual
linked wrapper. The call, local store and return hold at every runtime. -/
theorem refines {program : CheckedProgram} (boundary : WordProgramBoundary program)
    (f : Clight.Function) (d : LetDecl .impure) (n : Nat) (label x tmp : Clight.Ident)
    (small : n < 2 ^ 63) (shape : d.value = .lit (.nat n))
    (params : List (Param .impure)) (arity : f.parameters.length = params.length)
    (names : ((f.parameters ++ f.variables).map Prod.fst).Nodup)
    (byValue : ∀ a ∈ f.parameters, ClightSemantics.ByValueType a.2)
    (vars : f.variables = [(x, objectType)])
    (ret : f.returnType = objectType) (distinct : wordName ∉ (f.parameters ++ f.variables).map Prod.fst)
    (body : f.body = bodyOf n label x tmp) :
    Refines program f params (.let d (.return d.fvarId)) Fragment.straightLine.Contract := by
  intro runtime primitives contract ids args typed memory k result exec
  have len := congrArg List.length typed
  simp only [List.length_map] at len
  obtain ⟨_, _, eval, rest⟩ := (Exec.let_iff _ _ _ _ _ _).mp exec
  rw [shape] at eval
  obtain ⟨rfl, rfl⟩ := (concreteLiteralEvaluation contract eval).deterministic (.natImmediate small)
  obtain ⟨_, read, rfl⟩ := (Exec.return_iff _ _ _ _ _).mp rest
  change (((entryState params args).write d.fvarId (.tagged n)).read d.fvarId) =
    some _ at read
  simp only [CertiLean.Runtime.State.read_write, ↓reduceIte] at read
  cases Option.some.inj read
  obtain ⟨locals, temps, entryMemory, entry⟩ := functionEntry_nonempty program runtime f
    (args.map scalarValue) memory names byValue (by rw [arity, List.length_map, len])
  obtain ⟨block, lookup⟩ := entry.variableLookup (identifier := x) (type := objectType)
    (by simp [vars])
  have absent := entry.localAbsent distinct
  obtain ⟨traces, afterCall, stored, steps, _, effect⟩ :=
    boundary.smallWordStoreUniform runtime small f locals temps entryMemory absent
      (Memory.functionEntry_localAllocationInvariant _ _ entry) tmp lookup rfl
  obtain ⟨finalMemory, freed⟩ := effect.allocated.freeLocalsExists (program := program)
    (runtime := runtime) (Memory.functionEntry_localBlocksInjective _ _ entry)
  let world := BlockAllocation.entry entryMemory.nextBlock
  have extendsFinal : world.Extends (BlockAllocation.entry finalMemory.nextBlock) := by
    refine ⟨Nat.le_refl _, ?_, fun h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
    rw [Memory.State.nextBlock_freeList freed, effect.frontier]
    exact effect.preserved.frontierMonotone
  let trace := (clightModel program runtime).emptyTrace
  refine ⟨locals, world, trace :: trace :: trace :: (traces ++ [trace, trace, trace, trace]),
    .returning (.long (taggedWord n)) k.callContinuation finalMemory,
    ?_, ResultRelation.returned extendsFinal
      (AllocationStateRelation.ofEmptyHeap (entryState_heap _ _) (entryState_next _ _)) ?_⟩
  · refine .cons (.internalFunction entry) ?_
    rw [body]
    refine .cons .label (.cons .sequence ?_)
    refine (steps _).trans ?_
    refine .cons .skipSequence (.cons .sequence (.cons .skipSequence
      (.cons (.returnSome (value := Value.long (taggedWord n))
        (.lvalue (value := Value.long (taggedWord n)) (.local lookup) (by exact effect.loaded))
        ?_ freed) (.refl _))))
    rw [ret]
    rfl
  · exact ⟨ValueRelation.tagged n small, trivial⟩

/-- Witnesses for the equations checked by the kernel at a literal body. -/
structure Parts where
  decl : LetDecl .impure
  value : Nat
  label : Clight.Ident
  localId : Clight.Ident
  temp : Clight.Ident

/-- Read only the witnesses. The equations in `checked` check the entire source and target. -/
def parts? (fe : FunctionEvaluation) : Option Parts := do
  let .code (.let d (.return _)) := fe.declaration.value | none
  let .lit (.nat n) := d.value | none
  let .label label _ := fe.lowered.function.body | none
  let [(x, _)] := fe.lowered.function.variables | none
  let [(tmp, _)] := fe.lowered.function.temporaries | none
  return ⟨d, n, label, x, tmp⟩

/-- Link only the demanded header over the lowered definitions of this evaluation. -/
def link (i : Closing.Input) (ok : (Config.lp64.linkWord i.evaluation).isOk = true) :=
  okValue (Config.lp64.linkWord i.evaluation) ok

/-- The selected definition survives assembly with the word header. -/
theorem member (i : Closing.Input) (linked : Config.lp64.WordLinked i.evaluation)
    (found : i.evaluation.lowered.definitions.lookup i.identifier =
      some (.function (.internal i.function))) :
    (i.identifier, .function (.internal i.function)) ∈ linked.program.input.definitions :=
  Program.assemble_loweredDefinition_mem _ _ _ _ _ _ (mem_of_lookup found) linked.assemble_eq

/-- The selected function and its source body in the evaluation linked with the word header. -/
theorem checked (i : Closing.Input) (linked : Config.lp64.WordLinked i.evaluation)
    (valid : i.evaluation.Valid Config.lp64 i.recording)
    (needed : WordBoundary.demanded (i.evaluation.fileUnit Config.lp64) = true)
    (p : Parts)
    (names : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup)
    (byValue : ∀ a ∈ i.function.parameters, ClightSemantics.ByValueType a.2)
    (small : decide (p.value < 2 ^ 63) = true)
    (shape : p.decl.value = .lit (.nat p.value))
    (arity : i.function.parameters.length = i.parameters.length)
    (vars : i.function.variables = [(p.localId, objectType)])
    (ret : i.function.returnType = objectType)
    (distinct : decide (wordName ∉ (i.function.parameters ++ i.function.variables).map Prod.fst) = true)
    (body : i.function.body = bodyOf p.value p.label p.localId p.temp)
    (code : i.code = .let p.decl (.return p.decl.fvarId)) :
    Refines linked.program i.function i.parameters i.code Fragment.straightLine.Contract := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  rw [code]
  exact refines boundary _ _ _ _ _ _ (of_decide_eq_true small) shape _ arity names byValue vars ret
    (of_decide_eq_true distinct) body

end CertiLean.EndToEnd.WordLiteral
