/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.Counted
public import CertiLean.Simulation.Concrete.Closure.LetStep
public import CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.EndToEnd.Claim.Retained.Binding

/-! # Execution of functions returning partial applications

A layout records the target of a partial application, its arity and the
origin of every captured value. The producer runs without a source execution
premise. Calling the returned function still needs a proof for its entry.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF CertiLean.Runtime
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- An erased operand captures the erased object. Every other operand
names a parameter by its position, including preceding erased slots. -/
structure ClosureLayout where
  target : Name
  arity : Nat
  captures : List (Option Nat)

namespace ClosureLayout

/-- Select the operands in order. Reject unbound variables. -/
def slots (params : List (Param .impure)) :
    List (Arg .impure) → Option (List (Option Nat))
  | [] => some []
  | .erased :: xs => (slots params xs).map (none :: ·)
  | .fvar x :: xs => do
    let n ← parameterSlot x params
    guard (n < params.length)
    return some n :: (← slots params xs)

/-- Materialize every fixed argument. The slot check and typed
parameters guarantee that every position used by the proof exists. -/
def fixedArgs (args : List Value) (slots : List (Option Nat)) : List Value :=
  slots.map fun slot => ((slot.bind (args[·]?))).getD Value.erased

/-- Read the closure target and capture order from the actual body. -/
def read? (globals : GlobalInfo) (params : List (Param .impure)) :
    Code .impure → Option ClosureLayout
  | .let d (.return x) => do
    let .pap f xs := d.value | none
    guard (x.name = d.fvarId.name)
    let arity ← globals.functionArity f
    let captured ← slots params xs.toList
    guard (captured.length < arity)
    return ⟨f, arity, captured⟩
  | _ => none

private theorem arguments {p : Primitives} {state entry : State}
    {args : List Value} {params : List (Param .impure)}
    {xs : List (Arg .impure)} {plan : List (Option Nat)}
    (bound : bindParams (model p) params args state = some entry)
    (arity : params.length = args.length)
    (objects : allObjectValues args) (checked : slots params xs = some plan) :
    EvalArgs (model p) entry xs (fixedArgs args plan) ∧ allObjectValues (fixedArgs args plan) := by
  induction xs generalizing plan with
  | nil =>
    cases checked
    exact ⟨.nil, by simp [allObjectValues, fixedArgs]⟩
  | cons a xs ih =>
    cases a with
    | type _ h => cases h
    | erased =>
      simp only [slots, Option.map_eq_some_iff] at checked
      obtain ⟨tail, h, rfl⟩ := checked
      obtain ⟨steps, good⟩ := ih h
      refine ⟨.cons .erased steps, ?_⟩
      intro v hv
      change v ∈ Value.erased :: fixedArgs args tail at hv
      rcases List.mem_cons.mp hv with rfl | hit
      · trivial
      exact good v hit
    | fvar x =>
      simp only [slots, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at checked
      obtain ⟨n, slot, _, test, tail, h, rfl⟩ := checked
      unfold guard at test
      split at test <;> try contradiction
      rename_i lt
      have valid : n < args.length := by rwa [← arity]
      obtain ⟨_, localRead⟩ := binding bound x
      rw [slot] at localRead
      have get : args[n]? = some args[n] := List.getElem?_eq_getElem valid
      obtain ⟨steps, good⟩ := ih h
      have eq : fixedArgs args (some n :: tail) = args[n] :: fixedArgs args tail := by
        simp [fixedArgs, valid]
      rw [eq]
      refine ⟨.cons (.fvar (localRead.trans get)) steps, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hit
      · exact objects _ (List.getElem_mem ..)
      exact good v hit

end ClosureLayout
end CertiLean.Source.Claim

namespace CertiLean.CompCert.V318.Concrete.Runtime
open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.ObjectRepresentationReadiness CertiLean.Source.Claim

namespace LocatedEntryRelation

/-- At the emitted allocation site the producer's checked layout determines
the actual C block, including code pointer, arity and every captured slot.
The entry, header and callee hypotheses are those of the Clight step lemma. -/
def ClosureSite (program : CheckedProgram) (function : Clight.Function)
    (globals : GlobalInfo) (params : List (Param .impure)) (body : Code .impure)
    (layout : ClosureLayout) : Prop :=
  ∀
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved boundary
        LP64ClightContext.context runtimeHeader main}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceJoins : JoinEnv}
    {sourceState : CertiLean.Runtime.State} {declaration : LetDecl .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {code : Name → Value} {functionName : Name} {info : Direct.FunctionInfo}
    {arguments : Array (Arg .impure)}
    {args : List CertiLean.Runtime.Value}
    {initial : CertiLean.Runtime.State}
    (setting : PapLetSetting certified program runtime directContext function)
    (callee : PapLetCallee program runtime directContext code functionName info)
    (located :
      LocatedEntryRelation program runtime projectionIds directContext function
        functionStringTable functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.let declaration (.return declaration.fvarId)) clightTail root)
    (valueShape : declaration.value = .pap functionName arguments)
    (objectResult : Direct.isObjectType declaration.type = true)
    (boxSetting :
      Arg.erased ∈ arguments.toList → Nonempty (PapLetBoxSetting runtimeHeader function))
    (sourceTyped : SourceStateTyped directContext sourceState)
    (bound : bindParams (CertiLean.Runtime.model primitives)
      params args initial = some sourceState)
    (length : params.length = args.length) (objects : CertiLean.Runtime.allObjectValues args)
    (arity : globals.functionArity functionName = some info.signature.params.size)
    (shape : body = .let declaration (.return declaration.fvarId)),
    let fixed := ClosureLayout.fixedArgs args layout.captures
    ∃ run : CapturedPapLetRun program runtime projectionIds setting.header callee.source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments fixed,
      ClosureBlockRelation run.finalAllocation.embedding code
        (CertiLean.Runtime.HeapObject.initialClosure layout.target layout.arity fixed).header
        layout.target layout.arity fixed run.finalMemory targetMemory.nextBlock

/-- Recover the C block representation at a located entry. -/
theorem closureBlock_of_layout {program : CheckedProgram} {fn : Clight.Function}
    {globals : GlobalInfo} {params : List (Param .impure)} {body : Code .impure}
    {layout : ClosureLayout} (checked : ClosureLayout.read? globals params body = some layout) :
    ClosureSite program fn globals params body layout := by
  intro moduleName declarationNames output resolved boundary runtimeHeader main certified
    runtime primitives projectionIds directContext functionStringTable functionContinuation
    loweringState targetLocals targetTemps allocation targetMemory sourceJoins sourceState
    declaration clightTail root code functionName info arguments args initial
    setting callee located valueShape objectResult boxSetting sourceTyped bound length objects arity shape
  subst body
  simp only [ClosureLayout.read?, valueShape, arity, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq, Option.pure_def] at checked
  obtain ⟨_, _, _, rfl, indices, hits, _, _, rfl⟩ := checked
  obtain ⟨evaluated, good⟩ := ClosureLayout.arguments bound length objects hits
  obtain ⟨run⟩ := exists_capturedPapLetRun setting callee located valueShape objectResult
    boxSetting evaluated sourceTyped
  exact ⟨run, run.freshClosure _ _ _ _ _ _ _ _ _ _ good⟩

end LocatedEntryRelation
end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF CertiLean.Source.Claim
open CompCert.V318 Concrete Concrete.Runtime EmitC
open EmitC.SemanticBridge EmitC.Simulation EmitC.RuntimeRefinement
open CertiLean.Runtime

/-- On every typed list of object arguments, the caller receives the fresh
closure with precisely these fixed arguments, in every memory satisfying
the same entry and reference count conditions as the counted refinement. -/
def ReturnsClosure (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (headroom : Nat) (layout : ClosureLayout) : Prop :=
  ∀ (args : List CertiLean.Runtime.Value) (state : State),
    ParametersTyped declaration.params.toList args → allObjectValues args →
      let fixed := ClosureLayout.fixedArgs args layout.captures
      ∃ last : State,
        last.heap state.next =
          some (HeapObject.initialClosure layout.target layout.arity fixed) ∧
        EntryCountedCallRun program (dispatcher program) dispatcherIds function
          (GeneratedValueType · declaration.type) headroom
          (nonvoidEntries declaration.params.toList args) state last (.heap state.next)

/-- Execute the checked body on arbitrary input objects. The stored target
and arity are recovered from the C certificate's own declaration table. -/
theorem EntryCountedRefines.returnsClosure {program : CheckedProgram} {fn : Clight.Function}
    {decl : Decl .impure} {code : Code .impure} {headroom : Nat} {globals : GlobalInfo}
    (refines : EntryCountedRefines program fn decl code headroom globals)
    (layout : ClosureLayout)
    (checked : ClosureLayout.read? globals decl.params.toList code = some layout) :
    ClosureLayout.read? globals decl.params.toList code = some layout ∧
      ReturnsClosure program fn decl headroom layout ∧
      LocatedEntryRelation.ClosureSite program fn globals decl.params.toList code layout := by
  refine ⟨checked, ?_, LocatedEntryRelation.closureBlock_of_layout checked⟩
  intro args state typed objects
  let p := Source.Model.prims.withPartialApply globals
  obtain ⟨entry, bound⟩ := bindParams_exists_of_length_eq
    (rt := model p) (sourceState := Source.Model.enter state) typed.length_eq
  have next : entry.next = state.next :=
    (State.heap_next_of_bindParams (state := Source.Model.enter state) bound).2
  unfold ClosureLayout.read? at checked
  split at checked
  · rename_i d x
    split at checked <;> try contradiction
    rename_i f xs target
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at checked
    obtain ⟨_, same, n, arity, indices, hits, _, lt, rfl⟩ := checked
    unfold guard at same lt
    split at same <;> try contradiction
    split at lt <;> try contradiction
    rename_i equal shorter
    have eq : x = d.fvarId := congrArg FVarId.mk equal
    subst x
    obtain ⟨eval, good⟩ := ClosureLayout.arguments bound typed.length_eq objects hits
    let fixed := ClosureLayout.fixedArgs args indices
    let alloc := entry.allocateClosure f n fixed
    have step : EvalLet (model p) entry d.type d.value alloc.1 (.heap state.next) := by
      rw [target]
      refine .partialApply eval (closurePartialApply_iff.mpr ⟨n, arity, ?_, good, rfl, ?_⟩)
      · simpa only [ClosureLayout.fixedArgs, List.length_map] using shorter
      · rw [next]
    refine ⟨Source.Model.leave state (alloc.1.write d.fvarId (.heap state.next)), ?_,
      refines _ _ _ _ _ typed bound
        (.letStep step (.return (Source.Model.read_write_same ..)))⟩
    change alloc.1.heap state.next = some (HeapObject.initialClosure f n fixed)
    exact next ▸ State.allocateClosure_lookup entry f n fixed
  · contradiction

end CertiLean.EndToEnd
