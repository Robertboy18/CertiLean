/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.RetainedDec
import CertiLean.Simulation.Concrete.Data.ScalarProjLet
import CertiLean.Simulation.Concrete.Heap.CoveredLeaf
import CertiLean.Simulation.Concrete.Body.Validate

/-!
# Retaining numeric constructor fields in a checked caller

`BodyModule.retainedFields` composes the checked projections, increments and
final release. The number of projections determines the required headroom.
An unchanged suffix starts with its numeric locals available for checked drops.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

open CertiLean.Runtime
open CertiLean.Simulation.Concrete.Heap

/-- While retaining fields, the parent remains an owned root. The source
tracks all locals that may be dropped in the numeric suffix, including those
that are initially unbound and later receive projections. -/
def Retaining (x : FVarId) (arity i : Nat) (drops : List FVarId) (s : Runtime.State) : Prop :=
  ∃ parent info fields roots, s.read x = some (.heap parent) ∧ fields.length = arity ∧
    RetainedPrefix s parent info fields i ∧ .heap parent ∈ roots ∧
    ReleaseReady s roots false true ∧ s.HeapBelowNext ∧ s.DropsBig drops

namespace Retaining
variable {x y : FVarId} {arity i : Nat} {drops : List FVarId} {s t : Runtime.State}

/-- A freshly returned constructor bound to an owned local supplies the first
prefix. Ownership coverage gives release readiness for the parent and its
children, including heap big numbers. -/
theorem ofCovered {frame : List Runtime.Value} {kept : List FVarId} {v : Runtime.Value}
    (result : s.NumericConstructor arity v) (read : s.read x = some v)
    (covered : LeafCovered ((x :: kept).filterMap s.read ++ frame) s)
    (big : s.DropsBig drops) :
    Retaining x arity 0 drops s := by
  obtain ⟨p, info, fields, rfl, len, lookup, numeric⟩ := result
  have ready := ReleaseReady.of_leafCascade (frame := frame) (owned := x :: kept)
    covered.1 (List.mem_cons_self ..) read covered.2.1 covered.2.2
  exact ⟨p, info, fields, [.heap p], read, len,
    ⟨lookup, numeric, by simp [KeptFields]⟩, List.mem_singleton_self _, ready, covered.1.below, big⟩

/-- The caller can drop a numeric temporary immediately after the member call.
Its release keeps the parent's payload and count, and ownership coverage
transfers to the surviving locals. -/
theorem afterNumeric {frame : List Runtime.Value} {kept : List FVarId}
    {v temp : Runtime.Value} {check : Bool}
    (result : s.NumericConstructor arity v) (read : s.read x = some v)
    (covered : LeafCovered ((y :: x :: kept).filterMap s.read ++ frame) s)
    (big : s.DropsBig (y :: drops)) (tempRead : s.read y = some temp)
    (dec : ReferenceDecrement temp 1 check false none s t) :
    Retaining x arity 0 drops t := by
  obtain ⟨p, info, fields, rfl, len, lookup, numeric⟩ := result
  have pre : RetainedPrefix s p info fields 0 := ⟨lookup, numeric, by simp [KeptFields]⟩
  have after := pre.dropNumeric (v := temp) (fun a eq =>
    big (List.mem_cons_self ..) (tempRead.trans (congrArg some eq))) dec
  exact ofCovered (frame := frame) (kept := kept)
    ⟨p, info, fields, rfl, len, after.lookup, after.numeric⟩
    ((dec.preserves_read x).trans read) (covered.decrement (frame := frame) tempRead dec)
    (fun _ member => big.decrement dec (List.mem_cons_of_mem _ member))

/-- A completed run supplies the source premise of the Clight release rule. -/
theorem finish (h : Retaining x arity arity drops s) : RetainedDrops x drops s := by
  obtain ⟨p, info, fields, _, read, rfl, pre, _, _, _, big⟩ := h
  exact ⟨p, info, fields, read, pre, fun _ member _ found => .inl (big member found)⟩

/-- The projection writes a numeric value. Incrementing it gives the child
an extra root, preserving release readiness even if two fields alias. -/
theorem step (h : Retaining x arity i drops s) {v obj : Runtime.Value} {check : Bool}
    (distinct : x.name ≠ y.name) (read : s.read x = some obj)
    (projection : ObjectProjection i obj s s v)
    (inc : Increment v 1 check false (s.write y v) t)
    (fits : CountsFit 1 (s.write y v)) :
    Retaining x arity (i+1) drops t := by
  obtain ⟨p, info, fields, roots, found, len, pre, root, ready, bounded, big⟩ := h
  cases Option.some.inj (read.symm.trans found)
  have kept := pre.stepOfFit projection inc ready (.root root) fits
  have parent : t.read x = some (.heap p) := by
    rw [inc.preserves_read, State.read_write_of_name_ne _ _ _ _ distinct, found]
  cases projection with
  | constructor lookup payload field =>
    cases Option.some.inj (pre.lookup.symm.trans lookup)
    cases payload
    have written : (s.write y v).DropsBig drops := by
      apply big.write
      intro _ _ _ a eq
      subst v
      exact pre.numeric.field pre.lookup rfl field
    have later := inc.keepsBigBelow.dropsBig ⟨bounded, written⟩
    have ready' : ReleaseReady (s.write y v) roots false true := ready.of_heap_eq rfl rfl
    cases inc with
    | taggedChecked => exact ⟨p, info, fields, roots, parent, len, kept, root, ready', later⟩
    | @heap obj child _ _ _ lookup =>
      have reached : Reaches (s.write y (.heap child)) roots child :=
        .field (.root root) pre.lookup rfl rfl (List.mem_of_getElem? field)
      refine ⟨p, info, fields, _, parent, len, kept, ?_, ready'.increment (count := 1)
        reached lookup ?_, later⟩
      · exact List.mem_append_right _ root
      · intro n single
        have room := fits child obj lookup
        rw [single] at room
        exact room

end Retaining

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : GeneratedCallee program runtime}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}

/-- Use the actual value and reference-count nodes of the body checker.
The intermediate source fact records the projection witness until the
increment gives the count bound. The continuation can either project again
or use `Retaining.finish` to release the fully retained parent. -/
theorem BodyModule.retainedProjectionIncWithBase
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader base}
    {module : BodyModule program functions} {witness : BodyWitness}
    {declaration : LetDecl .impure} {objectId : FVarId} {index arity : Nat}
    {next : Code .impure} {drops : List FVarId} {check : Bool}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat} {post : Runtime.State → Prop}
    (valueShape : declaration.value = .oproj index objectId)
    (fresh : objectId.name ≠ declaration.fvarId.name)
    (checked : module.checkAtWith profile P callee true true (.value (.rc witness))
      (.let declaration (.inc declaration.fvarId 1 check false next)) = true)
    (transport : ∀ {s}, Retaining objectId arity (index+1) drops s → post s)
    (extraKeeps : KeepsIncrementZero extra)
    (extraLet : KeepsLetAssign extra)
    (nextRecursive : module.checkAtWith profile P callee true true witness next = true →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds callee.directContext callee.lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => post sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration (.inc declaration.fvarId 1 check false next)) clightTail root
      (entryPremises :=
        [CountsReady (headroom + 1), fun _ sourceState _ =>
          Retaining objectId arity index drops sourceState, extra]) := by
  simp only [BodyModule.checkAtWith, BodyProfile.checkValueNode, BodyProfile.checkValue,
    BodyProfile.checkScalarConstructor, valueShape, Bool.or_false, Bool.false_or,
    Bool.true_and, Bool.and_eq_true, Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
    objectType⟩, ⟨⟨⟨⟨includes, ⟨header⟩⟩, _⟩, _⟩, nextChecked⟩⟩ := checked
  subst projectionIds_eq
  let projected : Runtime.State → Prop := fun s =>
    ∃ before obj value, Retaining objectId arity index drops before ∧
      before.read objectId = some obj ∧ ObjectProjection index obj before before value ∧
      s = before.write declaration.fvarId value
  refine LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq
    functionNames compatibility valueShape objectType (nextFact := projected)
    (fun h read projection => ⟨_, _, _, h, read, projection, rfl⟩)
    (fun _ outcome preservation held =>
      extraLet outcome.initialRelation.runtime outcome.finalRelation.runtime rfl
        outcome.allocationExtension preservation outcome.destinationLookup outcome.assignment
        held) ?_
  refine LocatedEntryRelation.countedIncRecursiveWith (certified := certified)
    (headroom := headroom) (nextFact := post) includes checkedProgramInput header
    directTarget functionNames (by decide) ?_ extraKeeps (nextRecursive nextChecked)
  rintro _ _ _ ⟨s, obj, v, h, read, projection, rfl⟩ readValue inc fits
  rw [State.read_write, ite_eq_left rfl] at readValue
  cases Option.some.inj readValue
  exact transport (h.step fresh read projection inc fits)

/-- Specialization to the primitives used for checking the body. -/
theorem BodyModule.retainedProjectionInc
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {witness : BodyWitness}
    {declaration : LetDecl .impure} {objectId : FVarId} {index arity : Nat}
    {next : Code .impure} {drops : List FVarId} {check : Bool}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat} {post : Runtime.State → Prop}
    (valueShape : declaration.value = .oproj index objectId)
    (fresh : objectId.name ≠ declaration.fvarId.name)
    (checked : module.checkAtWith profile P callee true true (.value (.rc witness))
      (.let declaration (.inc declaration.fvarId 1 check false next)) = true)
    (transport : ∀ {s}, Retaining objectId arity (index+1) drops s → post s)
    (extraKeeps : KeepsIncrementZero extra)
    (extraLet : KeepsLetAssign extra)
    (nextRecursive : module.checkAtWith profile P callee true true witness next = true →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds callee.directContext callee.lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => post sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration (.inc declaration.fvarId 1 check false next)) clightTail root
      (entryPremises :=
        [CountsReady (headroom + 1), fun _ sourceState _ =>
          Retaining objectId arity index drops sourceState, extra]) :=
  BodyModule.retainedProjectionIncWithBase (certified := certified)
    checkedProgramInput functionNames compatibility directTarget
    valueShape fresh checked transport extraKeeps extraLet nextRecursive

namespace Retaining

/-- The sequence is indexed by the actual declarations and their increment
check flags. It ends with the unchecked release of the parent. -/
def code (x : FVarId) (rest : Code .impure) :
    List (LetDecl .impure × Bool) → Code .impure
  | [] => .dec x 1 false false none rest
  | (d, check) :: ds => .let d (.inc d.fvarId 1 check false (code x rest ds))

/-- Each projection and increment consumes two nodes of the body witness.
The release consumes one last reference-count node. -/
def witness (rest : BodyWitness) : List (LetDecl .impure × Bool) → BodyWitness
  | [] => .rc rest
  | _ :: ds => .value (.rc (witness rest ds))

/-- Require the fields in order and keep the parent's binding live.
No restrictions on aliasing among the fields are needed. -/
def check (x : FVarId) (index : Nat) : List (LetDecl .impure × Bool) → Bool
  | [] => true
  | (d, _) :: ds =>
    match d.value with
    | .oproj i y => decide (i = index ∧ y.name = x.name ∧ x.name ≠ d.fvarId.name) &&
        check x (index+1) ds
    | _ => false

/-- Recover projection pairs and the untouched suffix from a caller body.
The local increment must name the immediately preceding projection. -/
def split? (x : FVarId) : Code .impure →
    Option (List (LetDecl .impure × Bool) × Code .impure)
  | .dec y 1 false false none rest =>
    if y.name = x.name then some ([], rest) else none
  | .let d (.inc y 1 flag false next) => do
    guard (y.name = d.fvarId.name)
    let (ds, rest) ← split? x next
    return ((d, flag) :: ds, rest)
  | _ => none

/-- A successful split reconstructs the original code without changing
any binding, count check or suffix. The separate `check` enforces field order. -/
theorem split_sound {x : FVarId} {body rest : Code .impure}
    {fields : List (LetDecl .impure × Bool)}
    (parsed : split? x body = some (fields, rest)) : body = code x rest fields := by
  fun_induction split? x body generalizing fields with
  | case1 y tail same =>
    have eq : y = x := by cases y; cases x; exact congrArg FVarId.mk same
    subst y
    cases parsed
    rfl
  | case2 => contradiction
  | case3 d y flag next ih =>
    by_cases same : y.name = d.fvarId.name
    · have eq : y = d.fvarId := by cases y; exact congrArg FVarId.mk same
      subst y
      simp only [guard, ↓reduceIte] at parsed
      cases h : split? x next with
      | none => rw [h] at parsed; contradiction
      | some pair =>
        obtain ⟨ds, tail⟩ := pair
        rw [h] at parsed
        change some ((d, flag) :: ds, tail) = some (fields, rest) at parsed
        cases parsed
        rw [ih h]
        rfl
    · simp only [guard, same, ↓reduceIte] at parsed
      contradiction
  | case4 => contradiction

end Retaining

/-- A checked sequence of any number of projection and increment pairs
followed by the parent's final release. Each increment consumes one unit of
headroom. The suffix receives the validated body and the numeric locals. -/
theorem BodyModule.retainedFieldsWithBase
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader base}
    {module : BodyModule program functions} {witness : BodyWitness}
    {objectId : FVarId} {index arity : Nat} {fields : List (LetDecl .impure × Bool)}
    {next : Code .impure} {drops : List FVarId} {tails : Bool}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    (length : index + fields.length = arity)
    (ordered : Retaining.check objectId index fields = true)
    (checked : module.checkAtWith profile P callee true true (Retaining.witness witness fields)
      (Retaining.code objectId next fields) = true)
    (holes : ∀ hole ∈ witness.holes next,
      CalleeBodyReadyWith certified program runtime projectionIds P base functions callee
        true module.statics module.cells tails true hole)
    (extraKeeps : KeepsIncrementZero extra)
    (extraLet : KeepsLetAssign extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive : CalleeBodyReadyWith certified program runtime projectionIds P base
      functions callee true module.statics module.cells tails true next →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds callee.directContext callee.lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => sourceState.DropsBig drops, extra]))
    (adapt : Runtime.DecrementRefinement base → Runtime.DecrementRefinement primitives) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (Retaining.code objectId next fields) clightTail root
      (entryPremises :=
        [CountsReady (headroom + fields.length), fun _ sourceState _ =>
          Retaining objectId arity index drops sourceState, extra]) := by
  induction fields generalizing index with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at length
    subst index
    simp only [Retaining.code, Retaining.witness] at checked
    have body := BodyModule.checkAtWith_sound (.rc witness) (.dec objectId 1 false false none next)
      (tails := tails) (certified := certified)
      (fun hole member => holes hole (by simpa [BodyWitness.holes] using member)) checked
    have release := body.retainedDecWithBase checkedProgramInput functionNames
      extraDecrement extraRelease extraPreserve nextRecursive adapt
    intro valid avoids below unreserved _ _ _ _ _ located counts h
    exact release valid avoids below unreserved located counts h.finish
  | cons pair fields ih =>
    obtain ⟨d, flag⟩ := pair
    simp only [Retaining.check] at ordered
    split at ordered
    · rename_i i y shape
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ordered
      obtain ⟨⟨rfl, same, distinct⟩, more⟩ := ordered
      have eq : y = objectId := by cases y; cases objectId; exact congrArg FVarId.mk same
      subst objectId
      simp only [Retaining.code, Retaining.witness] at checked
      simp only [Retaining.code, List.length_cons, ← Nat.add_assoc]
      apply BodyModule.retainedProjectionIncWithBase (certified := certified)
        (post := Retaining y arity (i+1) drops) (headroom := headroom + fields.length)
        checkedProgramInput functionNames compatibility directTarget shape distinct checked
        (fun h => h) extraKeeps extraLet
      intro rest
      exact ih (index := i+1) (by simp only [List.length_cons] at length; omega) more rest
    · contradiction

/-- Specialization to the primitives used for checking the body. -/
theorem BodyModule.retainedFields
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {witness : BodyWitness}
    {objectId : FVarId} {index arity : Nat} {fields : List (LetDecl .impure × Bool)}
    {next : Code .impure} {drops : List FVarId} {tails : Bool}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    (length : index + fields.length = arity)
    (ordered : Retaining.check objectId index fields = true)
    (checked : module.checkAtWith profile P callee true true (Retaining.witness witness fields)
      (Retaining.code objectId next fields) = true)
    (holes : ∀ hole ∈ witness.holes next,
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true module.statics module.cells tails true hole)
    (extraKeeps : KeepsIncrementZero extra)
    (extraLet : KeepsLetAssign extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive : CalleeBodyReadyWith certified program runtime projectionIds P primitives
      functions callee true module.statics module.cells tails true next →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds callee.directContext callee.lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => sourceState.DropsBig drops, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (Retaining.code objectId next fields) clightTail root
      (entryPremises :=
        [CountsReady (headroom + fields.length), fun _ sourceState _ =>
          Retaining objectId arity index drops sourceState, extra]) :=
  BodyModule.retainedFieldsWithBase (certified := certified)
    checkedProgramInput functionNames compatibility directTarget
    length ordered checked holes extraKeeps extraLet extraDecrement extraRelease extraPreserve
    nextRecursive (fun h => h)

end CertiLean.CompCert.V318.Concrete.Runtime
