/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Drops
public import CertiLean.Contract.Route.Check
public import CertiLean.EndToEnd.Closing.FilledCells

/-! # Sharing the switches of the counted route

Turning on scalar readback needs one additional check. A body checked without readback
may allocate a wide object without writing its fields. For these constructors we need the
setter chain and the runtime support used by the grouped rule.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- All parts of the counted tie. -/
abbrev RouteNeeds.all : RouteNeeds :=
  { RouteNeeds.filled true with stringWrites := true, floats := true }

/-- Each part requested by the first body is available in the second tie. -/
structure RouteNeeds.Extends (more need : RouteNeeds) : Prop where
  drops : need.drops = true → more.drops = true
  closures : need.closures = true → more.closures = true
  tags : need.tags = true → more.tags = true
  scalars : need.scalars = true → more.scalars = true
  arrays : need.arrays = true → more.arrays = true
  bytes : need.bytes = true → more.bytes = true
  writes : need.writes = true → more.writes = true
  stringWrites : need.stringWrites = true → more.stringWrites = true
  floats : need.floats = true → more.floats = true
  handles : need.handles = true → more.handles = true
  cells : need.cells = true → more.cells = true
  tasks : need.tasks = true → more.tasks = true

theorem RouteNeeds.all_extends (need : RouteNeeds) : RouteNeeds.all.Extends need :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

/-- An occurrence of a let and its continuation, including join bodies and case arms. -/
inductive LetIn (d : LetDecl .impure) (rest : Code .impure) : Code .impure → Prop where
  | here : LetIn d rest (.let d rest)
  | after {code next} (eq : RouteWitness.rest? code = some next) (inside : LetIn d rest next) :
      LetIn d rest code
  | body {j : FunDecl .impure} {next} (inside : LetIn d rest j.value) : LetIn d rest (.jp j next)
  | join {j next} (inside : LetIn d rest next) : LetIn d rest (.jp j next)
  | arm {name type x alts} {alt : Alt .impure} (mem : alt ∈ alts)
      (inside : LetIn d rest alt.getCode) :
      LetIn d rest (.cases (.mk name type x ⟨alts⟩))

theorem FillChain.letIn {d rest x info next mask code}
    (chain : FillChain x info next mask code) (h : LetIn d rest next) : LetIn d rest code := by
  induction chain with
  | done => exact h
  | scalar _ _ _ ih | usize _ _ ih => exact .after rfl ih

/-- Every let in the continuation occurs inside a path with unboxes. -/
theorem FillPath.letIn {d rest loads x info next mask code boxes}
    (chain : FillPath loads x info next mask code boxes) (h : LetIn d rest next) :
    LetIn d rest code := by
  induction chain with
  | done => exact h
  | scalar _ _ _ ih | usize _ _ ih => exact .after rfl ih
  | unbox _ _ _ _ _ drop _ ih =>
    rcases drop with rfl | ⟨_, rfl⟩
    · exact .after rfl ih
    · exact .after rfl (.after rfl ih)

/-- A let after the setter prefix also occurs in the original join body. -/
theorem JoinFill.letIn {d rest decl tail loads boxes code}
    (fill : JoinFill decl tail loads boxes code)
    (h : LetIn d rest tail) : LetIn d rest decl.value := by
  cases fill with
  | mk _ _ _ _ chain => exact chain.letIn h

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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails joins drops tags scalars closures : Bool}
    {excluded : List Name}
    {checked : List (Decl .impure)}
    {env : JoinEnv} {code : Code .impure} {need more : RouteNeeds}

/-- Runtime support for constructing and filling a wide object, with the coverage check
for every wide allocation in the body. -/
def WideCovered (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (runtimeHeader : Program.HeaderBoundary)
    (primitives : CertiLean.Runtime.Primitives) (need more : RouteNeeds) (code : Code .impure) : Prop :=
  ∀ d rest, LetIn d rest code → need.scalars = false → more.scalars = true →
    RouteWitness.smallCheck d.value = false →
    ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
      Nonempty (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
      ScalarSetRuntimeLayer.Includes runtime program ∧ Nonempty (ScalarSetters program runtimeHeader) ∧
      primitives.byteOrder = .little ∧ (RouteWitness.filled? d rest).isSome = true

/-- No additional check is needed if scalar reads are already enabled or remain disabled. -/
theorem WideCovered.unchanged (same : more.scalars = true → need.scalars = true) :
    WideCovered program runtime projectionIds runtimeHeader primitives need more code :=
  fun _ _ _ off on => by rw [off] at same; exact absurd (same on) Bool.false_ne_true

theorem WideCovered.next {rest}
    (h : WideCovered program runtime projectionIds runtimeHeader primitives need more code)
    (eq : RouteWitness.rest? code = some rest) :
    WideCovered program runtime projectionIds runtimeHeader primitives need more rest :=
  fun d k h' => h d k (.after eq h')

/-- The continuation of a checked setter prefix is itself checked. -/
theorem RouteBodyReady.afterFill {x info next mask}
    (ready : RouteBodyReady certified program runtime projectionIds P primitives functions callee
      pointers cells tails joins drops tags scalars closures excluded checked env code)
    (chain : FillChain x info next mask code) :
    RouteBodyReady certified program runtime projectionIds P primitives functions callee
      pointers cells tails joins drops tags scalars closures excluded checked env next := by
  induction chain with
  | done => exact ready
  | scalar _ _ _ ih | usize _ _ ih => apply ih; cases ready; assumption

/-- Raise the switches of a counted certificate. Only a switch from no scalar reads to
scalar reads needs coverage of the constructor setters. -/
theorem RouteBodyReady.mono
    (le : more.Extends need)
    (cover : WideCovered program runtime projectionIds runtimeHeader primitives need more code)
    (ready : RouteBodyReady certified program runtime projectionIds P primitives functions callee
      pointers cells tails joins need.drops need.tags need.scalars need.closures excluded checked env code) :
    RouteBodyReady certified program runtime projectionIds P primitives functions callee
      pointers cells tails joins more.drops more.tags more.scalars more.closures excluded checked env code := by
  have node {body : Code .impure}
      (h : CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails need.drops body) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails more.drops body := by
    cases eq : need.drops with
    | false => rw [eq] at h; exact h.liftDropsJoined
    | true => rw [le.drops eq]; rw [eq] at h; exact h
  induction ready with
  | «return» fvarId => exact .return fvarId
  | unreachable type => exact .unreachable type
  | tail allowed site => exact .tail allowed site
  | orderedTail allowed site header => exact .orderedTail allowed site header
  | filled ctor header includes setters little shape reference chain _ next =>
      exact .filled ctor header includes setters little shape reference chain
        (next (fun d rest h => cover d rest (.after rfl (chain.letIn h))))
  | unpacked ctor header includes setters little support helpers shape reference chain _ next =>
      exact .unpacked ctor header includes setters little support
        (fun enabled => ⟨le.scalars (helpers enabled).1, (helpers enabled).2⟩) shape reference chain
        (next (fun d rest h => cover d rest (.after rfl (chain.letIn h))))
  | memberCall call found internal notTail params erasedBox declared mask result value _ next =>
      exact .memberCall call found internal notTail params erasedBox declared mask result value
        (next (cover.next rfl))
  | @letStep env d rest k ready restNotTail notTail value small _ next =>
      have later := next (cover.next rfl)
      by_cases simple : RouteWitness.smallCheck d.value = true
      · exact .letStep (node ready) restNotTail notTail value
          (fun _ => RouteWitness.smallCheck_sound simple) later
      by_cases on : need.scalars = true
      · exact .letStep (node ready) restNotTail notTail value (fun _ => small on) later
      by_cases reads : more.scalars = true
      · obtain ⟨ctor, ⟨header⟩, layer, ⟨setters⟩, little, valid⟩ :=
          cover d k .here (by simpa using on) reads (by simpa using simple)
        obtain ⟨suffix, found⟩ := Option.isSome_iff_exists.mp valid
        unfold RouteWitness.filled? RouteWitness.afterFill? at found
        split at found
        · rename_i info args shape
          split at found
          · cases found
          · rename_i wide
            have chain := RouteWitness.fill?_sound _ _ _ _ _ found
            refine .filled ctor header layer setters little shape ?_ chain (later.afterFill chain)
            simp only [RouteWitness.smallCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at wide ⊢
            omega
        · cases found
      exact .letStep (node ready) restNotTail notTail value (fun h => (reads h).elim) later
  | persistentInc _ next => exact .persistentInc (next (cover.next rfl))
  | inc ready _ next => exact .inc (node ready) (next (cover.next rfl))
  | dec allowed ready _ next => exact .dec (le.drops allowed) (node ready) (next (cover.next rfl))
  | decKnown allowed includes header decrement fit _ next =>
      exact .decKnown (le.drops allowed) includes header decrement fit (next (cover.next rfl))
  | isShared ready shared _ next => exact .isShared (node ready) shared (next (cover.next rfl))
  | box includes header boxing littleEndian valueShape _ next =>
      exact .box includes header boxing littleEndian valueShape (next (cover.next rfl))
  | unbox projectionIds_eq certificate boxing scalar valueShape _ next =>
      exact .unbox projectionIds_eq certificate boxing scalar valueShape (next (cover.next rfl))
  | unboxObject allowed ids cert members includes boxing little object shape typed _ next =>
      exact .unboxObject (le.scalars allowed) ids cert members includes boxing little object shape
        typed (next (cover.next rfl))
  | wordLiteral boundary literals valueShape notSmall small object _ next =>
      exact .wordLiteral boundary literals valueShape notSmall small object (next (cover.next rfl))
  | scalarProjection allowed projectionIds_eq certificate composites_eq getters littleEndian
      valueShape typed aligned fit _ next =>
      exact .scalarProjection (le.scalars allowed) projectionIds_eq certificate composites_eq getters
        littleEndian valueShape typed aligned fit (next (cover.next rfl))
  | usizeProjection allowed projectionIds_eq certificate composites_eq getters valueShape typed
      bound _ next =>
      exact .usizeProjection (le.scalars allowed) projectionIds_eq certificate composites_eq getters valueShape
        typed bound (next (cover.next rfl))
  | pap allowed ready valueShape _ next =>
      exact .pap (le.closures allowed) (node ready) valueShape (next (cover.next rfl))
  | apply allowed header valueShape size_eq objectType bounded argumentTypes erasedBox _ next =>
      exact .apply (le.closures allowed) header valueShape size_eq objectType bounded argumentTypes erasedBox
        (next (cover.next rfl))
  | objectSet ready _ next => exact .objectSet (node ready) (next (cover.next rfl))
  | persistentDec decrement _ next => exact .persistentDec decrement (next (cover.next rfl))
  | setTag includes header _ next => exact .setTag includes header (next (cover.next rfl))
  | scalarSet includes setters littleEndian fit aligned _ next =>
      exact .scalarSet includes setters littleEndian fit aligned (next (cover.next rfl))
  | usizeSet includes setters fit _ next => exact .usizeSet includes setters fit (next (cover.next rfl))
  | delete includes header decrement _ next =>
      exact .delete includes header decrement (next (cover.next rfl))
  | fillJoin allowed free typed route box ctor header includes setters little support helpers fill _ _ _
      body reuse tail =>
      exact .fillJoin allowed free typed route box ctor header includes setters little support
        (fun enabled => ⟨le.scalars (helpers enabled).1, (helpers enabled).2⟩) fill
        (body (fun d k h => cover d k (.body h)))
        (reuse (fun d k h => cover d k (.join (.arm List.mem_cons_self h))))
        (tail (fun d k h => cover d k (.body (fill.letIn h))))
  | jp allowed fresh _ _ body next =>
      exact .jp allowed fresh (body (fun d k h => cover d k (.body h)))
        (next (fun d k h => cover d k (.join h)))
  | jmp arguments allowed header declared => exact .jmp arguments allowed header declared
  | scalarIf discriminantType route _ arms =>
      exact .scalarIf discriminantType route
        (fun alt mem => arms alt mem (fun d k h => cover d k (.arm mem h)))
  | scalarSwitch lookup uint8 route _ arms =>
      exact .scalarSwitch lookup uint8 route
        (fun alt mem => arms alt mem (fun d k h => cover d k (.arm mem h)))
  | objectCases allowed layer lookup objectType bounded _ arms =>
      exact .objectCases (le.tags allowed) layer lookup objectType bounded
        (fun alt mem => arms alt mem (fun d k h => cover d k (.arm mem h)))

end CertiLean.CompCert.V318.Concrete.Runtime
