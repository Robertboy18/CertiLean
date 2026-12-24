/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Built.Graph

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {codes : Name → Value} {globals : GlobalInfo} {need : RouteConfig}
  {base : MpzGhost → Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
  {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {P : List (Decl .impure)}
  {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
  {context : Direct.Context} {members : List Closing.Input}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}

/-- At each source graph the byte storage proof completes the tie for a writer.
The same construction handles calls with and without incoming closures. -/
theorem RouteWarmModuleCallRefinesAt.graphRuns
    (runs : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code)
    (empty : ∀ a m, warm (fun _ => False) a m)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects) :
    GraphRuns codes program
      (fun entry entryHeap =>
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      (primitives.closeCallsAt globals P) function declaration code := by
  obtain ⟨initial, init, address, first, objects, world⟩ := found
  have started : StaticStart program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  refine ⟨initial, address, first, objects, init, world, ?_⟩
  intro state graph
  obtain ⟨allocation, memory, _, _, h, preserve⟩ := graph.realize started.heapHeld
  have storage : ByteStorage allocation state memory := by
    apply preserve
    have absent : ∀ source obj,
        (GroundStatics.initialSourceOf first.sourceNext objects).heap source = some obj → False := by
      intro source obj lookup
      simp only [GroundStatics.initialSourceOf] at lookup
      split at lookup
      · next below =>
        obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 source below
        cases member
      · cases lookup
    exact ⟨fun _ _ lookup => (absent _ _ lookup).elim, fun _ _ lookup => (absent _ _ lookup).elim⟩
  refine ⟨allocation, memory, h, ?_⟩
  intro args entry result final typed bound exec targets related casts caller locals temps k tmp
  have ready := (h.of_all (need := need.toRouteNeeds) (strings := RouteStrings program)).tieHeld
    projectionIds
  obtain ⟨v, m', w', traces, steps, ext, frame, after, _, value, resultType⟩ :=
    runs allocation state.heap args state entry result final typed bound exec _ _ _ targets
      caller locals temps k tmp ready.relation
      ⟨ready.counts, { ready.tied with
        byteSpace := fun _ => storage.1
        byteOwner := fun _ => storage.2 }⟩ h.reservedValid (empty _ _) related casts
  exact ⟨v, m', w', traces, steps, ext, frame, after.withIds _, value, resultType⟩

/-- Fix the program's table invariant before quantifying over calls of foreign closures. -/
theorem RouteClosuresModuleCallRefines.forGraphs {built : List Name}
    (runs : RouteClosuresModuleCallRefines need base program context projectionIds members
      pointers cells value globals built P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      ∀ (calls : Nat → SourceCalls) (depth : Nat),
        (∀ below ≤ depth, RouteForeignClosuresAt need base program projectionIds codes built
          (Closing.TablesWarm members program.input pointers cells value) (calls below) below) →
          RouteWarmModuleCallRefinesAt codes globals need
            (nestedRouteBase program base (depth + 1))
            (((Source.Model.routePrims externs smallTags).withWarmCells
              (Closing.tablesStored pointers cells value)).withApplyClosure
                (MatchedApplyClosure
                  (gradedCalls
                    ((Source.Model.routePrims externs smallTags).withWarmCells
                      (Closing.tablesStored pointers cells value))
                    globals P built calls depth)))
            (Closing.TablesWarm members program.input pointers cells value) program projectionIds
            P function declaration code :=
  fun codes pointed => runs codes pointed _ (Closing.tablesWarm_transport _ _ _ _ _)
    (Closing.tablesWarm_mono _ _ _ _ _) (fun _ _ _ held => held)

end CertiLean.EndToEnd
