/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Built.Inline
public import CertiLean.Tactic.Certify.Route.Linear

/-! # Realizing the headers of counted arrays on caller graphs -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Certify.ArrayLinearCall

/-- A graph from the empty initial world has the carrier and permissions
required for each counted array. The source step separately checks that the
array actually marked has exactly one owner. Other arrays may be shared. -/
theorem LinearModuleCallRefinesOver.graphRuns
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {externs : Source.Model.Externs} {smallTags : Bool}
    (runs : LinearModuleCallRefinesOver need base program projectionIds P function
      declaration code externs smallTags)
    (noBytes : need.byteWrites = false)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects) :
    ∀ codes, GraphRuns codes program
      (fun entry entryHeap => base (MpzGhost.withMalloc entry entryHeap).headed)
      ((Source.Model.routePrims externs smallTags).closeCalls P) function declaration code := by
  intro codes
  obtain ⟨initial, init, address, first, objects, world⟩ := found
  have started : StaticStart program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  refine ⟨initial, address, first, objects, init, world, fun digits state graph => ?_⟩
  have held : HeapHeld .all codes True (fun _ => False) _
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    (started.withDigits digits).heapHeld
  obtain ⟨w, m, -, same, -, h, -⟩ := graph.realize held
  have plain := graph.plain (by
    intro source obj lookup
    simp only [GroundStatics.initialSourceOf] at lookup
    split at lookup
    · next below =>
      obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 source below
      cases member
    · cases lookup)
  have headers : AtBlocks Header w state m := by
    intro a o found counted n c xs payload
    obtain ⟨word, load, byte, access⟩ := array_header_of_held h found (plain _ _ found) payload
    exact ⟨word, load, .inl byte, validAccess_of_range (access counted) rfl⟩
  refine ⟨w, m, same, h, ?_⟩
  intro args entry result final typed bound exec targets related casts caller locals temps k tmp
  have ready := (HeapHeld.of_all (need := need.toRouteNeeds) (strings := RouteStrings program)
    h).tieHeld projectionIds
  have tied : RouteTie need codes (RouteStrings program) (MpzGhost.withMalloc w state.heap).headed
      w w state m := by
    obtain ⟨n, writer⟩ := need
    change writer = false at noBytes
    subst writer
    exact ready.tied
  obtain ⟨v, m', w', traces, steps, stepExt, frame, after, _, value, resultType⟩ :=
    runs codes w state.heap args state entry result final typed bound exec _ _ _ targets
      caller locals temps k tmp ready.relation ⟨ready.counts, tied, headers⟩ h.reservedValid
      related casts
  exact ⟨v, m', w', traces, steps, stepExt, frame, after.withIds _, value, resultType⟩

end CertiLean.EndToEnd
