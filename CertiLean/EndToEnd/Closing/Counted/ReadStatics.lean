/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Read
public import CertiLean.EndToEnd.Closing.Static.Runs

/-! # Counted reads from a checked static image after caller placements -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The actual pointer globals and objects supply the table. From the same initial
world, callers may place closures and constructors and set scalar fields, leaving
the pointer globals intact. The code map uses the program's own function pointers. -/
def ReadStatics (input : Input) (runtime : Concrete.Runtime.Interface) (globals : GlobalInfo)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Input)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  let reserved := statics.PointerBlock input.program.input
  let values := plan.value items names
  let prims := (Source.Model.prims.withWarmCells
    (tablesStored statics.pointers [] values)).closeCallsAt globals P
  ∀ other,
    let codes := codePointerMap input.program input.directContext other
    let start := plan.Start input.program.input items codes reserved
    (∃ a m, start a plan.state m) ∧
    ∀ allocation state memory,
      ReachedFrom start codes (fun _ => False) allocation state memory →
      TablesWarm members input.program.input statics.pointers [] values reserved allocation memory ∧
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model prims) declaration.params.toList arguments
          (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model prims) .empty entryState code (.returned result bodyState) →
        ∀ argumentValues, allocation.ArgumentsRelation arguments argumentValues →
        ArgumentsCasted input.program runtime memory (function.parameters.map Prod.snd) argumentValues →
        ∀ caller callerLocals callerTemps continuation temporary,
          ClightCallReturns input.program runtime dispatcherIds reserved reserved function
            argumentValues caller callerLocals callerTemps continuation temporary memory allocation
            (GeneratedValueType · declaration.type) (Source.Model.leave state bodyState) result

/-- A checked plan gives the placement and counts needed by a counted reader.
The memory steps of the caller preserve the table at every member's signature. -/
theorem WarmModuleCountedRefinesAt.readStatics (input : Input)
    {runtime : Concrete.Runtime.Interface} {globals : GlobalInfo}
    {plan : StaticPlan} {names : List (Name × String)}
    {pointers : List (Name × Clight.Ident)} {members : List Input}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (named : plan.Named input.directContext)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Input.tableObjectsCheck members pointers = true)
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ ([] : List (Name × Expr × Clight.Ident × Clight.Ident)),
        GeneratedValueType (value entry.1) entry.2.1) →
      WarmModuleCountedRefinesAt (TablesWarm members input.program.input pointers [] value)
        input.program runtime dispatcherIds globals (tablesStored pointers [] value) P function
        declaration code) :
    ReadStatics input runtime globals plan names members P function declaration code := by
  subst pointers
  unfold ReadStatics
  intro items statics reserved values prims other codes start
  obtain ⟨memory, initialized, allocation, world⟩ := input.staticWorld sound
  have initial := world codes (named.codesAt (codePointers_codePointerMap input.program _ other))
  refine ⟨⟨allocation, memory, initialized, initial,
    (input.staticWorld_placed initialized initial reads).2, rfl⟩, ?_⟩
  have ready : ∀ {a s m}, start a s m →
      ClosureCallerReady dispatcherIds codes a s m reserved ∧
        ∀ block, reserved block → m.validBlock block := by
    rintro a s m ⟨_, w, outside, rfl⟩
    exact ⟨w.closureCallerReady fun source below inside => (outside _ inside).2 source below rfl,
      fun block inside => (outside block inside).1⟩
  intro a s m later
  have held := later.warm
    (tablesWarm_transport members input.program.input statics.pointers [] values) ready (by
      rintro _ _ _ ⟨init, w, _, _⟩
      have placed := GroundStatics.placed_iff.mp (input.staticWorld_placed init w reads).1
      exact ⟨fun member h => placed.placedAt (Input.of_tableObjectsCheck objects member h), nofun⟩)
  refine ⟨held, ?_⟩
  intro args entry result final typed bound exec targets related casted caller locals temps k t
  obtain ⟨⟨rel, counts, _⟩, valid⟩ := (later.mono (fun _ => False.elim)).ready ready
  obtain ⟨v, mem, alloc, traces, steps, ext, kept, after, _, _, val, ty⟩ :=
    refines values (fun _ h => nomatch h) args s entry result final typed bound exec reserved a m
      targets caller locals temps k t held rel counts trivial valid related casted
  exact ⟨v, mem, alloc, traces, steps, ext, kept, after, val, ty⟩

end CertiLean.EndToEnd.Closing
