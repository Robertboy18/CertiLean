/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Counted
public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Simulation.Concrete.Call.TableCalls

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Linking same-thread stream getters as counted external calls

The source steps are added to the ordinary counted primitives using `withTable`.
The old primitives and their tables have no step at these names. The target
functions are the exact erased extern declarations. Each statement is for an
arbitrary program and caller, with no assumption on the code stored in the stream.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- These getters are disjoint from all old primitive and table names. -/
theorem outside (ch : StreamChannel) :
    ch.name ∉ Source.primNames ∧ ch.name ∉ CertiLean.Runtime.Primitives.tableNames := by
  cases ch <;> decide +kernel

/-- No choice of external answers gives the ordinary counted tables a getter. -/
theorem stuck (externs : Source.Model.Externs) (smallTags : Bool) (ch : StreamChannel)
    (args : List CertiLean.Runtime.Value) (state later : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) :
    ¬ (Source.Model.routePrims externs smallTags).call ch.name args state later result := by
  intro call
  apply Source.Model.Prim.not_of_not_mem (outside ch).1 (vs := args)
    (s := state) (s' := later) (r := result)
  cases externs with
  | none => exact call
  | tables => exact CertiLean.Runtime.Primitives.call_of_notMem_tableNames (outside ch).2 call

/-- A call on the extended table is precisely the read of that stream. -/
theorem call_iff {externs : Source.Model.Externs} {smallTags : Bool}
    {roots : StreamChannel → SourceAddress} {ch : StreamChannel}
    {args : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} :
    ((Source.Model.routePrims externs smallTags).withTable (StreamChannel.table roots)).call
      ch.name args state later result ↔ StreamChannel.Step roots ch args state later result :=
  Source.Model.CallTable.call_withTable_of_stuck (StreamChannel.table roots) ch
    (stuck externs smallTags ch)

/-- Live stream roots at a counted entry always give a joint source step and
C call. The runtime gets its fixed slots from the initial embedding. No foreign
answers, callback assumptions or successful-call witness are needed. -/
theorem read {roots : StreamChannel → SourceAddress} {initial : BlockAllocation}
    {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (framed : ghost.Framed) (live : ∀ ch, (state.heap (roots ch)).isSome)
    (relation : AllocationStateRelation ids reserved initial state memory)
    (tied : WithCounts 0 (RouteTie need code strings ghost initial) initial state memory)
    (externs : Source.Model.Externs) (smallTags : Bool) (ch : StreamChannel)
    (world : CertiLean.Runtime.Value) :
    let slots := fun ch => initial.embedding (roots ch)
    ∃ later out,
      ((Source.Model.routePrims externs smallTags).withTable (StreamChannel.table roots)).call
        ch.name [world] state later (.heap (roots ch)) ∧
      (entry slots ch).rule ghost [] memory (.pointer (slots ch) Offset.zero) out ∧
      StepsTo (WithCounts 0 (RouteTie need code strings ghost initial)) ids reserved
        initial memory initial later out ∧
      ∀ runtime : Runtime.Interface, ContractLayer.IncludesOf (entries slots) runtime ghost →
        runtime.externalCall (entry slots ch).external [] memory runtime.emptyTrace
          (.pointer (slots ch) Offset.zero) out := by
  let slots := fun ch => initial.embedding (roots ch)
  have atEntry : Placed roots slots initial := placed fun ch =>
    let ⟨_, found⟩ := Option.isSome_iff_exists.mp (live ch)
    relation.heapAddressBelow found
  obtain ⟨later, step⟩ := (StreamChannel.read_iff (roots := roots) (channel := ch)
    (state := state) world).mpr (live ch)
  obtain ⟨_, _, _, inc⟩ := id step
  obtain ⟨out, steps, update⟩ := StepsTo.exists_increment
    (RouteTie.step (projectionIds := ids) framed).increment relation tied
    (atEntry.related (.refl initial) ch) inc
  have rule : (entry slots ch).rule ghost [] memory (.pointer (slots ch) Offset.zero) out :=
    ⟨rfl, rfl, update.runs⟩
  exact ⟨later, out, call_iff.mpr step, rule, steps,
    fun _ contracts => contracts.exact (mem_entries slots ch) rule⟩

/-- The three C names are distinct. -/
theorem symbol_inj {x y : StreamChannel} (same : x.symbol = y.symbol) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd same (by decide +kernel)

/-- The exact LP64 prototypes to be matched against the caller's declarations. -/
def declarations (slots : StreamChannel → Block) : List (Clight.Ident × Clight.GlobDef) :=
  [StreamChannel.stdin, .stdout, .stderr].map fun ch =>
    (LP64ClightContext.sourceIdentifier ch.symbol, .function (entry slots ch).fundef)

/-- An exact declaration has the function of that slot. -/
theorem defines (slots : StreamChannel → Block) (ch : StreamChannel)
    (identifier : Clight.Ident) (fundef : Clight.Fundef)
    (resolution : LP64ClightContext.context.identifier ch.symbol = some identifier)
    (member : (identifier, .function fundef) ∈ declarations slots) :
    fundef = (entry slots ch).fundef := by
  obtain ⟨other, _, eq⟩ := List.mem_map.mp member
  have resolved : LP64ClightContext.sourceIdentifier ch.symbol = identifier :=
    Option.some.inj resolution
  obtain ⟨same, defn⟩ := Prod.mk.inj eq
  cases symbol_inj (LP64ClightContext.sourceIdentifier_injective (same.trans resolved.symm))
  exact (Clight.GlobDef.function.inj defn).symm

/-- Each checked declaration belongs to the list of available targets. -/
theorem declared (slots : StreamChannel → Block) (ch : StreamChannel) :
    (LP64ClightContext.sourceIdentifier ch.symbol, .function (entry slots ch).fundef) ∈
      declarations slots := by
  apply List.mem_map_of_mem
  cases ch <;> simp

variable {roots : StreamChannel → SourceAddress} {slots : StreamChannel → Block}
  {initial : BlockAllocation} {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {runtime : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives}
  {context : Direct.Context} {caller : Clight.Function}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- Each typed, non-shadowed call in the closed module executes the corresponding
declaration under the counted tie, for arbitrary caller code and nesting depth. -/
theorem calls (framed : ghost.Framed) (held : Placed roots slots initial)
    (contracts : ContractLayer.IncludesOf (entries slots) runtime ghost)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable (StreamChannel.table roots)).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TableCallsRefineAt (StreamChannel.table roots)
      (WithCounts 0 (RouteTie need code strings ghost initial)) program runtime ids P primitives
      context caller R (definitions := declarations slots) := by
  refine TableCallsRefineAt.of_runs (q := primitives)
    (fun ch => (entry slots ch).fundef) (fun _ => [])
    (fun _ => ⟨_, _, rfl⟩) (fun _ _ _ _ _ step => StreamChannel.Step.reads step)
    (fun _ _ _ _ _ => id) (defines slots) closed ?_
  exact fun _ _ _ _ _ _ _ _ _ _ step type => run framed held contracts step type

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
