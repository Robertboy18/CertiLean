/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.IOStartup

/-! # Calling the supplier from the initial memory

The initializers and the registered function are executed at consecutive
memories. The function takes no Clight arguments. Its complete return
postcondition applies to the same memory and world as the Clight trace.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Concrete calls of the supplying file and their result. The postcondition
can observe the returned memory, including any subsequent publication. -/
def Started (input : Closing.Input) (key : Name × String)
    (base : MpzGhost → Runtime.Interface) (plan : StaticPlan) (names : List (Name × String))
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (value : Name → SourceValue) (s t : CertiLean.Runtime.State) (result : SourceValue)
    (post : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    Prop :=
  let p := input.program.input
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  Registered input key.1 key.2 ∧ units = order.units ∧
  InitializersRun value units plan.state s ∧
  ∀ digits : DigitTable, ∃ memory first slot world last,
    let reserve := LiveRoot.kept p statics order slot
    let runtime := base (MpzGhost.withMalloc world s.heap).headed
    let model := clightModel input.program runtime
    first.digits = digits ∧ world.digits = digits ∧ first.Extends world ∧
    plan.Start p items noCode reserve first plan.state memory ∧
    (Global.ofProgram p).findSymbol (LiveRoot.entry key).2 = some slot ∧
    order.Called input.program (base (MpzGhost.withMalloc first plan.state.heap).headed)
      inits value memory last ∧ memory.AgreesAt last slot ∧ Slot p key.2 reserve world last ∧
    ∀ caller locals temps k tmp, ∃ word m w traces,
      ClightSemantics.Steps model (Laws.Clight1FunctionEntry input.program runtime)
        (.calling (.internal input.function) [] (.call (some tmp) caller locals temps k) last)
        traces (.executing caller .skip k locals (temps.set tmp word) m) ∧
      world.Extends w ∧ w.digits = digits ∧ last.PreservesReservedBlocks reserve m ∧
      post reserve w t m ∧ w.ValueRelation result word ∧
      GeneratedValueType result input.declaration.type

/-- Compose a call on typed warm tables with their actual establishment.
This removes all caller memory, argument and slot premises. -/
theorem Startup.call {input : Closing.Input} {key : Name × String} {more : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {plan : StaticPlan} {names : List (Name × String)}
    {units : List CellUnit} {order : InitializerOrder} {inits : List (Name × Clight.Ident)}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {need : RouteNeeds} {codes : Name → Value} {value : Name → SourceValue}
    {s t : CertiLean.Runtime.State} {result : SourceValue}
    {post : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (boot : Startup input key more base plan names units order inits members pointers cells)
    (le : more.toRouteNeeds.Extends need)
    (empty : input.function.parameters = [])
    (same : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      ∀ x ∈ statics.pointers, value x.1 = .heap (statics.address x.1))
    (runs : InitializersRun value units plan.state s)
    (call : (∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) →
      CallRunsIn (fun reserve w s m => BuiltMemory need codes input.program
          (Closing.TablesWarm members input.program.input pointers cells value) reserve w s m ∧
          Slot input.program.input key.2 reserve w m)
        post input.program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
        input.function (GeneratedValueType · input.declaration.type) [] s t result) :
    Started input key base plan names units order inits value s t result post := by
  obtain ⟨known, sequence, start⟩ := boot
  refine ⟨known, sequence, runs, fun digits => ?_⟩
  obtain ⟨memory, first, slot, initial, beginAt, named, _, launch⟩ := start digits
  obtain ⟨world, last, ended, larger, calls, agree, writable, typed, built⟩ :=
    launch value s same runs
  refine ⟨memory, first, slot, world, last, initial, ended, larger, beginAt, named, calls,
    agree, writable, ?_⟩
  intro caller locals temps k tmp
  obtain ⟨word, m, w, traces, steps, grows, table, kept, after, rel, valid⟩ :=
    call typed _ world last [] ⟨built need le codes, writable⟩ .nil (by rw [empty]; exact .nil)
      caller locals temps k tmp
  exact ⟨word, m, w, traces, steps, grows, table.trans ended, kept, after, rel, valid⟩

end CertiLean.EndToEnd.IOPublication
