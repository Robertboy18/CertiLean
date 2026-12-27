/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.ForwardStatic
public import CertiLean.EndToEnd.Closing.Static.ReadWorld

/-!
# The concrete return of a static initializer

The counted call certificate supplies the count word after the call. Its embedding extension
ensures that the pointer returned by the helper still designates the original global.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The call returns the static pointer to every continuation, preserving the reserved blocks. -/
def ForwardedInitializer (program : CheckedProgram) (fn : Clight.Function)
    (memory : Memory.State) (reserved : Block → Prop) (allocation : BlockAllocation)
    (source : SourceAddress) : Prop :=
  let model := clightModel program (dispatcher program)
  let block := allocation.embedding source
  ∀ (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (k : ClightSemantics.Continuation model) (dst : Clight.Ident),
    ∃ later next traces,
      ClightSemantics.Steps model (Clight1FunctionEntry program (dispatcher program))
        (.calling (.internal fn) [] (.call (some dst) caller locals temps k) memory)
        traces (.executing caller .skip k locals
          (temps.set dst (.pointer block Offset.zero)) later) ∧
      memory.PreservesReservedBlocks reserved later ∧
      AllocationStateRelation dispatcherIds reserved next (tokenState allocation) later ∧
      next.ValueRelation (.heap source) (.pointer block Offset.zero) ∧
      later.load .int32 block 0 = some (.int 0)

/-- Invoke the checked two-member module on the actual stored address. -/
theorem StaticReadWorld.run {program : CheckedProgram} {name : Name} {id : Clight.Ident}
    {cell : Name × Expr × Clight.Ident × Clight.Ident} {memory : Memory.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {address : Name → SourceAddress}
    (world : StaticReadWorld program name id cell memory reserved allocation address)
    (init helper : Input) (same : init.program = program)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (forward : forwardErased? init.code = some helper.declaration.name)
    (body : helper.declaration.value = .code helper.code)
    (parameter : Param .impure) (params : helper.declaration.params.toList = [parameter])
    (read : readReturn? helper.code = some name)
    (objects : Input.tableObjectsCheck [init, helper] [(name, id)] = true)
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ ([] : List (Name × Expr × Clight.Ident × Clight.Ident)),
        GeneratedValueType (value entry.1) entry.2.1) →
      WarmModuleCountedRefinesAt
        (TablesWarm [init, helper] program.input [(name, id)] [] value)
        program (dispatcher program) dispatcherIds
        (GlobalInfo.ofDecls [init.declaration, helper.declaration])
        (tablesStored [(name, id)] [] value) [init.declaration, helper.declaration]
        init.function init.declaration init.code) :
    ForwardedInitializer program init.function memory reserved allocation (address name) := by
  subst program
  let value : Name → SourceValue := fun n => .heap (address n)
  let statics := [(name, id)]
  let P := [init.declaration, helper.declaration]
  let state := tokenState allocation
  obtain ⟨-, -, -, below, -⟩ := world.placed (name, id) (List.mem_singleton_self _)
  change address name < allocation.sourceNext at below
  have lookup : state.heap (address name) = some (CertiLean.Runtime.HeapObject.groundString "") :=
    GroundStatics.initialSource_heap below
  have persistent : state.Persistent (value name) := by
    intro a eq
    cases eq
    exact ⟨_, lookup, rfl⟩
  obtain ⟨final, exec, restored⟩ := forwardErased?_run
    (globals := GlobalInfo.ofDecls P) (P := P) (stored := tablesStored statics [] value)
    forward (by simp [P]) body params read
    (tablesStored_of_static (entry := (name, id)) (List.mem_singleton_self _)) persistent
  unfold ForwardedInitializer
  intro model block caller locals temps k dst
  obtain ⟨target, later, next, traces, steps, extends_, frame, relation, counts, -, related, -⟩ :=
    refines value (fun _ member => nomatch member) [] state (Source.Model.enter state)
      (value name) final (by rw [empty]; exact .nil) (by rw [empty]; rfl) exec
      reserved allocation memory [] caller locals temps k dst
      ⟨fun member h => (GroundStatics.placed_iff.mp world.placed).placedAt
        (Input.of_tableObjectsCheck objects member h), OnceStatics.warm_nil _ _ _ _ _⟩
      world.relation world.counts trivial world.valid .nil (by rw [noArgs]; exact .nil)
  rw [restored] at relation counts
  obtain ⟨⟨rc, load, encodes⟩, -, -⟩ := counts _ _ lookup
  change rc = 0 at encodes
  subst rc
  have eq : next.embedding (address name) = block := extends_.toBlock_eq below
  have result : target = .pointer block Offset.zero := by
    cases related.representation
    rw [eq]
  subst target
  rw [eq] at load
  exact ⟨later, next, traces, steps, frame, relation, related, load⟩

end CertiLean.EndToEnd.Closing
