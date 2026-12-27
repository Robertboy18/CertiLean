/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.ReadLet

/-!
# The warm once read of a tagged static

`OnceStatics.Warm.taggedStatement` runs the Clight call `temporary = once(&slot, &cell, init)` of
`typedOnceReadCall`, through the Clight1 function of `lean_obj_once`, for a once static whose
stored value is `.tagged payload`. Its premises: the statics are `Warm` in `rootMemory` and
`(name, slot, cell)` is one of their cells; the definitions of the program have distinct names and
an initial memory whose next block is that of `rootMemory`; the current `memory` preserves the
existing blocks of `rootMemory`; the slot, cell and init parameters of the once function are
distinct and the state field of the cell is at offset zero; the program defines `ids.once` as that
Clight1 function; `init` is a global symbol; and the caller's locals do not bind `ids.once`,
`slot`, `cell` or `init`. Then some final memory preserves the existing blocks of `memory`, and
under any continuation the statement `.sequence .skip` of the call steps to `.skip` with
`temporary` set to `.long (taggedWord payload)`. Only the warm path of the once function runs:
neither `lean_obj_once_cold` nor the initializer is called.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Read an initialized tagged object through the actual Clight once function
and stage the returned word for assignment. Caller entry may allocate fresh
locals. The initial frontier establishes validity for both global blocks, and
the two warm loads are transferred to the caller's memory without assuming
that the cold path or initializer can run in this runtime. -/
theorem OnceStatics.Warm.taggedStatement {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {initial rootMemory memory : Memory.State}
    {statics : OnceStatics} {reserved : Block → Prop} {allocation : BlockAllocation}
    {name : Name} {payload : Nat} {slot cell init temporary : Clight.Ident} {initBlock : Block}
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (warm : statics.Warm program.input reserved allocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (stored : statics.value name = .tagged payload)
    (names : (program.input.definitions.map Prod.fst).Nodup)
    (initialized : Global.initialMemory program.input = some initial)
    (frontier : rootMemory.nextBlock = initial.nextBlock)
    (preserved : rootMemory.PreservesExistingBlocks memory)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1Function ids))) ∈
        program.input.definitions)
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (absent : ∀ id ∈ [ids.once, slot, cell, init], locals id = none) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ continuation, ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller (.sequence .skip (typedOnceReadCall ids
            (OnceHeaderClight.objectPointerType ids) slot cell init temporary))
            continuation locals temps memory)
          traces
          (.executing caller .skip continuation locals
            (temps.set temporary (.long (taggedWord payload))) finalMemory) := by
  obtain ⟨sb, cb, target, slotSymbol, _, cellSymbol, _, state, load, related⟩ := warm _ member
  have valid {id b} (symbol : (Global.ofProgram program.input).findSymbol id = some b) :
      rootMemory.validBlock b := by
    rw [Memory.State.validBlock, frontier]
    exact Global.initialMemory_findSymbol_validBlock names initialized symbol
  have sv := valid slotSymbol
  have cv := valid cellSymbol
  change rootMemory.load (OnceStatics.slotChunk (statics.value name)) sb 0 = some target at load
  change allocation.ValueRelation (statics.value name) target at related
  rw [stored] at load related
  have eq : target = .long (taggedWord payload) := by
    cases related.representation with
    | tagged => rfl
  subst target
  rw [preserved.load sv] at load
  rw [preserved.load cv] at state
  let valueType := OnceHeaderClight.objectPointerType ids
  let resolution := typedOnceResolution (ids := ids) (valueType := valueType)
    (runtime := runtime) memory locals names onceMember (absent _ (by simp))
  have arguments := typedOnceReadArguments_evaluation (ids := ids) (valueType := valueType)
    (program := program) (runtime := runtime) (temps := temps) (memory := memory)
    (absent slot (by simp)) (absent cell (by simp)) (absent init (by simp))
    slotSymbol cellSymbol initSymbol
  obtain ⟨final, frame, callee⟩ := clight1OnceWarm_callReturn (program := program)
    (runtime := runtime) (ids := ids) (slotOffset := Offset.zero) (cellOffset := Offset.zero)
    (initValue := .pointer initBlock Offset.zero) separated stateOffset (preserved.validBlock sv)
    (preserved.validBlock cv) state load (fun _ => rfl)
  refine ⟨final, frame, fun continuation => ?_⟩
  exact ⟨_, ClightSemantics.Steps.sequence_skip_resolved_call_result
    (calledFunction := .internal (OnceHeaderClight.clight1Function ids))
    ⟨resolution.value, rfl, resolution.evaluation temps, arguments, resolution.findFunction, rfl⟩
    (callee caller temporary locals temps continuation)⟩

end CertiLean.CompCert.V318.Concrete.Runtime
