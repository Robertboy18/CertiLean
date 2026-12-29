/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.WarmBinary.Suffix
public import CertiLean.Simulation.Concrete.Body.Once.ReadTagged

/-!
# Running a unary wrapper that reads its second operand from a once cell

`Site.body` is the body of the wrapper. It reads a once cell into the temporary `first`, copies
`first` to the local `saved`, then runs `suffix`, which calls the binary function `callee`. `Ready`
lists the static checks on the program and the function. `Ready.execute` proves that calling the
function on `.long a` with the continuation `.stop` returns `.long c`. It needs memory in which
the once statics are warm and their cell `name` at the site's slot and cell holds the tagged
value `payload`, and in which no block was allocated past the initial memory. It also needs the
definition names to be distinct and `Computes` of `callee` from `.long a` and
`.long (taggedWord payload)` to `.long c`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.WarmBinary
open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The wrapper's entry label and the three global names in its once read. -/
structure Site extends Layout where
  label : Clight.Ident
  slot : Clight.Ident
  cell : Clight.Ident
  init : Clight.Ident

/-- The wrapper body: at label `s.label`, read the once cell (`s.slot`, `s.cell`, initializer
`s.init`) into the temporary `s.first` by `typedOnceReadCall`, copy it to the local `s.saved` with
`save`, then run `suffix`. -/
def Site.body (s : Site) (ids : OnceHeaderClight.Identifiers) (callee : Clight.Function) :=
  Clight.Statement.label s.label (.sequence
    (.sequence (.sequence .skip (typedOnceReadCall ids (OnceHeaderClight.objectPointerType ids)
      s.slot s.cell s.init s.first)) (save s.saved s.first))
    (suffix s.toLayout callee))

/-- Static checks for entering a unary wrapper, reading a global once cell
and invoking the selected binary function. -/
structure Ready (p : CheckedProgram) (fn callee : Clight.Function)
    (s : Site) (ids : OnceHeaderClight.Identifiers) : Prop where
  params : fn.parameters = [(s.arg, ptr)]
  vars : fn.variables = [(s.saved, ptr), (s.result, ptr)]
  ret : fn.returnType = ptr
  body : fn.body = s.body ids callee
  unique : ((fn.parameters ++ fn.variables).map Prod.fst).Nodup
  absent : ∀ id ∈ [ids.once, s.slot, s.cell, s.init],
    id ∉ (fn.parameters ++ fn.variables).map Prod.fst
  target : CallTarget p fn s.callee callee
  types : callee.parameters.map Prod.snd = [ptr, ptr]
  separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup
  offset : FieldLayout.structFieldOffset p.composites ids.cell.composite ids.cell.state =
    some (Offset.zero, .full)
  once : (ids.once, .function (.internal (OnceHeaderClight.clight1Function ids))) ∈ p.input.definitions
  symbol : ((Global.ofProgram p.input).findSymbol s.init).isSome = true

/-- Allocate the frame and execute the actual once read. The initial memory
may have been extended to represent an arbitrary caller-supplied operand. -/
theorem Ready.enter {p : CheckedProgram} {fn callee : Clight.Function}
    {s : Site} {ids : OnceHeaderClight.Identifiers} (ready : Ready p fn callee s ids)
    {r : Runtime.Interface} {initial memory start : Memory.State}
    {statics : OnceStatics} {reserved : Block → Prop} {allocation : BlockAllocation}
    {name : Lean.Name} {payload : Nat} {a : Value}
    (warm : statics.Warm p.input reserved allocation memory)
    (member : (name, s.slot, s.cell) ∈ statics.cells)
    (stored : statics.value name = .tagged payload)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (initialized : Global.initialMemory p.input = some initial)
    (frontier : memory.nextBlock = initial.nextBlock)
    (loaded : memory.PreservesExistingBlocks start)
    (cast : CastedValue (clightModel p r) ptr a) :
    ∃ locals temps entered after,
      FunctionEntry1 (clightModel p r) (allocator p r) fn [a] start locals temps entered ∧
      FrameMemory p r locals start after (declaredParameterValue? fn.parameters [a]) ∧
      ∀ k, ∃ traces, Steps (clightModel p r) (Clight1FunctionEntry p r)
        (.executing fn (.sequence .skip (typedOnceReadCall ids
          (OnceHeaderClight.objectPointerType ids) s.slot s.cell s.init s.first))
          k locals temps entered) traces
        (.executing fn .skip k locals (temps.set s.first (.long (taggedWord payload))) after) := by
  have byValue : ∀ x ∈ fn.parameters, ByValueType x.2 := by
    rw [ready.params]
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact .pointer _ _
  have casted : ParametersCasted (clightModel p r) fn.parameters [a] := by
    rw [ready.params]
    exact ⟨cast, trivial⟩
  obtain ⟨locals, temps, entered, entry⟩ := functionEntry_nonempty p r fn [a] start
    ready.unique byValue (by rw [ready.params]; rfl)
  have frame := FrameMemory.ofFunctionEntry entry byValue casted member_of_declaredParameterValue?
  obtain ⟨block, symbol⟩ := Option.isSome_iff_exists.mp ready.symbol
  obtain ⟨after, kept, read⟩ := warm.taggedStatement (runtime := r) (caller := fn)
    (temporary := s.first) (temps := temps) (locals := locals) member stored names initialized
    frontier (loaded.trans frame.preserves) ready.separated ready.offset ready.once symbol
    (fun id h => FunctionEntry1.localAbsent entry (ready.absent id h))
  exact ⟨_, _, _, _, entry, frame.preserved kept, read⟩

/-- Enter the actual function, read the already initialized constant, then run
the two assignments and the arithmetic call in the same caller frame. -/
theorem Ready.execute {p : CheckedProgram} {fn callee : Clight.Function}
    {s : Site} {ids : OnceHeaderClight.Identifiers} (ready : Ready p fn callee s ids)
    {r : Runtime.Interface} {initial memory : Memory.State}
    {statics : OnceStatics} {reserved : Block → Prop} {allocation : BlockAllocation}
    {name : Lean.Name} {payload : Nat} {a c : UInt64}
    (warm : statics.Warm p.input reserved allocation memory)
    (member : (name, s.slot, s.cell) ∈ statics.cells)
    (stored : statics.value name = .tagged payload)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (initialized : Global.initialMemory p.input = some initial)
    (frontier : memory.nextBlock = initial.nextBlock)
    (compute : Computes p r callee [.long a, .long (taggedWord payload)] (.long c)) :
    ∃ t m, Steps (clightModel p r) (Clight1FunctionEntry p r)
      (.calling (.internal fn) [.long a] .stop memory) t (.returning (.long c) .stop m) := by
  obtain ⟨locals, temps, entered, after, entry, frame, read⟩ :=
    ready.enter (r := r) (a := .long a) warm member stored names initialized frontier
      (.refl _) (fun _ => rfl)
  have sep : s.arg ≠ s.saved := by
    have h := ready.unique
    simp [ready.params, ready.vars] at h
    exact h.1.1
  obtain ⟨final, _, finish⟩ := (suffix_returns s.toLayout ready.params ready.vars ready.ret
    sep ready.target ready.types _ _ _ compute temps).steps entry frame
  obtain ⟨_, rest⟩ := finish .stop
  obtain ⟨_, first⟩ := read (pendingContinuation [save s.saved s.first, suffix s.toLayout callee] .stop)
  have bodyRun : ∃ t, Steps (clightModel p r) (Clight1FunctionEntry p r)
      (.executing fn fn.body .stop locals temps entered) t (.returning (.long c) .stop final) := by
    rw [ready.body]
    exact ⟨_, .cons .label (.cons .sequence (.cons .sequence (first.trans rest)))⟩
  obtain ⟨_, bodySteps⟩ := bodyRun
  exact ⟨_, final, Steps.internal_function _ _ _ _ _ _ _ _ _ entry bodySteps⟩

end CertiLean.Tactic.Header.WarmBinary
