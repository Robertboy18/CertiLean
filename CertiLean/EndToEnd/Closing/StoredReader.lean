/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Published
public import CertiLean.Simulation.Concrete.Body.Once.Cold

/-! # Nullary getters of a once cell

`readsStored name` recognizes a body that applies `name` to no arguments and returns the result,
possibly after persistent increments of it (`returnsStored`). `readsStored.exec` shows that such a
body runs in the source with warm cells and returns the stored value when `name` is one of the
cells and that value is persistent, and that leaving the call restores the caller's state.
`OnceRunsAt.getter` combines this with `OnceRunsAt` for a function without parameters: the getter
returns the stored value for every Clight caller.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- A returned cell value may pass through any number of persistent
increments. These annotations leave both the heap and the local unchanged. -/
def returnsStored (x : FVarId) : Code .impure → Bool
  | .return y => x == y
  | .inc y _ _ true k => x == y && returnsStored x k
  | _ => false

/-- Recognize a nullary application of the specified cell followed by a
direct return. No assumption on the value of the cell is needed. -/
def readsStored (name : Name) : Code .impure → Bool
  | .let d k =>
    match d.value with
    | .fap n args => name == n && args.isEmpty && returnsStored d.fvarId k
    | _ => false
  | _ => false

/-- The suffix returns the same local at the original state. -/
theorem returnsStored.exec {p : CertiLean.Runtime.Primitives} {x : FVarId}
    {s : CertiLean.Runtime.State} {v : SourceValue}
    (read : s.read x = some v) (code : Code .impure) (ok : returnsStored x code = true) :
    Exec (CertiLean.Runtime.model p) .empty s code (.returned v s) := by
  match code with
  | .return y =>
    simp only [returnsStored, beq_iff_eq] at ok
    subst y
    exact .return read
  | .inc y n check true k =>
    simp only [returnsStored, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rest⟩ := ok
    exact .increment read (CertiLean.Runtime.Increment.persistent _ _ _ _) (exec read k rest)
  | .inc _ _ _ false _ => simp [returnsStored] at ok
  | .let .. | .jp .. | .jmp .. | .cases .. | .unreach .. | .oset .. | .uset .. |
    .sset .. | .setTag .. | .dec .. | .del .. => simp [returnsStored] at ok

/-- A reader runs to completion in the source semantics as soon as the
specified object has been marked. The final frame differs by just one local. -/
theorem readsStored.exec {name : Name} {statics : OnceStatics}
    {decl : Decl .impure} {state : CertiLean.Runtime.State}
    {code : Code .impure} {slot cell : Clight.Ident}
    (member : (name, slot, cell) ∈ statics.cells)
    (persistent : state.Persistent (statics.value name))
    (ok : readsStored name code = true) :
    ∃ last, Exec (CertiLean.Runtime.model
      ((Source.Model.prims.withWarmCells statics.stored).closeCalls [decl]))
      .empty (Source.Model.enter state) code (.returned (statics.value name) last) ∧
      Source.Model.leave state last = state := by
  cases code <;> try simp [readsStored] at ok
  case «let» d k =>
    split at ok <;> try contradiction
    rename_i n args eq
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at ok
    obtain ⟨⟨rfl, rfl⟩, suffix⟩ := ok
    let s := Source.Model.enter state
    let v := statics.value name
    refine ⟨s.write d.fvarId v, .letStep (state' := s) (value := v) ?_ ?_, rfl⟩
    · rw [eq]
      refine .fullApply (values := []) .nil ?_
      apply Source.closedCall_prim
      have stored := OnceStatics.stored_of_mem member
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored stored]
      exact .read stored persistent
    · exact returnsStored.exec (s := s.write d.fvarId v) (v := v) (x := d.fvarId)
        (by simp [CertiLean.Runtime.State.read_write]) _ suffix

/-- A checked nullary getter returns the stored value for every Clight caller.
The source execution, argument binding and ABI casts are all supplied here. -/
theorem OnceRunsAt.getter {program : CheckedProgram} {statics : OnceStatics}
    {fn : Clight.Function} {decl : Decl .impure} {code : Code .impure}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {name : Name} {slot cell : Clight.Ident}
    (run : OnceRunsAt program statics fn decl code reserved allocation state memory)
    (member : (name, slot, cell) ∈ statics.cells)
    (persistent : state.Persistent (statics.value name))
    (args : decl.params.toList = []) (params : fn.parameters = [])
    (ok : readsStored name code = true) :
    ∀ caller locals temps k dst,
      ClightCallReturns program (dispatcher program) dispatcherIds reserved reserved fn []
        caller locals temps k dst memory allocation (GeneratedValueType · decl.type)
        state (statics.value name) := by
  obtain ⟨last, exec, leave⟩ := readsStored.exec (decl := decl) member persistent ok
  intro caller locals temps k dst
  have result := run [] (Source.Model.enter state) _ last (by rw [args]; exact .nil)
    (by rw [args]; rfl) exec [] caller locals temps k dst .nil (by rw [params]; exact .nil)
  rwa [leave] at result

end CertiLean.EndToEnd
