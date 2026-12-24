/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.Ref
import CertiLean.Tactic.Certify.Array.WriteCall
import CertiLean.Tactic.Certify.ReadyReleases
import CertiLean.Simulation.Concrete.Call.TableCalls
import CertiLean.Simulation.Concrete.Body.RefCheck

/-! # Cell allocation and reference reads at a counted tie -/

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (CellKind RefOp)

namespace CertiLean.Tactic.Certify.RefCall

open Contract.RefCell

def entries := RefOp.all.map entry

def callee (op : RefOp) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef LP64ClightContext.context (entry op).spec

def Externals (program : CheckedProgram) : Prop :=
  ∀ op : RefOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- Releasing tasks needs a task case in the release loop. Reading a reference uses
the container invariant of the release loop. -/
def has (need : RouteConfig) : RefOp → Bool
  | .make .finished => !need.drops
  | .make _ => true
  | .get => need.drops

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- The facts about the tie needed by one operation. -/
def Supports (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : RefOp → Prop
  | .make k => ∀ {a : BlockAllocation} {m out v word}, v.IsObject → a.ValueRelation v word →
      Made k word m out → fresh a (k.object v) out m.nextBlock
  | .get => ∀ {a s m}, good a s m → ContainersHeld a s m

/-- The release tie already relates the two nullable words of a thunk and
the non-null word of a reference. -/
theorem supports {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {base : BlockAllocation} {op : RefOp} (on : has need op = true) :
    Supports (fun a o m p => RouteTie.Fresh need code strings ghost a o m p true)
      (RouteTie need code strings ghost base) op := by
  cases op with
  | get => exact fun held => (held.released on).2
  | make k =>
    intro a m out v word hv rel made
    have valid := k.valid hv
    cases k with
    | delayed =>
      exact .cell valid rfl (children := [v]) rfl
        ⟨made.held, made.value, word, rel, made.tail (by decide)⟩
    | forced =>
      exact .cell valid rfl (children := [v]) rfl
        ⟨made.held, ⟨word, rel, made.value⟩, made.tail (by decide)⟩
    | ref => exact .cell valid rfl (children := [v]) rfl ⟨made.held, word, rel, made.value⟩
    | finished =>
      exact {
        released := fun drops => by simp [has, drops] at on
        others := fun _ _ inside => ⟨inside, by change 252 < UInt32.size; decide, made.held.tagRead⟩ }

theorem present {k : CellKind} {vs v} (args : RefOp.Args k vs v) :
    presentBy (RefOp.dropped (.make k)) vs = [v] := by
  cases k <;> simp only [RefOp.Args] at args
  all_goals first | obtain ⟨_, _, _, rfl⟩ := args; rfl | obtain ⟨_, rfl⟩ := args; rfl

/-- The rule refines the step at every tie that survives allocation and increment
and supports this operation. -/
theorem refines {op : RefOp} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (alloc : KeepsAllocation fresh good) (inc : KeepsIncrementZero good)
    (laws : Supports fresh good op) (step : op.Step arguments state later result) :
    RuleRefines (WithCounts 0 good) ids ((entry op).rule ghost) (presentBy op.dropped arguments)
      state later result := by
  intro _ allocation memory words relation tied reserved related
  cases op with
  | make k =>
    obtain ⟨v, args, hv, eq⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [present args] at related
    rcases related with _ | ⟨value, _ | _⟩
    obtain ⟨out, made⟩ := make_exists k memory
      (EmbeddedValueRelation.canonicalFor_objectPointer value hv _ _)
    obtain ⟨steps, pointer⟩ := StepsTo.allocate ((CountsReady.keepsAllocation 0).and alloc)
      relation tied reserved (k.valid hv) (by cases k <;> nofun) made.allocated
      ⟨.one rfl made.count made.writable,
        laws hv (value.transport (BlockAllocation.extend_extends allocation)) made⟩
    exact ⟨_, _, out, made.call, steps, pointer⟩
  | get =>
    obtain ⟨_, _, _, p, o, n, rfl, found, single, payload, taken⟩ := step
    rcases related with _ | ⟨ptr, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
    have held := laws tied.2 p o found ⟨n, single⟩
    rw [payload] at held
    obtain ⟨word, val, load⟩ := held.2
    obtain ⟨⟨rc, count, enc⟩, -, -⟩ := tied.1 _ _ found
    rw [single] at enc
    obtain ⟨pos, eq⟩ := enc
    obtain ⟨out, steps, incremented⟩ := StepsTo.exists_increment inc relation tied val taken
    exact ⟨word, _, out, ⟨_, rc, rfl, count, by omega, held.1.tagRead, load,
      incremented.runs⟩, steps, val⟩

/-- All calls of the table refine under the laws for the operations defined by the program. -/
theorem callsRefineAt {program : CheckedProgram}
    {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (defines : ∀ (op : RefOp) (id : Clight.Ident) (f : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some id →
      (id, .function f) ∈ program.input.definitions → f = callee op)
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (alloc : KeepsAllocation fresh good) (inc : KeepsIncrementZero good)
    (laws : ∀ (op : RefOp) (id : Clight.Ident) (f : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some id →
      (id, .function f) ∈ program.input.definitions → Supports fresh good op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable RefOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt RefOp.table (WithCounts 0 good) program runtime ids P primitives
      directContext caller R := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun op _ _ _ _ step => RefOp.Step.reads (op := op) step)
    (fun _ _ _ _ _ => id) defines closed ?_
  intro op identifier fundef named member _ _ _ _ _ step typed
  exact ((refines alloc inc (laws op _ _ named member) step).externalCallRunAt available
    (List.mem_map_of_mem (RefOp.mem_all op)) typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.RefCall
