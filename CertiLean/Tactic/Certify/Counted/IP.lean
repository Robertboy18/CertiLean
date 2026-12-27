/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Tactic.Certify.IP.Closing

/-! # Counted calls of the IPv4 and IPv6 conversions

A conversion reads its argument and returns the object of `Contract.IP.answer`. Every outcome that the contract
admits refines the source step (`ForeignCalls.eachOf`), so the runtime chooses the blocks and the buffers.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.CountedIP

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (IP IPOp)
open CertiLean.Source.Claim (stringObjectRep)
open CertiLean.Tactic.Certify.ArrayCall (ArrayBlock ArrayTieAt)

/-- The parsers in Lean 4.37.0, src/runtime/uv/net_addr.cpp:165-210, read the bytes of
a string independently of the compacted size in its header. Rendering reads the address slots. -/
def Input : (op : IPOp) → op.Input → Memory.State → Value → Prop
  | .parse _, text, m, v => stringObjectRep.holds m text v
  | .render p, a, m, v => Contract.IP.Holds (.render p) a m v

/-- The same ABI and output as the standalone contract, with compacted strings allowed
as parser inputs (Lean 4.37.0, src/runtime/uv/net_addr.cpp:165-210). -/
def entry (op : IPOp) : Contract.Entry where
  spec := (Contract.IP.entry op).spec
  rule ghost args m v out := ∃ arg x, args = [arg] ∧ Input op x m arg ∧
    op.Fits x ∧ Contract.Returned ghost args (Contract.IP.answer op x) m v out

/-- The input decoder also reads compacted strings. -/
theorem Input.read {op : IPOp} {x : op.Input} {m : Memory.State} {v : Value}
    (held : Input op x m v) : Contract.IP.input op m v = some x := by
  cases op with
  | render => exact Contract.IP.input_eq held
  | parse =>
    obtain ⟨_, rfl, _⟩ := show stringObjectRep.holds m x v from held
    exact Contract.stringTextModel_of_holds held

/-- An argument fixes the input that it represents. -/
theorem Input.unique {op : IPOp} {x y : op.Input} {m : Memory.State} {v : Value} (first : Input op x m v)
    (second : Input op y m v) : x = y :=
  Option.some.inj (first.read.symm.trans second.read)

/-- The deterministic layout also realizes the counted entry, including compacted inputs. -/
theorem model_eq {op : IPOp} {args : List Value} {m out : Memory.State} {v : Value}
    (call : ∃ arg x, args = [arg] ∧ Input op x m arg ∧ op.Fits x ∧
      Contract.IP.output op x m = some (v, out)) :
    Contract.IP.model op m args = some (v, out) ∧ ∀ ghost, (entry op).rule ghost args m v out := by
  obtain ⟨arg, x, rfl, held, fits, eq⟩ := call
  exact ⟨by simp [Contract.IP.model, held.read, eq], fun ghost =>
    ⟨arg, x, rfl, held, fits, Contract.IP.output_returned ghost _ fits eq⟩⟩

def entries := IPOp.all.map entry

variable {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {ghost : MpzGhost}

/-- Reading an address requires only the size and the related slots. -/
theorem input {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    (arrays : @ArrayTieAt .constant (fun _ => .uncounted) w s m)
    (op : IPOp) (strings : (match op with | .parse _ => True | _ => False) →
      @StringCall.StringTie .constant w s m)
    {a o} (found : s.heap a = some o) {x : op.Input} (read : op.Reads x o.payload) :
    Input op x m (.pointer (w.embedding a) Offset.zero) := by
  cases op with
  | parse p =>
    obtain ⟨_, _, _, payload⟩ := read
    obtain ⟨text, eq, held⟩ := strings trivial _ _ _ _ _ _ found payload
    cases CertiLean.Runtime.stringRuntimeBytes_inj.mp eq
    exact held
  | render p =>
    obtain ⟨_, payload⟩ := read
    obtain ⟨vs, ⟨fields, len, values, -⟩, rel⟩ := arrays _ _ _ _ _ found payload
    have eq : vs = Contract.IP.tags (p.words x) := by
      refine List.ext_getElem (by simp [Contract.IP.tags, len]) fun i hv hi => ?_
      have r := rel i (by simpa [Contract.IP.tags] using hi) hv
      simp only [List.getElem_map] at r
      simpa only [Contract.IP.tags, List.getElem_map] using r.bound_of_tagged.2
    exact ⟨_, rfl, fields.2.1, eq ▸ values⟩

/-- Every IP operation defined by `unit`, whose definitions pass the check, refines in every program at
any tie that accepts the new objects and has read access to the borrowed input. -/
theorem callsRefineAt {unit program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (insert : KeepsInsert fresh good) (jump : KeepsJumpUp good)
    (accepts : ∀ op x, ForeignCalls.Accepts ghost fresh (Contract.IP.answer op x))
    (nodup : (unit.input.definitions.map Prod.fst).Nodup) (externals : IPCall.Externals unit)
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (held : ∀ (op : IPOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ unit.input.definitions →
            ∀ {w s m}, good w s m → ∀ {a o}, s.heap a = some o →
              ∀ {x : op.Input}, op.Reads x o.payload → Input op x m (.pointer (w.embedding a) Offset.zero))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable IPOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt IPOp.table (WithCounts 0 good) program runtime ids P primitives
      directContext caller R (definitions := unit.input.definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) IPCall.callee
    (fun op => (entry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => IPOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .ip IPCall.callee nodup externals) closed ?_
  intro op identifier fundef named member _ values s t r step typed
  have refines : EntryRefines (WithCounts 0 good) ids (entry op) ghost values s t r := by
    obtain ⟨a, o, x, rfl, found, read, fit, eq⟩ := step
    refine .of_part rfl fun reserved w m words rel tie live related => ?_
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      have input := held op _ _ named member tie.2 found read
      have ⟨⟨v, out, returned⟩, each⟩ := ForeignCalls.eachOf (x := Contract.IP.answer op x) (args := [])
        (words := [.pointer (w.embedding a) Offset.zero]) insert jump rel tie live (Contract.IP.answer_kept op x)
        (Contract.IP.answer_fits fit) (accepts op x) (Contract.IP.exists_answer ghost m _ fit)
      rw [Contract.IP.answer_run, eq] at each
      refine ⟨⟨v, out, ⟨_, x, rfl, input, fit, returned⟩, trivial⟩, ?_⟩
      rintro v out ⟨⟨_, y, same, other, -, returned⟩, -⟩
      cases same
      obtain rfl := input.unique other
      exact each v out returned
  have idArgs : presentBy (IPOp.table.dropped op) values = values := by cases values <;> rfl
  rw [idArgs]
  have mem : entry op ∈ entries := List.mem_map_of_mem (IPOp.mem_all op)
  exact (refines.externalCallRunAt available mem typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.CountedIP
