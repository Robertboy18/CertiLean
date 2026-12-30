/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Scheduled
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Data
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Arrays

/-!
# Ordinary checked table operations through the strengthened tie
-/
@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (CallFamily ForeignAnswers ForeignOp RuntimeTable)
open CertiLean.Tactic.Certify

variable {gives : ForeignAnswers} {need : RouteConfig} {program : CheckedProgram}
  {runtime : Runtime.Interface} {ghost : MpzGhost} {initial : BlockAllocation}
  {code : Name → Value} {strings : Prop}
  {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- Operations whose C declarations are outside this strengthened route.
The generator checks their absence, including unused C declarations. -/
def omitted : List RuntimeTable :=
  [.floats, .ip, .scalars, .names, .stringTests, .arrayMarks,
    .allocations, .owners, .promises]

/-- Resolve every spelling using that operation's actual table. -/
def unusedSymbols (omitted : List RuntimeTable) : List String :=
  omitted.flatMap fun kind => kind.all.map (CallFamily.fixed kind).symbol

/-- A checked absence in the program rules out the corresponding call
in each contained C unit. -/
theorem absent {omitted : List RuntimeTable} (unused : definesAny (unusedSymbols omitted) program = false)
    (kind : RuntimeTable) (other : kind ∈ omitted)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} :
    RouteTable.CallsAt (.fixed kind) need program runtime ghost gives good strings := by
  intro unit active ids P primitives ctx caller R closed
  refine TableCallsRefineAt.of_undefined ?_
  intro op id fd named member
  have listed : (CallFamily.fixed kind).symbol op ∈ unusedSymbols omitted :=
    List.mem_flatMap.mpr ⟨kind, other, List.mem_map_of_mem (kind.mem_all op)⟩
  exact not_mem_of_definesAny unused listed named
    (active.contains.mem member (.table ((CallFamily.fixed kind).symbol_mem_tableSymbols op) named))

/-- A returning panic increases the count of its default argument and
releases the message under the same invariant as the caller. -/
theorem panics (facts : Preserved held) (framed : ghost.Framed) :
    RouteTable.CallsAt (.fixed .panics) need program runtime ghost.headed gives
      (Tie held need code strings ghost.headed initial) strings := by
  intro unit active ids P primitives ctx caller R closed
  cases on : need.drops && need.arrays with
  | false =>
    exact .of_undefined fun op id fd named member =>
      Bool.false_ne_true (on.symm.trans (active.enabled op id fd named member))
  | true =>
    obtain ⟨drops, arrays⟩ := Bool.and_eq_true_iff.mp on
    exact PanicCall.callsRefineAt (reading := _) active.nodup active.defined active.contracts
      (by intro ids; exact (facts.step (ids := ids) framed.headed).increment (ids := ids))
      (facts.releases framed drops)
      (fun op id fd named member _ _ _ h =>
        ((h.1.reads arrays).2 (active.used op rfl id fd named member)).1) closed

/-- Hashing a string and comparing two names leave the preserved blocks
unchanged. The comparison also needs the scalar fields and the numbers
at the addresses supplied by the caller. -/
theorem nameReads :
    RouteTable.CallsAt (.fixed .names) need program runtime ghost gives
      (Tie held need code strings ghost initial) strings := by
  intro unit active ids P primitives ctx caller R closed
  refine NameCall.callsRefineAt (reading := .constant) active.nodup active.defined
    active.contracts ?_ closed
  intro op id fd named member _ _ _ tie
  have reads := active.used op rfl id fd named member
  have enabled := active.enabled op id fd named member
  have placed := tie.2.1
  cases op with
  | beq =>
    obtain ⟨arrays, scalars⟩ := Bool.and_eq_true_iff.mp enabled
    exact ⟨((placed.reads arrays).2 reads).1, fun _ => ⟨placed.scalarHeap scalars, placed.mpz.2⟩⟩
  | hash => exact ⟨((placed.reads enabled).2 reads).1, nofun⟩

/-- The active declaration of each string comparison or position test
provides access to the string bytes under the same tie as the caller. -/
theorem stringTests :
    RouteTable.CallsAt (.fixed .stringTests) need program runtime ghost gives
      (Tie held need code strings ghost initial) strings := by
  intro unit active ids P primitives ctx caller R closed
  letI : ObjectReading := .constant
  refine StringTests.callsRefineAt active.contracts ?_ closed
  intro op id fd named member
  have reads := active.used op rfl id fd named member
  have enabled := active.enabled op id fd named member
  exact ⟨EndToEnd.tableDefines .stringTests StringTests.callee active.nodup active.defined
    op id fd named member, fun tie => ((tie.2.1.reads enabled).2 reads).1⟩

/-- Mark propagation reads two arrays at the caller's ordinary
clear layout, including the case when both addresses coincide.
The declaration check still rules out a write to the mark byte. -/
theorem propagation :
    RouteTable.CallsAt (.fixed .arrayMarks) need program runtime ghost gives
      (Tie held need code strings ghost initial) strings := by
  intro unit active ids P primitives ctx caller R closed
  refine RouteTable.propagationCalls (strings := strings)
    active.nodup active.defined active.contracts ?_ ?_ closed
  · intro id fd named member
    exact Bool.false_ne_true (active.enabled Source.Model.ArrayHeaderOp.linear id fd named member)
  · intro id fd named member w s m tie
    exact tie.2.1.reads (active.enabled Source.Model.ArrayHeaderOp.propagate id fd named member)

/-- Fresh arrays have an initial counted reference. Build strings enter
through the usual text-block insertion rule. Both operations leave the
caller facts at each earlier persistent block intact. -/
theorem allocations (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial] :
    RouteTable.CallsAt (.fixed .allocations) need program runtime ghost.headed gives
      (Tie held need code strings ghost.headed initial) strings := by
  intro unit active ids P primitives ctx caller R closed
  have law := facts.toOnPersistent.laws
    (ForeignCalls.laws (need := need) (code := code) (strings := strings)
      (base := initial) framed)
  have keeps : KeepsAllocation AllocationCall.EmptyArray
      (WithCounts 0 (Tie held need code strings ghost.headed initial)) := by
    intro ids reserved a later s t m out obj rel insertion ext le same fresh tied
    have placed := AllocationCall.keepsEmpty framed.headed rel insertion ext le same fresh
      ⟨tied.1, tied.2.1⟩
    refine ⟨placed.1, placed.2, AtBlocks.keepsAllocation facts.fact.transport
      rel insertion ext le same ?_ tied.2.2⟩
    obtain ⟨_, rfl, _⟩ := fresh
    exact facts.counted nofun
  exact RouteTable.allocationCalls active.nodup active.defined active.contracts
    (fun step => AllocationCall.refinesWith law keeps step) closed

/-- These families still lack an operation proof under the extra
block invariant. The declaration check must exclude them. -/
def remaining : List RuntimeTable :=
  [.floats, .ip, .scalars, .owners, .promises]

/-- The same body invariant is available at every declared ordinary table
call, including operations in helpers and all interleaved foreign calls. -/
theorem extendedTables (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) {skip : List RuntimeTable}
    (contains : ∀ k ∈ remaining, k ∈ skip)
    (unused : definesAny (unusedSymbols skip) program = false)
    (kind : CallFamily) :
    RouteTable.CallsAt kind need program runtime ghost.headed gives
      (Tie held need code strings ghost.headed initial) strings := by
  cases kind with
  | foreign op => exact facts.foreign framed on op
  | fixed kind =>
    cases kind with
    | bytes => exact bytes
    | writes => exact facts.writes framed.headed
    | numbers => exact facts.numbers framed
    | refs => exact facts.refs framed on
    | waits => exact facts.waits framed on
    | stringWrites => exact facts.stringWrites framed.headed
    | freshBytes => exact facts.conversions framed (RouteNeeds.survives_iff.mp on).1
    | names => exact nameReads
    | stringTests => exact stringTests
    | arrayMarks => exact propagation
    | allocations => exact facts.allocations framed
    | panics => exact facts.panics framed
    | _ => exact absent unused _ (contains _ (by decide +kernel))

/-- The earlier declaration check also suffices for the extended table proof. -/
theorem tables (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) {skip : List RuntimeTable}
    (contains : ∀ k ∈ omitted, k ∈ skip)
    (unused : definesAny (unusedSymbols skip) program = false)
    (kind : CallFamily) :
    RouteTable.CallsAt kind need program runtime ghost.headed gives
      (Tie held need code strings ghost.headed initial) strings := by
  refine facts.extendedTables framed on ?_ unused kind
  intro k hk
  apply contains
  cases k <;> simp [remaining, omitted] at hk ⊢

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved
