/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Byte.WriteClosing
import CertiLean.Tactic.Certify.Route.Tie

/-!
# Byte buffers on the counted route
-/

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ByteWriteOp)

namespace CertiLean.Tactic.Certify.ByteWrite

/-- A represented buffer with its count, capacity and allocated extent supplies the
full tie at its block. This applies to loaded objects, newly reserved buffers and
both old and new destinations of an edit. Persistent buffers still need readable header,
capacity, size and live bytes. They require neither write nor free permission. -/
theorem freshBuffer {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {ghost : MpzGhost} {allocation : BlockAllocation} {m : Memory.State} {block : Block}
    {h : CertiLean.Runtime.Header} {n c : Nat} {xs : List UInt8} {rc : Int32}
    (tag : h.tag = CertiLean.Runtime.SpecialTag.scalarArray.encode)
    (enc : h.references.Encodes rc) (buf : Contract.ByteWrite.Buffer m block c rc)
    (bytes : CertiLean.Source.Claim.byteArrayRep.holds m xs (.pointer block Offset.zero))
    (released : need.drops = true → h.references = .uncounted ∨ h.references.SingleOrStuck) :
    RouteTie.Fresh need code strings ghost allocation ⟨h, .scalarArray 1 n c xs⟩ m block := by
  have nz := encoded_ne_zero enc
  refine {
    released := fun on => ?_
    scalarHeaders := ?_
    others := fun _ _ block => ?_
    byteArrays := fun _ _ _ _ eq => by cases eq; exact bytes
    byteSpace := fun _ _ _ _ eq => by cases eq; exact ⟨buf.tag, buf.capacity, buf.fits⟩
    byteOwner := fun _ counted _ _ _ eq => by
      cases eq
      exact ⟨buf.allocation (nz counted), buf.free (nz counted), buf.write (nz counted)⟩ }
  · rcases released on with zero | stuck | ⟨k, single⟩
    · exact .inl zero
    · exact .inr (.inl stuck)
    · exact .inr (.inr ⟨k, single, .inr (.inr (.inr (.inl
        ⟨rfl, .scalarArray, .inr ⟨rfl, _, _, _, _, rfl⟩⟩)))⟩)
  · rintro _ _ (⟨_, _, _, _, _, eq⟩ | ⟨rfl, _⟩) counted
    · cases eq
    exact buf.special (nz counted)
  · obtain ⟨_, word⟩ := buf.tag
    rw [tag]
    exact .ofHeaderWord block (by decide) word
      (extractBitfield_setHeaderTagOther _ _ _ (by decide))

/-- A newly allocated byte buffer has all the fields needed by the counted route. -/
theorem keepsBuffer {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {ghost : MpzGhost} {base : BlockAllocation} (framed : ghost.Framed) :
    KeepsAllocation EmptyBuffer (WithCounts 0 (RouteTie need code strings ghost base)) := by
  refine ((CountsReady.keepsAllocation 0).and (RouteTie.keepsAllocation framed)).mono ?_
  intro allocation object memory block fresh
  obtain ⟨c, rfl, buf, bytes⟩ := fresh
  exact ⟨⟨⟨1, buf.count, Nat.zero_lt_succ _, rfl⟩, by change 1 + 0 < 2 ^ 31; decide,
    fun _ => (buf.valid (by decide)).1⟩,
    freshBuffer rfl ⟨Nat.zero_lt_succ _, rfl⟩ buf bytes (fun _ => .inr (.inr ⟨1, rfl⟩))⟩

/-- The contracts used by the read and allocation cases. -/
def routeEntries := Contract.byteArrayEmptyEntry :: Contract.byteArrayGetEntry :: ByteArrayCall.entries

/-- Reads use the payload of each defined read. Allocation requires only closure of the
invariant under fresh empty buffers. -/
theorem callsRefineAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsAllocation EmptyBuffer good)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (defined : Externals program)
    (contracts : ContractLayer.IncludesOf routeEntries runtime ghost)
    (available : ∀ (op : ByteWriteOp) id fd,
      LP64ClightContext.context.identifier op.symbol = some id →
      (id, .function fd) ∈ program.input.definitions →
      match op with
      | .read _ | .getBang => ∀ {a s m}, good a s m → ByteArrayCall.PayloadTie ByteArrayCall.ByteArrayHeld a s m
      | .empty => True
      | .push | .copySlice => False)
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {context : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed : ∀ name args s t v, R name args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable ByteWriteOp.table).call Source.Model.enter Source.Model.leave
        name args s t v) :
    TableCallsRefineAt ByteWriteOp.table good program runtime ids P primitives context caller R := by
  refine TableCallsRefineAt.of_runs (T := ByteWriteOp.table) (q := primitives)
    callee (fun op => (entry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => ByteWriteOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .writes callee nodup defined) closed ?_
  intro op id fd eq member _ _ _ _ _ step typed
  have ok := available op id fd eq member
  cases op with
  | read op =>
    exact ByteArrayCall.run (op := op) ok
      (contracts.one _ (.tail _ (.tail _ (ByteArrayCall.entry_mem op)))) step typed
  | getBang => exact getRun ok (contracts.one _ (.tail _ (.head _))) step typed
  | empty =>
    exact (emptyRun keeps (contracts.one _ (.head _)) step typed).fundefCallRunAt _ _
  | push | copySlice => exact False.elim ok

end CertiLean.Tactic.Certify.ByteWrite
