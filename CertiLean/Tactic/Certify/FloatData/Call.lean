/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module


public import CertiLean.Tactic.Certify.FloatData.Boxes
public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Tactic.Certify.Route.Arrays
public import CertiLean.Contract.Exact.Counts

/-!
# Calling `lean_float_array_data`

The external receives one owned scalar array. Its size and every double
must be loadable in the caller memory. The result is allocated before
the decrement of the argument, as in runtime/object.cpp:2779–2790.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatData

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ScalarKind)

/-- Allocate an ordinary object array of fresh boxes, then release the
source array. Each box has the actual double read from memory. -/
def entry : Contract.Entry where
  spec := let obj := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
          ⟨"lean_float_array_data", [obj], obj⟩
  rule ghost args m r out := ∃ p xs made, args = [p] ∧ ScalarKind.float.rep.holds m xs p ∧
    Contract.Returned ghost args (answer xs) m r made ∧ Contract.DecrementWord made p out

variable {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {base : BlockAllocation} [ghost.headed.Route base]
  {ids : ProjectionHeaderClight.Identifiers} {args : List CertiLean.Runtime.Value}
  {s t : CertiLean.Runtime.State} {r : CertiLean.Runtime.Value}

/-- Every related memory admits the call. Every permitted choice of new
blocks extends the input world, including for an empty or shared input. -/
theorem refines (framed : ghost.Framed) (on : need.floats = true) (drops : need.drops = true)
    (step : Step args s t r) :
    EntryRefines (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids
      entry ghost.headed (presentBy [false] args) s t r := by
  obtain ⟨a, o, n, c, bytes, rfl, found, payload, size, rfl, drop⟩ := step
  let xs := ScalarKind.float.elements bytes
  refine .of_part rfl fun reserved w m words relation held valid related => ?_
  change w.ArgumentsRelation [.heap a] words at related
  cases related with
  | cons head rest =>
    cases rest
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
    let word := Value.pointer (w.embedding a) Offset.zero
    have input : ScalarKind.float.rep.holds m xs word := held.2.floatArrays on a o found n c bytes payload
    have law := ForeignCalls.laws (need := need) (code := code) (strings := strings) (base := base) framed
    obtain ⟨⟨v, made, returned⟩, each⟩ := ForeignCalls.eachSteps (x := answer xs) (args := [])
      (words := [word]) law relation held valid (noSharing xs) (fits size)
    have after : ∀ v made, Contract.Returned ghost.headed [word] (answer xs) m v made →
        ∃ out w', Contract.DecrementWord made word out ∧
          StepsTo (WithCounts 0 (RouteTie need code strings ghost.headed base))
            ids reserved w m w' t out ∧ w'.ValueRelation ((answer xs).run [] s).2 v := by
      intro v made result
      obtain ⟨w', steps, pointer⟩ := each v made result
      obtain ⟨out, released, final⟩ :=
        (RouteTie.releasesObjects framed drops).exists_decrementWord steps.relation steps.tied
          (head.transport steps.extension) trivial drop
      exact ⟨out, w', released, steps.trans final, pointer⟩
    obtain ⟨out, _, released, -⟩ := after v made returned
    refine ⟨⟨v, out, ⟨_, xs, made, rfl, input, returned, released⟩, trivial⟩, ?_⟩
    rintro v out ⟨⟨_, ys, made, same, other, result, released⟩, _⟩
    cases same
    obtain rfl := ScalarKind.float.rep.functional _ _ _ _ input other
    obtain ⟨_, w', released', steps, pointer⟩ := after v made result
    obtain rfl := released.functional released'
    exact ⟨w', steps, pointer⟩

/-- A typed call uses the exact C argument list and returns the new array. -/
theorem run {p : CheckedProgram} {rt : Runtime.Interface} (framed : ghost.Framed)
    (on : need.floats = true) (drops : need.drops = true)
    (contracts : ContractLayer.IncludesOf [entry] rt ghost.headed)
    {typed : CertiLean.Runtime.Value → Prop} (step : Step args s t r) (type : typed r) :
    FundefCallRunAt (WithCounts 0 (RouteTie need code strings ghost.headed base)) p rt ids
      entry.fundef [RuntimeHeaderClight.objectPointerType LP64ClightContext.context]
      typed (presentBy [false] args) s t r :=
  (EntryRefines.externalCallRunAt contracts (List.mem_singleton_self _)
    (refines framed on drops step) type).fundefCallRunAt _ _

end CertiLean.CompCert.V318.Concrete.Runtime.FloatData
