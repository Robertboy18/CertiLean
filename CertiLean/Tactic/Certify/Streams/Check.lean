/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Let
public import CertiLean.Contract.Counted.TableProfile

/-!
# A counted body containing stream reads

Only the selected declarations must be present. The existing counted route
checks complete ordinary suffixes, including calls to methods obtained from
the stream. Their execution uses the frame's closure-application proof.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean

variable {roots : StreamChannel → SourceAddress} {slots : StreamChannel → Block}
  {initial : BlockAllocation} {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {runtime : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {gives : Source.Model.ForeignAnswers}
  {callee : JoinedCallee program runtime} {used : StreamChannel → Bool}

/-- A file can have only a subset of the three extern declarations. -/
def bindings (slots : StreamChannel → Block) (used : StreamChannel → Bool) :
    CheckedTable.Bindings StreamChannel where
  fundef ch := if used ch then some (entry slots ch).fundef else none
  resultScalar _ := none

/-- Check actual file membership at exactly the enabled getter symbols. -/
def Linked (program : CheckedProgram) (slots : StreamChannel → Block)
    (used : StreamChannel → Bool) : Prop :=
  ∀ ch, used ch = true →
    (LP64ClightContext.sourceIdentifier ch.symbol, .function (entry slots ch).fundef) ∈
      program.input.definitions

/-- A successful lookup selects an enabled declaration, with its actual
prototype. -/
theorem lookup {ch : StreamChannel} {fn : Clight.Fundef}
    (found : (bindings slots used).fundef ch = some fn) :
    used ch = true ∧ fn = (entry slots ch).fundef := by
  cases on : used ch with
  | false => simp [bindings, on] at found
  | true => exact ⟨rfl, (Option.some.inj (by simpa [bindings, on] using found)).symm⟩

/-- Every selected getter can occupy a checked standard extern site wherever
the caller supplies the counted route tie. -/
theorem bindings_refine (framed : ghost.Framed) (placed : Placed roots slots initial)
    (contracts : ContractLayer.IncludesOf (entries slots) runtime ghost)
    (absent : ∀ (ch : StreamChannel) args s t v, ¬ primitives.call ch.name args s t v)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (linked : Linked program slots used) :
    CheckedTable.Refines (bindings slots used) (StreamChannel.table roots) program runtime ids P
      primitives gives callee (RouteTie need codes strings ghost initial) (declarations slots) where
  nodup := nodup
  member := by
    intro ch fn found
    obtain ⟨on, rfl⟩ := lookup found
    exact linked ch on
  listed := by
    intro ch fn found
    obtain ⟨_, rfl⟩ := lookup found
    exact declared slots ch
  typed := by
    rintro ch type typed _ _ _ _ ⟨_, _, rfl, _⟩
    exact .heap _ _ typed
  absent := fun ch _ _ _ _ call =>
    absent ch _ _ _ _
      (CertiLean.Runtime.Primitives.call_of_notMem_tableNames (outside ch).2 call)
  calls := fun _ closed => calls framed placed contracts closed

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
