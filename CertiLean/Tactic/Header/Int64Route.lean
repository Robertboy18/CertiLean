/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Header.Int64Run
import CertiLean.Tactic.Header.IntArithRoute
import CertiLean.Tactic.Header.NumberTie

/-!
# The LP64 route of `Int64.toInt`

The only external helper is the existing large signed conversion.
-/

namespace CertiLean.Tactic.Header.NumberExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Source.Model (NumberOp)
open IntArithRun (lp64Identifiers)

/-- The signed local variable of `lean_int64_to_int_sint`. -/
def argument : Clight.Ident :=
  LP64ClightContext.sourceIdentifier IntArithClight.toIntVariableName

/-- The checked wrapper and the conversion it calls use the same LP64 identifiers. -/
def int64Function : Clight.Function :=
  IntArithClight.clight1Int64ToIntSintFunction Contract.NatComparison.objectPointer
    lp64Identifiers argument

/-- The wrapper calls the shared signed conversion, which either boxes a small
integer or calls the runtime function that allocates a large one. -/
structure Int64Slice (program : CheckedProgram) : Prop where
  convert : CallTarget program int64Function lp64Identifiers.int64ToInt
    (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer lp64Identifiers)
  box : CallTarget program
    (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer lp64Identifiers)
    lp64Identifiers.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
      NatArithRun.lp64InitializationIds)
  big : ExternalTarget program
    (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer lp64Identifiers)
    lp64Identifiers.bigInt64ToInt (Contract.IntArith.family.entry .int64ToInt).external
    [ScalarClight.signedLongType] Contract.NatComparison.objectPointer Clight.defaultCallingConvention

/-- Every machine word, including both signed endpoints, has a tagged or
heap result at the same allocation relation as signed arithmetic. -/
theorem toIntRun {consumes : Prop} {program : CheckedProgram} {runtime : Runtime.Interface}
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (slice : Int64Slice program)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (step : NumberOp.toInt.Step arguments state finalState result) (typed : resultTyped result) :
    ClightCallRunAt (Tied consumes ghost entry) program runtime projectionIds
      int64Function resultTyped arguments state finalState result := by
  obtain ⟨w, rfl, built⟩ := step
  refine IntArithRun.clightCallRunAt_ofResult (ghost := ghost) ?_
    (fun _ _ _ _ _ relation holds extension preserved =>
      (Tied.keeps consumes route projectionIds).preserve holds relation extension preserved)
    (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading count writable => by
      subst allocates
      exact Tied.grows rfl rfl relation tied extension laterNext preserved reading count writable)
    built typed
  intro reserved allocation memory targets rel tied related
  cases related with
  | cons head tail =>
    cases tail
    cases head.representation
    exact IntArithBig.int64ToIntSint_callReturn (ids := lp64Identifiers)
      (headerIds := Program.GeneratedMainInlineHeader.identifiers) (arg := argument)
      NatArithRun.lp64InitializationIds (by decide +kernel) slice.convert slice.box rfl slice.big
      contracts route.framed w.toInt64 memory
      fun _ keep => (NatArithRun.mpzTied_reads Contract.IntArith.family rel tied.1 keep).1

end CertiLean.Tactic.Header.NumberExternal
