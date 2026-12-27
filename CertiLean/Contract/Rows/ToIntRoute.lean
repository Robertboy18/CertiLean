/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Number
public import CertiLean.Contract.Rows.Int.ArithRoute
public import CertiLean.Contract.Rows.Int64Run
public import CertiLean.Contract.Rows.Nat.External

/-!
# The LP64 route of `Int8.toInt`, …, `Int64.toInt` and `ISize.toInt`

The five signed conversions call `lean_int64_to_int`, whose only external helper is the existing
large signed conversion. Only a word of 64 bits reaches it.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NumberExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Source.Model (NumberOp)
open IntArithRun (lp64Identifiers)
open IntArithBig (CallReturnsInt)

/-- The signed local variable of the conversions. -/
def argument : Clight.Ident :=
  LP64ClightContext.sourceIdentifier IntArithClight.toIntVariableName

/-- The signed conversion of `lean.h` on the words of a kind. -/
def conversion : Source.ScalarKind → IntArithClight.ToInt
  | .uint8 => .narrow .int8
  | .uint16 => .narrow .int16
  | .uint32 => .narrow .int32
  | .uint64 => .int64
  | .usize => .isize

/-- The checked wrapper and the conversion it calls use the same LP64 identifiers. -/
def toIntFunction (kind : Source.ScalarKind) : Clight.Function :=
  (conversion kind).function Contract.NatComparison.objectPointer lp64Identifiers argument

/-- The wrapper calls the shared signed conversion, which either boxes a small
integer or calls the runtime function that allocates a large one. -/
structure ToIntSlice (program : CheckedProgram) (kind : Source.ScalarKind) : Prop where
  convert : CallTarget program (toIntFunction kind) lp64Identifiers.int64ToInt
    (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer lp64Identifiers)
  box : CallTarget program
    (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer lp64Identifiers)
    lp64Identifiers.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
      NatArithRun.lp64InitializationIds)
  big : ExternalTarget program
    (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer lp64Identifiers)
    lp64Identifiers.bigInt64ToInt (Contract.IntArith.family.entry .int64ToInt).external
    [ScalarClight.signedLongType] Contract.NatComparison.objectPointer Clight.defaultCallingConvention

/-- A word of at most 32 bits holds a small integer, so the call returns its scalar object. -/
theorem narrow_callReturn (signed : IntArithClight.Signed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {ghost : MpzGhost}
    (convert : CallTarget program (IntArithClight.clight1IntToIntFunction signed
      Contract.NatComparison.objectPointer lp64Identifiers argument) lp64Identifiers.int64ToInt
      (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer
        lp64Identifiers))
    (box : CallTarget program
      (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer
        lp64Identifiers)
      lp64Identifiers.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
        NatArithRun.lp64InitializationIds))
    (x : signed.Carrier) (memory : Memory.State) :
    CallReturnsInt program runtime ghost (IntArithClight.clight1IntToIntFunction signed
        Contract.NatComparison.objectPointer lp64Identifiers argument)
      [signed.width.value (signed.unsigned x)] memory (signed.toInt x) := by
  have small := IntArith.toInt_small signed x
  obtain ⟨final, kept, run⟩ := (IntArith.computes_intToInt (runtime := runtime)
    (ids := lp64Identifiers) (headerIds := Program.GeneratedMainInlineHeader.identifiers) signed
    NatArithRun.lp64InitializationIds (by decide +kernel) convert box rfl x).callReturn memory
  exact ⟨_, final, kept, Contract.IntArith.intOf_tagged ghost final small,
    fun large => absurd small large, run⟩

/-- Every machine word of every width, including both signed endpoints, has a tagged or
heap result at the same allocation relation as signed arithmetic, at every
invariant of the calls that build a number. -/
theorem toIntRun {program : CheckedProgram} {runtime : Runtime.Interface}
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (invariant : NatExternal.CallInvariant projectionIds ghost entry good)
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {kind : Source.ScalarKind} (slice : ToIntSlice program kind)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (step : (NumberOp.toInt kind).Step arguments state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds
      (toIntFunction kind) resultTyped arguments state finalState result := by
  obtain ⟨w, rfl, built⟩ := step
  refine IntArithRun.clightCallRunAt_ofResult (ghost := ghost) ?_
    (fun _ _ _ _ _ relation holds extension preserved =>
      invariant.keeps relation holds extension preserved)
    (fun _ _ allocates _ _ _ _ _ relation holds extension laterNext preserved reading count
        writable => by
      subst allocates
      exact invariant.grows relation holds extension laterNext preserved reading count writable)
    built typed
  intro reserved allocation memory targets rel holds related
  cases related with
  | cons head tail =>
    cases tail
    have wide {widen : Bool} (convert : CallTarget program
        (IntArithClight.clight1LongToIntFunction widen Contract.NatComparison.objectPointer
          lp64Identifiers argument) lp64Identifiers.int64ToInt
        (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer
          lp64Identifiers)) (x : Int64) :=
      IntArithBig.longToInt_callReturn (ids := lp64Identifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) (arg := argument)
        NatArithRun.lp64InitializationIds (by decide +kernel) convert slice.box rfl slice.big
        contracts route.framed x memory
        fun _ keep => (NatArithRun.mpzTied_reads Contract.IntArith.family rel (invariant.tie holds)
          keep).1
    cases kind <;> cases head.representation
    · exact narrow_callReturn .int8 slice.convert slice.box w.toInt8 memory
    · exact narrow_callReturn .int16 slice.convert slice.box w.toInt16 memory
    · exact narrow_callReturn .int32 slice.convert slice.box w.toInt32 memory
    · exact wide slice.convert w.toInt64
    · exact wide slice.convert w.toInt64

end CertiLean.Tactic.Header.NumberExternal
