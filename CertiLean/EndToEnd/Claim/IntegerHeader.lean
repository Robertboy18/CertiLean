/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Header
public import CertiLean.Contract.Rows.Int.ArithSmall

/-!
# Total correctness of the integer headers

Lean integers use a signed payload on the scalar path. An operation may
cross the boundary in either direction. Each theorem covers the complete
domain of its Lean operation, including division by zero.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.Tactic.Header.IntArithRun
open CertiLean.EmitC.IntArithClight (Kind Division)
open Numbers

/-- All ordered pairs of signed integers, represented as scalars or as MPZ objects. -/
def Code.ComputesInt (c : Code) (f : Int → Int → Int) : Prop :=
  c.ComputesNumbers int (fun pair : Int × Int => [pair.1, pair.2])
    (output int MpzGhost.ofExtent) (fun pair => f pair.1 pair.2)

/-- Unary arithmetic has exactly one input and the same representation as the result. -/
def Code.ComputesUnaryInt (c : Code) (f : Int → Int) : Prop :=
  c.ComputesNumbers int (fun a => [a]) (output int MpzGhost.ofExtent) f

namespace IntArith

/-- Signed arithmetic accesses fields only through the supplied contracts. -/
theorem within (k : Kind) : (code k).In (code k).standalone where
  nodup := by rcases k with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel
  defines := fun _ h => h
  offsets := by simp [code]
  sizes := by simp [code]

/-- Every direct call resolves inside the generated header unit. -/
theorem checked (k : Kind) : (code k).checked = true := by
  rcases k with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel

variable {p : CheckedProgram} {g : MpzGhost} {m : Memory.State} {xs : List Value}

/-- The runtime supplies every signed big-number helper. -/
theorem contracts (p : CheckedProgram) (g : MpzGhost) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries (chosenBase p g) g :=
  (ContractLayer.includesOf_chosen _ _ _).mono fun _ h =>
    List.mem_append_left _ (mem_tableContracts (List.mem_append_right _ h))

/-- A signed result constructed by the arithmetic slice reads back to its input specification. -/
theorem built {fn : Clight.Function} {i : Int}
    (run : IntArithBig.CallReturnsInt p (chosenBase p g) g fn xs m i) :
    Returns p (chosenBase p g) fn xs m (output int g) i := by
  obtain ⟨v, final, _, number, _, steps⟩ := run
  exact Returns.of_call (t := final) (v := v) number steps

/-- Negation, arithmetic and both quotients always construct their results. -/
theorem fresh (k : Kind) (builds : k.builds = true)
    (reader : Reader g) (within : (code k).In p) {as : List Int} {i : Int}
    (evaluates : (intOp k).eval as = some i) (args : Args int g m xs as) :
    Returns p (chosenBase p g) (code k).function xs m (output int g) i := by
  have targets : Slice p k := { toSliceCore := slice within, builds }
  exact built (targets.returnsEval ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
    (Code.registry p g) (contracts p g) reader.framed m evaluates fun later h =>
      ⟨Contract.IntArith.family.admits_of_satisfiable (reader.ready later),
        args.values reader.framed h⟩)

/-- Both remainders return their numerator on a zero divisor. The
common remainder rule proves the increment on the heap path. -/
theorem remainder (op : Division) (retains : op.quotient = false)
    (reader : Reader g) (within : (code (.division op)).In p) {a b : Int}
    (args : Args int g m xs [a, b]) :
    Returns p (chosenBase p g) (code (.division op)).function xs m (output int g)
      (op.contract.apply a b) := by
  obtain ⟨x, y, rfl, left, right⟩ := args.pair
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p g) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have targets := (slice within).divisionTargets (Code.registry p g)
  have names := divisionNames_nodup op
  have arithmetic := contracts p g
  refine Numbers.remainder Contract.IntArith.family reader left right (zero := 0) ?_ ?_ ?_
    (IntRemainder.intRemainder_retainsApply op retains names targets.isScalarTarget
      targets.bigTarget scalar arithmetic)
  · change g.intOf m (.long (taggedWord 0)) = some 0
    exact Contract.IntArith.intOf_tagged g m (i := 0) (by decide)
  · rintro rfl
    cases op <;> first | contradiction | exact Int.tmod_zero _ | exact Int.emod_zero _
  · intro builds
    have effect : op.contract.effect x y = .built := by cases op <;> first | rfl | exact builds
    exact built (targets.callReturn names scalar arithmetic reader.framed effect m
      fun later h => ⟨Contract.IntArith.family.admits_of_satisfiable (reader.ready later),
        (left.preserved reader.framed h).value, (right.preserved reader.framed h).value⟩)

/-- The Clight call of signed negation terminates and computes Lean negation. -/
theorem negate : (code .neg).ComputesUnaryInt Int.neg :=
  Code.computesNumbers (within .neg) (checked .neg) fun a _ _ h =>
    fresh .neg rfl extent (within .neg) (as := [a]) rfl h

/-- A single source theorem for addition, subtraction, multiplication and
the truncating and Euclidean quotients and remainders. -/
theorem binary (op : Contract.IntArith) : (code (binaryKind op)).ComputesInt op.apply := by
  refine Code.computesNumbers (within _) (checked _) ?_
  intro pair xs m h
  by_cases builds : (binaryKind op).builds = true
  · exact fresh _ builds extent (within _) (by cases op <;> rfl) h
  cases op <;> first
    | exact absurd rfl builds
    | exact remainder .tmod rfl extent (within _) h
    | exact remainder .emod rfl extent (within _) h

end IntArith

end CertiLean.Tactic.Header.Inline
