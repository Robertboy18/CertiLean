/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Numbers
public import CertiLean.EndToEnd.Closing.Closure.OneResult
public import CertiLean.Contract.Runtime.CalledExternals

/-!
# Total correctness for header functions at a concrete runtime

Take the program consisting of a header function and its declared dependencies.
For a program with no composite accesses, an empty composite environment suffices.
The same dispatcher and choice of contract results as the counted route give a
single outcome for every admitted external call.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.Tactic.Header.NatArithRun
open Numbers

namespace Code

/-- The body and its callees as a Clight program with no composite declarations. -/
def standalone (c : Code) : CheckedProgram := c.unit [] .empty rfl

/-- The entry point and all internal callees. -/
def internal (c : Code) : List Clight.Ident :=
  c.definitions.filterMap fun (i,d) =>
    match d with | .function (.internal _) => some i | _ => none

/-- Calls are resolved inside the unit, including the external declarations. -/
def checked (c : Code) : Bool :=
  callsClosedCheck c.standalone c.internal

/-- The entry point is always the first definition of the unit. -/
theorem entry (c : Code) : DefinedFunctions c.standalone c.internal c.function := by
  refine ⟨_, List.mem_cons_self, ?_⟩
  simp [standalone, unit, definitions]

/-- The standard runtime of the body with a fixed reading of MPZ objects. -/
noncomputable def runtime (c : Code) : Interface := chosenBase c.standalone MpzGhost.ofExtent

/-- A total result for a header called on a list of numbers. The output
representation is independent of the input encoding, so the same theorem
also handles predicates and conversions. -/
def ComputesNumbers {A B C : Type} (c : Code) (e : Codec A)
    (args : B → List A) (out : MemRep C) (f : B → C) : Prop :=
  TotalCorrect (clightMemorySystem c.standalone c.runtime c.function)
    ((inputs c.standalone c.runtime e extent args).atCalls fun _ _ h => h)
    (out.outputs c.standalone c.runtime) f

/-- Close a header proof at the selected runtime. All direct calls resolve
inside the unit, and each external has a unique result. -/
theorem computesNumbers {A B C : Type} {c : Code} {e : Codec A}
    {args : B → List A} {out : MemRep C} {f : B → C}
    (within : c.In c.standalone) (closed : c.checked = true)
    (run : ∀ b xs m, Args e MpzGhost.ofExtent m xs (args b) →
      Returns c.standalone c.runtime c.function xs m out (f b)) :
    c.ComputesNumbers e args out f :=
  Numbers.total
    (externalCallsClosed_of_callsClosedCheck within.nodup (functions := c.internal) closed)
    ((oneResult_chosenBase _ _).externalsFunctional _ _)
    c.entry extent e args out f run

/-- The standard runtime supplies the registry of header contracts. -/
theorem registry (p : CheckedProgram) (g : MpzGhost) :
    ContractLayer.Includes (chosenBase p g) g := by
  have route : ContractLayer.IncludesOf routeContracts (chosenBase p g) g :=
    routeContracts_of_runtimeContracts (ContractLayer.includesOf_chosen _ _ _)
  exact route.mono fun _ listed =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (Contract.mem_layerRegistry_of_mem_registry listed)))

/-- The header computes the Lean function on all pairs of naturals. -/
def ComputesNat (c : Code) (f : Nat → Nat → Nat) : Prop :=
  c.ComputesNumbers nat (fun pair : Nat × Nat => [pair.1, pair.2])
    (output nat MpzGhost.ofExtent) (fun pair => f pair.1 pair.2)

end Code

namespace NatArith

/-- None of the arithmetic bodies depends on a composite field or size. -/
theorem within (k : NatArithClight.Kind) : (code k).In (code k).standalone where
  nodup := by cases k <;> decide +kernel
  defines := fun _ h => h
  offsets := by simp [code]
  sizes := by simp [code]

/-- Every direct call in the arithmetic family resolves in its own unit. -/
theorem checked (k : NatArithClight.Kind) : (code k).checked = true := by
  cases k <;> decide +kernel

/-- Every big-number helper of the arithmetic family belongs to the runtime. -/
theorem contracts (p : CheckedProgram) (g : MpzGhost) :
    ContractLayer.IncludesOf Contract.NatArith.family.entries (chosenBase p g) g := by
  have route : ContractLayer.IncludesOf routeContracts (chosenBase p g) g :=
    routeContracts_of_runtimeContracts (ContractLayer.includesOf_chosen _ _ _)
  exact route.mono fun _ member => List.mem_append_left _ (List.mem_append_right _ member)

/-- A built result is readable after the C function returns. -/
theorem built {p : CheckedProgram} {rt : Interface} {g : MpzGhost} {fn : Clight.Function}
    {xs : List Value} {m : Memory.State} {n : Nat}
    (run : NatArithBig.CallReturnsNat p rt g fn xs m n) :
    Returns p rt fn xs m (output nat g) n := by
  obtain ⟨v, final, _, number, _, steps⟩ := run
  exact Returns.of_call (t := final) (v := v) number steps

/-- A run of any arithmetic body. A big numerator can be retained by a
remainder, even when the other operations always build their results. -/
theorem runs (k : NatArithClight.Kind) {p : CheckedProgram} {g : MpzGhost}
    (reader : Reader g) (within : (code k).In p) {a b : Nat} {xs : List Value}
    {m : Memory.State} (safe : (kindOp k).Guard a b) (args : Args nat g m xs [a, b]) :
    Returns p (chosenBase p g) (code k).function xs m (output nat g)
      ((kindOp k).apply a b) := by
  obtain ⟨x, y, rfl, left, right⟩ := args.pair
  have reads : ∀ later, m.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits g later ∧ g.natOf later x = some a ∧
        g.natOf later y = some b :=
    fun later h => ⟨Contract.NatArith.family.admits_of_satisfiable (reader.ready later),
      (left.preserved reader.framed h).value, (right.preserved reader.framed h).value⟩
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p g) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have target := slice within
  have layer := Code.registry p g
  have arithmetic := contracts p g
  by_cases mod : k = .mod
  · subst k
    exact Numbers.remainder Contract.NatArith.family reader left right
      (MpzGhost.natOf_taggedWord g m (n := 0) (by decide))
      (fun zero => show a % b = a by rw [zero, Nat.mod_zero])
      (fun h => built (target.modReturns scalar layer arithmetic reader.framed m h reads))
      (target.retainsApply scalar arithmetic)
  exact built (target.returnsApply scalar layer arithmetic reader.framed mod m safe reads)

/-- Total correctness on the full domain of an arithmetic operation. The
shift operation has a bound on the exponent unless the result is zero. -/
theorem total {A : Type} (k : NatArithClight.Kind)
    (args : A → Nat × Nat) (safe : ∀ a, (kindOp k).Guard (args a).1 (args a).2) :
    (code k).ComputesNumbers nat (fun a => [(args a).1, (args a).2])
      (output nat MpzGhost.ofExtent) (fun a => (kindOp k).apply (args a).1 (args a).2) :=
  Code.computesNumbers (within k) (checked k)
    (fun a _ _ h => runs k extent (within k) (safe a) h)

/-- Operations whose runtime guard holds on the entire product. -/
def unrestricted : NatArithClight.Kind → Bool
  | .shiftRight => false
  | _ => true

/-- No size or nonzero-divisor hypothesis is needed in the unrestricted family. -/
theorem full (k : NatArithClight.Kind) (ok : unrestricted k = true) :
    (code k).ComputesNat (kindOp k).apply :=
  total k id (by intro pair; cases k <;> first | exact True.intro | contradiction)

/-- Shifts whose exponent fits the runtime counter, or whose value is
already zero. Larger, nonzero shifts can reach the runtime error branch. -/
def Shift (c : Code) (f : Nat → Nat → Nat) : Prop :=
  c.ComputesNumbers nat
    (fun a : {p : Nat × Nat // p.2 < 2 ^ 32 ∨ p.1 >>> p.2 = 0} =>
      [a.val.1, a.val.2])
    (output nat MpzGhost.ofExtent) (fun a => f a.val.1 a.val.2)

/-- The complete safe domain of the right shift, including MPZ operands. -/
theorem shift : Shift (code .shiftRight) Nat.shiftRight :=
  total (A := {p : Nat × Nat // p.2 < 2 ^ 32 ∨ p.1 >>> p.2 = 0}) .shiftRight
    Subtype.val (fun a => a.property)

/-- The compiler maps the recursive remainder helper to the same header body. -/
theorem modCore_total : (code .mod).ComputesNat Nat.modCore := by
  have eq : Nat.modCore = Nat.mod := funext fun a => funext fun b => Nat.modCore_eq_mod a b
  rw [eq]
  exact full .mod rfl

end NatArith

end CertiLean.Tactic.Header.Inline
