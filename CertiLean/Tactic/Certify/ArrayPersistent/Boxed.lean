/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.Sequence

/-! # Replicating a boxed scalar for a direct reader -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Replicated

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall
open Publication

/-- The fixed-width literals whose Lean boxing step yields a tagged immediate. -/
inductive Immediate : LitValue → Expr → Nat → Prop where
  | byte (v : UInt8) : Immediate (.uint8 v) ImpureType.uint8 v.toNat
  | short (v : UInt16) : Immediate (.uint16 v) ImpureType.uint16 v.toNat
  | word (v : UInt32) : Immediate (.uint32 v) ImpureType.uint32 v.toNat

/-- For an `Immediate lit ty tag` literal there is a scalar to which `lit` evaluates in every state at the `lean64`
limits, and which boxing at type `ty` (little-endian) turns into the tagged immediate `tag` in every state. -/
theorem Immediate.steps {lit : LitValue} {ty : Expr} {tag : Nat} (h : Immediate lit ty tag) :
    ∃ scalar, (∀ s, CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 lit s s scalar) ∧
      ∀ s, CertiLean.Runtime.BoxEvaluation .little ty scalar s s (.tagged tag) := by
  cases h with
  | byte => exact ⟨_, fun _ => .uint8, fun _ => .uint8⟩
  | short => exact ⟨_, fun _ => .uint16, fun _ => .uint16⟩
  | word => exact ⟨_, fun _ => .uint32, fun _ => .uint32⟩

/-- If `input.code` is `let first := lit` for an `Immediate lit ty tag` literal, then `let size := n` for a `Nat`
literal `n`, then `let box := box first` at type `ty`, then `let result := Array.replicate _ size box`, then
`return result`, where `first` and `size` have distinct names, `size` and `box` have distinct names, and
`24 + 8 * n < 2 ^ 64`, then `Literal input n tag` holds. -/
theorem boxedLiteral (input : Input) (first size box result : LetDecl .impure)
    (lit : LitValue) (ty : Expr) (n tag : Nat) (immediate : Immediate lit ty tag)
    (code : input.code = .let first (.let size (.let box (.let result (.return result.fvarId)))))
    (value : first.value = .lit lit)
    (length : size.value = .lit (.nat n))
    (boxed : box.value = .box ty first.fvarId)
    (call : result.value = .fap ``Array.replicate #[.erased, .fvar size.fvarId, .fvar box.fvarId])
    (apart : first.fvarId.name ≠ size.fvarId.name)
    (fresh : size.fvarId.name ≠ box.fvarId.name)
    (fits : 24 + 8 * n < 2 ^ 64) : Literal input n tag := by
  obtain ⟨scalar, firstStep, boxStep⟩ := immediate.steps
  let start := TaggedPublication.source
  let entered := Source.Model.enter start
  let one := entered.write first.fvarId scalar
  let two := one.write size.fvarId (.tagged n)
  let three := two.write box.fvarId (.tagged tag)
  let later := (three.allocate (Source.Model.arrayObject n (elements n tag))).1
  unfold Literal
  rw [code]
  refine ⟨later.write result.fvarId (.heap 0), ?_, rfl⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨entered, scalar, ?_, ?_⟩
  · rw [value]; exact .literal (firstStep _)
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨one, .tagged n, ?_, ?_⟩
  · rw [length]
    exact .literal (.natImmediate (by rw [CertiLean.Runtime.smallNatBound_lean64]; omega))
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨two, .tagged tag, ?_, ?_⟩
  · rw [boxed]
    have prior : two.read first.fvarId = some scalar := by
      simp [one, two, CertiLean.Runtime.State.read, CertiLean.Runtime.State.write, apart]
    exact .box prior (boxStep two)
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨later, .heap 0, ?_, ?_⟩
  · rw [call]
    refine .fullApply (values := [CertiLean.Runtime.Value.erased,
      CertiLean.Runtime.Value.tagged n, CertiLean.Runtime.Value.tagged tag]) ?_ ?_
    · refine .cons .erased (.cons (.fvar ?_) (.cons (.fvar ?_) .nil)) <;>
        simp [CertiLean.Runtime.model, two, CertiLean.Runtime.State.read,
          CertiLean.Runtime.State.write, fresh]
    · apply Source.closedCall_prim
      apply (Source.Model.call_withArrayCalls_prims .replicate).mpr
      exact ⟨.erased, n, .tagged tag, later, rfl, fits,
        trivial, .inl ⟨_, rfl⟩, rfl, .taggedChecked _ _ _⟩
  exact .return (read_write_of_name_eq rfl)

/-- The conclusion of `direct`: `input.code` begins with the declaration of `read`, and the program has an initial
memory from which, under the array runtime of every `MpzGhost`, the call of `read.initFunction` and its publication
(`Run`) end in a memory where `Reader input read (marked n tag) 0` holds. -/
def DirectRuns (input : Input) (read : input.ObjectColdRead) (n tag : Nat) : Prop :=
  (∃ rest, input.code = .let read.declaration rest) ∧
  ∃ initial, Global.initialMemory input.program.input = some initial ∧
    ∀ ghost, Run input.program (arrayRuntime input.program ghost) read initial
      (Reader input read (marked n tag) 0)

/-- A direct array reader uses the just-released cell and the array with its count cleared. -/
theorem direct (input : Input) (read : input.ObjectColdRead)
    (rest : Code .impure) (shape : input.code = .let read.declaration rest)
    (array : Input) (n tag : Nat)
    (same : array.program = input.program) (function : array.function = read.initFunction)
    (empty : array.declaration.params.toList = []) (noArgs : array.function.parameters = [])
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (object : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (literal : Literal array n tag)
    (arrayClaim : CountedArrayModuleCallRefines array.program [array.declaration]
      array.function array.declaration array.code)
    (reader : ReaderClaim input read) : DirectRuns input read n tag := by
  obtain ⟨initial, initialized⟩ := input.initialMemory_exists
  exact ⟨⟨rest, shape⟩, initial, initialized, runArray input read array n tag same function empty
    noArgs cells literal arrayClaim initialized (fun _ _ ready => readerOfReady object reader ready)⟩

end CertiLean.EndToEnd.Closing.Replicated
