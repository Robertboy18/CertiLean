/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Cached.LeanData
public import CertiLean.Program.Ground.Represents

/-! # Recover Lean data from the C program's static objects

The checked C reader supplies the graph. The same decoders used for initializer
replay interpret paths in that graph, with no assumption about a user layout.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Cached
open CertiLean.EmitC.ToClight

/-- Follow the object fields of a static value in the same order as a
replayed heap. Closures are deliberately outside the data decoder. -/
def groundFollow (root : GroundValue) : Path → Option GroundValue
  | [] => some root
  | step :: p => do
    match step, ← groundFollow root p with
    | .field i, .constructor _ fields _ => fields[i]?
    | .element i, .array entries => entries[i]?
    | _, _ => none

/-- Ground constructors store native-size fields and packed bytes in a
single little-endian word vector immediately following the object slots. -/
def groundView (root : GroundValue) : View := fun path read => do
  match read, ← groundFollow root path with
  | .head, .boxed i => if i < 2 ^ 63 then some (.tagged i) else none
  | .head, .constructor tag .. => some (.ctor tag)
  | .text, .string s => some (.text s)
  | .size, .array xs => some (.size xs.length)
  | .word n i, .constructor _ fields ws =>
    if n = fields.length then ws[i]?.map .scalar else none
  | .byte n i, .constructor _ fields ws =>
    if fields.length > n then return ← none
    let word ← ws[n - fields.length + i / 8]?
    some (.scalar (word / (256 ^ (i % 8)) % 256))
  | .flag n, .constructor _ fields (w :: _) =>
    if n == fields.length then boolean (w % 256) else none
  | _, _ => none

/-- Every slot is read, using the size in the graph. -/
def readArray {A : Type} (read : Path → Decoder A) (p : Path) : Decoder (Array A) := do
  let .size n ← get p .size | reject
  elements read p n

/-- A constructor before its fields have been read. -/
def build {A : Type} (value : A) (_ : Path) : Decoder A := pure value

/-- Feed a scalar reader the address of the enclosing constructor. Its
layout gives the byte offset within that constructor. -/
def withScalar {A B : Type} (ctor : Path → Decoder (A → B))
    (read : Path → Decoder A) (p : Path) : Decoder B := do
  pure ((← ctor p) (← read p))

/-- Feed one field to the constructor, observing it at its object slot. -/
def withField {A B : Type} (ctor : Path → Decoder (A → B)) (slot : Nat)
    (read : Path → Decoder A) (p : Path) : Decoder B := do
  pure ((← ctor p) (← read (.field slot :: p)))

/-- A Boolean in the first byte of the scalar area, read after the
object slots regardless of where the field occurs in source order. -/
def withFlag {B : Type} (ctor : Path → Decoder (Bool → B)) (objects : Nat)
    (p : Path) : Decoder B := do
  pure ((← ctor p) (← flag p objects))

/-- The compiler drops the constructor of a single-field wrapper. -/
def wrap {A B : Type} (ctor : A → B) (read : Path → Decoder A) (p : Path) :
    Decoder B := do
  pure (ctor (← read p))

/-- A constructor with no fields is immediate. Other constructors have
a heap header. Inspect the tag before trying to read any payload. -/
def onTag {A : Type} (tag : Nat) (immediate : Bool)
    (yes no : Path → Decoder A) (p : Path) : Decoder A := do
  match ← get p .head with
  | .tagged i => if immediate && i == tag then yes p else no p
  | .ctor i => if !immediate && i == tag then yes p else no p
  | _ => reject

/-- A missing branch or an unknown tag gives no value. -/
def noTag (A : Type) (_ : Path) : Decoder A := reject

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/-- The program's initial memory contains a global whose checked graph
decodes to precisely the Lean value. No runtime call is required. -/
def StaticResult {A : Type} (p : Clight.ProgramInput) (symbol : String)
    (decode : Decoder A) (x : A) : Prop :=
  ∃ memory, initialMemory p = some memory ∧
    ∃ block word, (ofProgram p).findSymbol (LP64ClightContext.sourceIdentifier symbol) = some block ∧
      memory.load .int64 block 0 = some word ∧
      ∃ v, GroundRepresents memory (ofProgram p) word v ∧
        ∀ y, decode.run (groundView v) = some y ↔ y = x

/-- An equality on the literal graph suffices because the entire graph
is represented by the word read from the symbol in initial memory. -/
theorem StaticResult.of_graph {A : Type} {p : Clight.ProgramInput} {symbol : String}
    {v : GroundValue}
    (placed : ∃ memory, initialMemory p = some memory ∧
      ∃ block word, (ofProgram p).findSymbol (LP64ClightContext.sourceIdentifier symbol) = some block ∧
        memory.load .int64 block 0 = some word ∧ GroundRepresents memory (ofProgram p) word v)
    (decode : Decoder A) (x : A) (agree : decode.run (groundView v) = some x) :
    StaticResult p symbol decode x := by
  obtain ⟨memory, init, block, word, address, load, graph⟩ := placed
  refine ⟨memory, init, block, word, address, load, v, graph, ?_⟩
  intro y
  rw [agree, Option.some.injEq, eq_comm]

end CertiLean.EndToEnd.Cached
