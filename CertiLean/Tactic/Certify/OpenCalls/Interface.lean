/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Header

/-!
# Separately linking external operations

The interface records a declaration or the header body installed by the
lowering. The implementation supplies a source operation and a C contract
for each external declaration. No contract can replace a checked header
body, a function in the file, a compiler primitive or a built-in table entry.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

/-- One operation used by the file and its exact C signature. -/
structure Import where
  name : Name
  symbol : String
  dropped : List Bool
  arguments : List Clight.CType
  result : Clight.CType
  scalar : Option Name
  /-- A declaration `T f();` uses an unprototyped signature. The call
  checker verifies this against the global used at the actual call. -/
  unprototyped : Bool := false

/-- The same convention is used in the function declaration, its
external signature and the contract selected by the caller. -/
def Import.convention (item : Import) : Clight.CallingConvention :=
  if item.unprototyped then ToClight.unprototypedCallingConvention
  else Clight.defaultCallingConvention

/-- Only exact source and C symbol pairs select a header implementation.
`Imports.check` also checks the entire internal definition at its real address. -/
def Import.header? (item : Import) : Option Header := do
  let h ←
    if item.name == ``strictOr && item.symbol == "lean_strict_or" then
      some (Header.binary strictOr BoolHeaderClight.strictOr Tactic.Header.Bool.computes_strictOr)
    else if item.name == ``strictAnd && item.symbol == "lean_strict_and" then
      some (Header.binary strictAnd BoolHeaderClight.strictAnd Tactic.Header.Bool.computes_strictAnd)
    else none
  if item.scalar == some h.scalar && !item.unprototyped && item.dropped.all (!·) &&
      item.dropped.length == item.arguments.length &&
      Source.Claim.typeBeq item.result h.function.returnType &&
      item.arguments.isEqv (h.function.parameters.map Prod.snd) Source.Claim.typeBeq then
    some h
  else none

/-- The external declaration supplied by a provider, including the distinction
between an empty parameter list and an unprototyped C function. -/
def Import.prototype (item : Import) : Clight.Fundef :=
  .external (ToClight.externalFunction LP64ClightContext.context item.symbol
    (ToClight.externalSignature item.arguments item.result item.convention))
    item.arguments item.result item.convention

/-- A call resolves to the checked header body when one is installed. -/
def Import.target (item : Import) : Clight.Fundef :=
  match item.header? with
  | some h => .internal h.function
  | none => item.prototype

/-- The parameters and result of an internal call come from the checked body. -/
def Import.parameters (item : Import) : List Clight.CType :=
  match item.header? with
  | some h => h.function.parameters.map Prod.snd
  | none => item.arguments

/-- Use the source encoding of the header when it is present. -/
def Import.resultScalar (item : Import) : Option Name :=
  match item.header? with
  | some h => some h.scalar
  | none => item.scalar

/-- Each target is callable at the indicated parameter types. -/
theorem Import.callable (item : Import) :
    ∃ ret cc, ClightSemantics.fundefType item.target = .function item.parameters ret cc := by
  unfold target parameters
  cases item.header? <;> exact ⟨_, _, rfl⟩

/-- An interface has just one operation for each imported name. -/
structure Imports where
  items : List Import
  unique : (items.map Import.name).Nodup
  fresh : ∀ item ∈ items, item.name ∉ Source.primNames ∧
    item.name ∉ CertiLean.Runtime.Primitives.tableNames

/-- A local index can only denote an operation of this interface. -/
abbrev Imports.Index (i : Imports) := Fin i.items.length

/-- Look up the exact signature at the checked index. -/
def Imports.get (i : Imports) (op : i.Index) : Import := i.items.get op

/-- Distinct table indices have distinct source names. -/
theorem Imports.injective (i : Imports) {a b : i.Index} (eq : (i.get a).name = (i.get b).name) :
    a = b := by
  apply Fin.ext
  have ha : a.val < (i.items.map Import.name).length := by simp
  have hb : b.val < (i.items.map Import.name).length := by simp
  apply (i.unique.getElem_inj (hi := ha) (hj := hb)).mp
  rw [List.getElem_map, List.getElem_map]
  exact eq

/-- A source relation and a C contract. Both can depend on the heap.
An operation can share its return value with an existing object. -/
structure Implementation where
  step : List SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop
  rule : Contract.Outcomes
  parts : Contract.Outcomes → Prop

/-- The implementation cannot choose the symbol or the types at which it is called. -/
def Import.entry (item : Import) (impl : Implementation) : Contract.Entry :=
  { spec := ⟨item.symbol, item.arguments, item.result⟩
    convention := item.convention
    rule := impl.rule
    parts := impl.parts }

/-- A checked body fixes the source step independently of external providers. -/
def Import.Step (item : Import) (impl : Implementation) (args : List SourceValue) :
    CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop :=
  match item.header? with
  | some h => h.Step (presentBy item.dropped args)
  | none => impl.step args

/-- The interface determines every name, signature and erased parameter. -/
def Imports.table (i : Imports) (impl : i.Index → Implementation) : Source.Model.CallTable i.Index where
  name op := (i.get op).name
  symbol op := (i.get op).symbol
  dropped op := (i.get op).dropped
  Step op := (i.get op).Step (impl op)
  name_inj := i.injective

/-- The actual call checker compares against these prototypes. -/
def Imports.bindings (i : Imports) : CheckedTable.Bindings i.Index where
  ordinary := true
  fundef op := some (i.get op).target
  resultScalar op := (i.get op).resultScalar

/-- All external contracts required in addition to the ordinary runtime. -/
def Imports.entries (i : Imports) (impl : i.Index → Implementation) : List Contract.Entry :=
  ((List.finRange i.items.length).filter fun op => (i.get op).header?.isNone).map
    fun op => (i.get op).entry (impl op)

/-- The obligations on a provider of **one** external function. In every
frame, each source step must be simulated by a nonempty part of the C
contract. The original allocation fixes the placement of incoming objects
for operations that observe addresses. Neither the code nor the success of a caller occurs here. -/
structure Agrees (origin : BlockAllocation) (item : Import) (impl : Implementation) : Prop where
  effect : ∀ args s t v, impl.step args s t v → s.KeepsCounted t ∧ s.KeepsConstructors t
  frame : ∀ args s t v, impl.step args s t v → ∀ id, t.read id = s.read id
  typed : ∀ {ty}, ExternResultType item.scalar ty →
    ∀ args s t v, impl.step args s t v → GeneratedValueType v ty
  refines : ∀ {args s t v}, impl.step args s t v →
    ∀ {need : RouteConfig} {codes : Name → Value} {strings : Prop} {ghost : MpzGhost}
      {initial : BlockAllocation} {ids : ProjectionHeaderClight.Identifiers},
    origin.Extends initial →
    EntryRefines (WithCounts 0 (RouteTie need codes strings ghost initial)) ids
      (item.entry impl) ghost (presentBy item.dropped args) s t v

/-- All provider proofs remain explicit in a linked claim. -/
def Imports.Agreement (i : Imports) (origin : BlockAllocation) (impl : i.Index → Implementation) : Prop :=
  ∀ op, (i.get op).header? = none → Agrees origin (i.get op) (impl op)

/-- Each target is checked by lookup in the emitted program. In particular,
a contract cannot be used at an address occupied by a definition. -/
def Imports.Linked (i : Imports) (program : CheckedProgram) : Prop :=
  ∀ op, functionAt program.input.definitions
    (LP64ClightContext.sourceIdentifier (i.get op).symbol) = some (i.get op).target

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
