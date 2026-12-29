/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareLiteral

/-!
# Natural comparisons returning enumeration bytes

The compiled caller builds a tagged threshold before each comparison.
A tree describes both the control flow and the returned bytes. The proof
checks the whole function, runs just the chosen path in Clight and relates
its answer to an injective encoding of the Lean result.
-/

@[expose] public section

namespace CertiLean.EmitC.CompareTree

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement Contract
open NatCompareClight (Identifiers)
open CompareBranch

local notation "byte" => ScalarClight.uint8Type
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- A leaf returns a constant byte. Every internal test uses the same
natural-number comparison, with its own literal and destination. -/
inductive Tree where
  | leaf (dst : Clight.Ident) (value : UInt8)
  | test (lit : Literal) (tmp dst : Clight.Ident) (yes no : Tree)

/-- The decision tree in source-level arithmetic. -/
def Tree.eval (c : NatComparison) (n : Nat) : Tree → UInt8
  | .leaf _ value => value
  | .test lit _ _ yes no =>
    bif Tactic.Header.NatCompare.natTest c n lit.value.toNat then yes.eval c n else no.eval c n

/-- Local variables occur in the order of the emitted statements.
The false arm precedes the true arm in the zero test. -/
def Tree.vars : Tree → List (Clight.Ident × Clight.CType)
  | .leaf dst _ => [(dst, byte)]
  | .test lit _ dst yes no => (lit.dst, object) :: (dst, byte) :: (no.vars ++ yes.vars)

/-- Each call produces one temporary. Clight stores the final list in reverse. -/
def Tree.temps : Tree → List (Clight.Ident × Clight.CType)
  | .leaf .. => []
  | .test lit tmp _ yes no => (lit.tmp, object) :: (tmp, byte) :: (no.temps ++ yes.temps)

/-- Reconstruct every assignment, call, condition and return in the caller. -/
def Tree.statement (dec x : Clight.Ident) : Tree → Clight.Statement
  | .leaf dst v => arm dst v
  | .test lit tmp dst yes no =>
    lit.setup <| Test.branch ⟨dec, tmp, dst⟩ x lit.dst (yes.statement dec x) (no.statement dec x)

/-- Names and literals are candidates only. The equation in `Checked`
ensures that parsing did not drop an operation or change an operand. -/
def parse : Clight.Statement → Option Tree
  | .sequence (.sequence _ (.assign (.variable dst _) (.constInt z _))) _ =>
    some (.leaf dst z.toUInt8)
  | .sequence (.sequence (.sequence _ (.call (some u) _ [.constInt v _]))
      (.assign (.variable d _) _))
      (.sequence (.sequence (.sequence _ (.call (some tmp) _ _)) (.assign (.variable dst _) _))
        (.sequence _ (.ifThenElse _ no yes))) => do
    return .test ⟨u, d, v⟩ tmp dst (← parse yes) (← parse no)
  | _ => none

/-- A unary function using a single comparison at all internal nodes. -/
structure Layout where
  start : Clight.Ident
  x : Clight.Ident
  dec : Clight.Ident
  tree : Tree

/-- The actual caller must have this signature and exactly these local declarations. -/
def Layout.function (l : Layout) : Clight.Function where
  returnType := byte
  callingConvention := Clight.defaultCallingConvention
  parameters := [(l.x, object)]
  variables := l.tree.vars
  temporaries := l.tree.temps.reverse
  body := .label l.start (l.tree.statement l.dec l.x)

/-- Inspect the first comparison to propose the target for the entire tree. -/
def inspect (fn : Clight.Function) : Option Layout := do
  let [(x, _)] := fn.parameters | none
  let .label start stmt := fn.body | none
  let .sequence _ (.sequence (.sequence (.sequence _
    (.call _ (.variable dec _) _)) _) _) := stmt | none
  return ⟨start, x, dec, ← parse stmt⟩

/-- Both calls resolve to the specified header functions. -/
structure Context (i : Closing.Input) (fn : Clight.Function)
    (x dec : Clight.Ident) (c : NatComparison) (ids : Identifiers) : Prop where
  domain : c.domain = .nat
  absent : dec ∉ (fn.parameters ++ fn.variables).map Prod.fst
  literal : cName "lean_unsigned_to_nat" ∉ (fn.parameters ++ fn.variables).map Prod.fst
  fresh : x ∉ fn.variables.map Prod.fst
  slice : c.Slice i.program ids
  member : (dec, .function (.internal
    (NatCompareClight.clight1DecFunction object ids))) ∈ i.program.input.definitions

/-- The selected path reaches a return, and the parameter is available at
every test, after all preceding calls and stores to distinct locals. -/
theorem run {i : Closing.Input} {fn : Clight.Function} {rt : Interface}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m initial current : Memory.State} {xs : List Value}
    {x dec : Clight.Ident} {c : NatComparison} {ids : Identifiers} {n : Nat} {u : Value}
    (ok : Context i fn x dec c ids)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (stable : BinaryTest.Stable c m u n)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (result : fn.returnType = byte)
    (tree : Tree) (vars : tree.vars ⊆ fn.variables)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (read : Reads i.program rt locals current x u)
    (latest : TempEnvironment (clightModel i.program rt)) :
    Returns i.program rt fn locals m (tree.statement dec x) latest current (tree.eval c n) := by
  induction tree generalizing current latest with
  | leaf dst value =>
    exact returnsArm entry frame result (List.mem_append_right _ (vars (.head _))) latest value
  | test lit tmp dst yes no good bad =>
    have placed : (lit.dst, object) ∈ fn.variables := vars (.head _)
    have fresh : x ≠ lit.dst := by
      rintro rfl
      exact ok.fresh (List.mem_map_of_mem placed)
    have valid : Valid i.program fn ⟨dec, tmp, dst⟩ c ids :=
      ⟨ok.absent, List.mem_append_right _ (vars (.tail _ (.head _))), ok.slice, ok.member⟩
    apply lit.execute entry frame read fresh (List.mem_append_right _ placed) ok.literal latest
    intro stored ts active first second
    apply branch valid scalar contracts stable (lit.stable m ok.domain) entry active first second
    intro mem ts active first _
    rw [← Tactic.Header.NatCompare.natTest_eq_test, Tree.eval]
    cases Tactic.Header.NatCompare.natTest c n lit.value.toNat
    · exact bad (fun _ h => vars (.tail _ (.tail _ (List.mem_append_left _ h)))) active first ts
    · exact good (fun _ h => vars (.tail _ (.tail _ (List.mem_append_right _ h)))) active first ts

/-- The root name and the two numerical helpers close the call graph
together with the literal constructor's header chain. -/
structure Checked (i : Closing.Input) (l : Layout) (c : NatComparison)
    (ids : Identifiers) : Prop where
  shape : i.function = l.function
  distinct : ((l.function.parameters ++ l.function.variables).map Prod.fst).Nodup
  ctx : Context i l.function l.x l.dec c ids
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program
    (i.identifier :: l.dec :: ids.compare :: Literal.helpers) = true

/-- Every tagged or heap representation of the natural number is allowed. -/
def inputs (p : CheckedProgram) (rt : Interface) (n : Nat) :
    Inputs Unit (ClightCall p rt) where
  Rep _ call := ∃ v, call.arguments = [v] ∧
    Tactic.Header.Inline.Numbers.Reads Tactic.Header.Inline.Numbers.nat MpzGhost.ofExtent
      call.memory v n
  covers _ := by
    obtain ⟨m, v, _, live, value⟩ := Tactic.Header.Inline.Numbers.nat.build
      (Tactic.Header.Inline.Numbers.extent.ready Memory.empty) n
    exact ⟨⟨[v], m, .stop⟩, v, rfl, value, live⟩

open Tactic.Header.Inline

/-- The returned byte identifies one Lean result. The input relation covers
every natural, without a bound on the caller's argument. -/
def Computes {B : Type} (i : Closing.Input) (n : Nat) (index : B → UInt8)
    (inj : ∀ a b, Value.int (index a).toUInt32 = .int (index b).toUInt32 → a = b)
    (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  let out := MemRep.scalar (fun y => .uint8 (index y)) inj
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt n).atCalls fun _ _ h => h)
    (out.outputs i.program rt) (fun _ => result)

/-- Run the checked tree and identify the byte on the selected branch
with the encoded result of the original source definition. -/
theorem total {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers}
    (ok : Checked i l c ids) {B : Type} (n : Nat) (index : B → UInt8)
    (inj : ∀ a b, Value.int (index a).toUInt32 = .int (index b).toUInt32 → a = b)
    (result : B) (eqn : l.tree.eval c n = index result) :
    Computes i n index inj result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have layer : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  refine DirectCall.total ok.member ok.closed (inputs p rt n)
    (fun _ _ h => h) (.scalar (fun y => .uint8 (index y)) inj) result ?_
  rintro call ⟨v, args, rep⟩
  have stable : BinaryTest.Stable c call.memory v n := by
    intro m preserved
    rw [ok.ctx.domain]
    change (MpzGhost.ofExtent.natOf m v).map Int.ofNat = some _
    rw [show MpzGhost.ofExtent.natOf m v = some n from
      (rep.preserved Numbers.extent.framed preserved).value]
    rfl
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt l.function
    [v] call.memory ok.distinct (by simp [Layout.function]; exact .pointer _ _) rfl
  have start := initialRead entry (Keep.middle (model := clightModel p rt)
    (show ([] : List (Clight.Ident × Clight.CType)).length = ([] : List Value).length from rfl)
    l.x v [] []) (NatComparison.cast_of_read (c := c) (stable _ (.refl _)))
  obtain ⟨final, _, tr, steps⟩ := run ok.ctx layer (Code.registry _ _) stable entry rfl
    l.tree (fun _ h => h) (.ofEntry entry) start ts
  rw [eqn] at steps
  refine ⟨_, final, (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace :: tr, rfl, ?_⟩
  rw [ok.shape, args]
  exact .cons (.internalFunction entry) (.cons .label steps)

end CertiLean.EmitC.CompareTree
