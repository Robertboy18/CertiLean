/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.FlagLayout
import all CertiLean.EndToEnd.Closing.InitialLayoutReached

/-! # Short-circuiting reads of Boolean fields

Each object projection names a subtree of the represented argument.
Branches retain the projections made before the test. Either a branch
returns the tested byte immediately or it continues with the remaining
reads, whose execution is justified in the updated local environment.
-/
@[expose] public section
namespace CertiLean.EndToEnd.Flags
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open Closing Closing.Input
open CertiLean.Runtime (Scalar State Heap)
open CertiLean.Simulation.Concrete.Heap

/-- Observations still available at the current local variables. -/
abbrev Context := FVarId → Option Node

def bind (ctx : Context) (x : FVarId) (node : Option Node) : Context :=
  fun y => if y.name = x.name then node else ctx y

def start (x : FVarId) (root : Node) : Context :=
  bind (fun _ => none) x (some root)

private def Live (ctx : Context) (s : State) : Prop :=
  ∀ (x : FVarId) (n : Node), ctx x = some n → ∃ v, s.read x = some v ∧ n.reads s.heap v

private theorem Live.write {ctx s} (live : Live ctx s) (x : FVarId) (v : SourceValue)
    {node : Option Node} (ok : ∀ n : Node, node = some n → n.reads s.heap v) :
    Live (bind ctx x node) (s.write x v) := by
  intro y n found
  unfold bind at found
  simp only [State.read_write, State.write_heap]
  split at found <;> rename_i h <;> simp only [h, ↓reduceIte]
  · exact ⟨_, rfl, ok n found⟩
  · exact live y n found

/-- The byte is read from the scalar area following the object and
machine-word areas. Its offset and type must match the emitted code. -/
structure Byte (ctx : Context) (l : LetDecl .impure) (b : Bool) (x : FVarId)
    (node : Node) (off : Nat) : Prop where
  source : ctx x = some node
  stored : node.flags[off]? = some (some b)
  rhs : l.value = .sproj (node.info.size + node.info.usize) off x
  type : (Scalar.uint8 b.toUInt8).impureType = l.type

private theorem Byte.eval {ctx s l b x node off} (read : Byte ctx l b x node off)
    (live : Live ctx s) (p : Runtime.Primitives) :
    EvalLet (Runtime.model p) s l.type l.value s (.scalar (.uint8 b.toUInt8)) := by
  obtain ⟨v, found, a, obj, fields, words, data, rfl, get, payload, index, _, flags⟩ :=
    live x node read.source
  obtain ⟨lt, byte⟩ := List.getElem?_eq_some_iff.mp (flags off b read.stored)
  rw [read.rhs]
  refine .scalarProjection found (.constructor (bytes := [b.toUInt8]) get payload index
    read.type ?_ lt ?_)
  · cases p.byteOrder <;> rfl
  · rw [List.drop_eq_getElem_cons lt, byte]
    rfl

/-- The continuation is taken when the tested byte equals `sense`. -/
def combine (sense b rest : Bool) : Bool :=
  if sense then b && rest else b || rest

/-- Reassociate a source expression when compilation short-circuits a
left-associated conjunction or disjunction. -/
theorem assoc (sense a b c : Bool) :
    combine sense a (combine sense b c) = combine sense (combine sense a b) c := by
  cases sense <;> cases a <;> rfl

theorem congr (sense a : Bool) {b c : Bool} (h : b = c) :
    combine sense a b = combine sense a c := congrArg (combine sense a) h

/-- A derivation follows the actual code and checks both alternatives.
The result is the corresponding short-circuiting source expression. -/
inductive Flow : Context → Code .impure → Bool → Prop where
  | project {ctx : Context} {x : FVarId} {node child : Node} {slot : Nat}
      {l : LetDecl .impure} {tail result}
      (source : ctx x = some node) (field : node.children[slot]? = some child.object)
      (rhs : l.value = .oproj slot x)
      (rest : Flow (bind ctx l.fvarId (some child)) tail result) :
      Flow ctx (.let l tail) result
  | finish {ctx l b x node off}
      (byte : Byte ctx l b x node off) : Flow ctx (.let l (.return l.fvarId)) b
  | branch {ctx l b x node off} {c : Cases .impure} {next result} (sense : Bool)
      (byte : Byte ctx l b x node off) (discr : c.discr = l.fvarId)
      (cont : selectAlt? sense.toUInt8.toNat c.alts.toList = some next)
      (stop : selectAlt? (!sense).toUInt8.toNat c.alts.toList = some (.return l.fvarId))
      (rest : Flow (bind ctx l.fvarId none) next result) :
      Flow ctx (.let l (.cases c)) (combine sense b result)

private theorem Flow.run {ctx code result} (flow : Flow ctx code result)
    {s : State} (live : Live ctx s) (d : Decl .impure) :
    ∃ t, Exec (Runtime.model (Source.Model.prims.closeCalls [d])) .empty s code
      (.returned (.scalar (.uint8 result.toUInt8)) t) := by
  induction flow generalizing s with
  | @project ctx x node child slot l tail result source field rhs _ ih =>
    obtain ⟨v, found, a, obj, fields, words, data, rfl, get, payload, _, children, _⟩ :=
      live x node source
    obtain ⟨value, atSlot, read⟩ := children slot child.object field
    obtain ⟨t, execution⟩ := ih (live.write l.fvarId value (by
      intro n eq
      cases Option.some.inj eq
      exact read))
    refine ⟨_, Exec.letStep (rt := Runtime.model (Source.Model.prims.closeCalls [d]))
      (state' := s) (value := value) ?_ execution⟩
    rw [rhs]
    exact .objectProjection found (.constructor get payload atSlot)
  | @finish ctx l b x node off read =>
    exact ⟨_, .letStep (read.eval live (Source.Model.prims.closeCalls [d]))
      (.return (Source.Model.read_write_same ..))⟩
  | @branch ctx l b x node off c next result sense byte discr cont stop _ ih =>
    let value := Runtime.Value.scalar (.uint8 b.toUInt8)
    have found : (s.write l.fvarId value).read c.discr = some value := by
      rw [discr, Source.Model.read_write_same]
    obtain ⟨t, run⟩ := ih (live.write l.fvarId value (by intro n h; cases h))
    have evaluated := byte.eval live (Source.Model.prims.closeCalls [d])
    cases sense <;> cases b
    · exact ⟨t, .letStep evaluated (.cases found rfl cont run)⟩
    · exact ⟨_, .letStep evaluated
        (.cases found rfl stop (.return (Source.Model.read_write_same ..)))⟩
    · exact ⟨_, .letStep evaluated
        (.cases found rfl stop (.return (Source.Model.read_write_same ..)))⟩
    · exact ⟨t, .letStep evaluated (.cases found rfl cont run)⟩

/-- All the projected objects and selected Boolean bytes belong to the
same represented call. The construction in `Node.object` witnesses this
for every source argument, including every assignment of its flags. -/
noncomputable def inputs (i : Input) (root : Node) (parameter : Param .impure)
    (params : i.declaration.params.toList = [parameter]) (live : parameter.type.isVoid = false)
    (sig : Mixed.signature i [none]) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ x := ∃ state arg reserved allocation,
    root.reads state.heap arg ∧
    ParametersTyped i.declaration.params.toList [arg] ∧
    AllocationStateRelation Field.ids reserved allocation state x.memory ∧
    ScalarHeapReady allocation state x.memory ∧
    (∀ block, reserved block → x.memory.validBlock block) ∧
    allocation.ArgumentsRelation [arg] x.arguments ∧
    ArgumentsCasted i.program i.treeRuntime x.memory (i.function.parameters.map Prod.snd) x.arguments
  covers _ := by
    obtain ⟨initial, init, address, alloc, objects, world⟩ := i.emptyInitialWorld
    let source := GroundStatics.initialSourceOf alloc.sourceNext objects
    have base : StaticStart i.program (fun _ => False) alloc source initial :=
      ⟨_, _, _, _, _, init, world, fun _ h => h.elim, rfl⟩
    obtain ⟨a, s, m, v, full, _, object, target, read⟩ :=
      root.object.place (p := i.program) (.start base base.scalarHeapReady)
    have ⟨ready, valid⟩ :=
      (full.reachedFrom (StaticStart.ready Field.ids)).ready (StaticStart.ready Field.ids)
    have scalar := full.scalarHeapReady (StaticStart.ready Field.ids)
    obtain ⟨typed, args, rel, cast⟩ := sig.arguments
      (program := i.program) (runtime := i.treeRuntime)
      (memory := m) (allocation := a) (args := [v]) (by rw [params]; rfl)
      (fun w mem => by cases List.mem_singleton.mp mem; exact ⟨object, target⟩)
    change a.ArgumentsRelation (nonvoidEntries i.declaration.params.toList [v]) args at rel
    rw [nonvoidEntries_of_nonvoid (by simp [params, live])] at rel
    exact ⟨⟨args, m, .stop⟩, s, v, _, a, read, typed, ready.1, scalar, valid, rel, cast⟩

/-- The returned byte is the result of the source definition. Only the
actually selected continuation executes, and neither branch may diverge. -/
theorem total (i : Input) (graph : Mixed.Closed i)
    (runs : ScalarShapedCallRefines i.program i.treeRuntime Field.ids Source.Model.prims
      (fun _ => none) (fun _ => []) [i.declaration] i.function i.declaration i.code)
    (parameter : Param .impure) (params : i.declaration.params.toList = [parameter])
    (live : parameter.type.isVoid = false) (sig : Mixed.signature i [none])
    (root : Node) (value result : Bool) (agree : value = result)
    (flow : Flow (start parameter.fvarId root) i.code value) :
    TotalCorrect (clightMemorySystem i.program i.treeRuntime i.function)
      ((inputs i root parameter params live sig).atCalls fun _ _ h => h)
      ((MemRep.scalar (fun b : Bool => .uint8 b.toUInt8) boolValue_injective).outputs
        i.program i.treeRuntime) (fun _ => result) := by
  subst result
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed
      (graph.functional Field.ids) member hx.2) ?_
  rintro _ x ⟨⟨s, v, reserved, a, read, typed, rel, ready, valid, args, casts⟩, hk⟩
  let entry := (Source.Model.enter s).write parameter.fvarId v
  have bound : bindParams (Runtime.model (Source.Model.prims.closeCalls [i.declaration]))
      i.declaration.params.toList [v] (Source.Model.enter s) = some entry := by
    rw [params]
    rfl
  have empty : Live (fun _ => none) (Source.Model.enter s) := by intro _ _ h; cases h
  have initial : Live (start parameter.fvarId root) entry :=
    empty.write parameter.fvarId v (by intro _ h; cases Option.some.inj h; exact read)
  have shape : ParametersShaped (fun _ => none) s.heap i.declaration.params.toList [v] := by
    rw [params]
    exact ⟨.none _ _, trivial⟩
  obtain ⟨t, exec⟩ := flow.run initial i.declaration
  obtain ⟨target, final, extended, traces, steps, _, _, relation, returnedValue, _⟩ :=
    runs [v] s entry t _ typed shape (.empty ..) bound exec reserved a x.memory x.arguments
      i.function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
      rel ready valid args casts
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨(target, final),
    clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    scalar_transports Field.ids (fun b : Bool => .uint8 b.toUInt8) boolValue_injective
      _ _ _ _ _ _ _ rfl relation returnedValue⟩

end CertiLean.EndToEnd.Flags
