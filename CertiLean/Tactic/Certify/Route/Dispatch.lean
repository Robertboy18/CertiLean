/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.MixedTrees
public import CertiLean.EndToEnd.Claim.Retained.Traversal
import all CertiLean.EndToEnd.Claim.Retained.Traversal
import all CertiLean.EndToEnd.Claim.Retained.Binding

/-! # Object case dispatch on represented inputs

Recover the shape required by the compiled call from the actual argument
layout. Execute the selected branch, including a checked retain or a
tagged literal, and compare its final readback with the source value.
-/

@[expose] public section
namespace CertiLean.Source.Claim.Dispatch
open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.Simulation.Concrete.Heap
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

private theorem arity {read : Value → Option Image} {xs : List Value} {ys : List Image}
    (eq : Image.readAll read xs = some ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases eq; rfl
  | cons x xs ih =>
    rw [Image.readAll] at eq
    split at eq <;> try contradiction
    rename_i _ _ _ tail
    cases eq
    exact congrArg Nat.succ (ih tail)

/-- The object image has the tested tag and complete field counts.
A nullary constructor is represented by its immediate tag. -/
def accepts : Option ObjectShape → Image → Bool
  | none, _ => true
  | some (.constructor _), .tagged tag => decide (tag < UInt32.size)
  | some (.constructor ls), .ctor tag fields =>
    decide ((⟨tag, fields.length, 0, 0⟩ : ConstructorLayout) ∈ ls)
  | _, _ => false

theorem shaped {s : State} {n : Nat} {v : Value} {i : Image} {required : Option ObjectShape}
    (ok : accepts required i = true) (read : Image.read? n s v = some i) :
    Shaped s.heap required v := by
  cases required with
  | none => exact .none _ _
  | some shape =>
    cases shape <;> try cases ok
    cases n with
    | zero => cases read
    | succ n =>
      cases v with
      | scalar => cases read
      | tagged =>
        cases read
        exact .of_holds (.constructorTagged _ _ (of_decide_eq_true ok))
      | heap a =>
        rw [Image.read?.eq_3] at read
        split at read <;> try contradiction
        rename_i header fields hit
        obtain ⟨is, children, rfl⟩ := Option.map_eq_some_iff.mp read
        exact .of_holds (.constructorHeap _ _ _ hit _ (of_decide_eq_true ok)
          ⟨rfl, fields, [], [], rfl, arity children, rfl, rfl⟩)

/-- Check each parameter shape against its corresponding image. -/
def checks (ctx : ShapeContext) : List (Param .impure) → List Image → Bool
  | p :: ps, i :: is => accepts (ctx p.fvarId) i && checks ctx ps is
  | [], [] => true
  | _, _ => false

theorem parameters {ctx : ShapeContext} {s : State} {n : Nat} {vs : List Value}
    {ps : List (Param .impure)} {images : List Image}
    (ok : checks ctx ps images = true)
    (read : Image.readAll (Image.read? n s) vs = some images) :
    ParametersShaped ctx s.heap ps vs := by
  induction ps generalizing vs images with
  | nil => trivial
  | cons p ps ih =>
    cases vs with
    | nil => trivial
    | cons v vs =>
      rw [Image.readAll] at read
      split at read <;> try contradiction
      rename_i _ _ hv tail
      cases read
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨shaped first hv, ih rest tail⟩

/-- A literal alternative on a recorded object switch. The check includes
the selected tag, its actual parameter slot and the returned local. -/
@[no_expose] def literal? (params : List (Param .impure)) (images : List Image) :
    Code .impure → Option Image
  | .cases c => do
    let i ← images[← parameterSlot c.discr params]?
    let t := Traversal.tag i
    guard (t < 2^32)
    let .let d (.return v) ← selectAlt? t c.alts.toList | none
    let .lit (.nat n) := d.value | none
    guard (v.name = d.fvarId.name)
    guard (n < smallNatBound RuntimeLimits.lean64)
    return .tagged n
  | _ => none

private theorem literalRun {program : CompCert.V318.Concrete.CheckedProgram} {p : Primitives}
    {params : List (Param .impure)} {images : List Image} {depth : Nat}
    {state entry : State} {args : List Value} {code : Code .impure}
    {B : Type} {encoding : Encoding B} {b : B}
    (literals : p.literal = LiteralEvaluation RuntimeLimits.lean64)
    (fit : ∀ child ∈ images, child.Buildable depth)
    (computed : literal? params images code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model p) params args (Model.enter state) = some entry) :
    ∃ r t, Exec (model p) .empty entry code (.returned r t) ∧
      (Represent.image encoding).holds (Model.leave state t) b r := by
  unfold literal? at computed
  split at computed <;> try contradiction
  rename_i c
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at computed
  obtain ⟨index, slot, i, found, _, small, body, choice, step⟩ := computed
  split at step <;> try contradiction
  rename_i d v
  split at step <;> try contradiction
  rename_i n rhs
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at step
  obtain ⟨_, same, _, fits, image⟩ := step
  unfold guard at small same fits
  split at small <;> try contradiction
  split at same <;> try contradiction
  split at fits <;> try contradiction
  rename_i tagBound eq below
  have equal : v = d.fvarId := congrArg FVarId.mk eq
  subst v
  obtain ⟨w, localRead, read⟩ := Image.read_bound fit slot found layout bound
  have result : EvalLet (model p) entry d.type d.value entry (.tagged n) := by
    rw [rhs]
    apply EvalLet.literal
    change p.literal _ _ _ _
    rw [literals]
    exact .natImmediate below
  refine ⟨.tagged n, entry.write d.fvarId (.tagged n),
    .cases localRead (Traversal.read_tag read tagBound) choice
      (.letStep result (.return (Model.read_write_same ..))), 1, ?_⟩
  rw [← image]
  rfl

/-- Read a selected branch using the existing traversal checker. If it
ends in a natural literal the literal checker verifies that branch. -/
def result? (fuel : Nat) (params : List (Param .impure)) (images : List Image)
    (code : Code .impure) : Option Image :=
  match Traversal.step? fuel params images code with
  | some (.done i) => some i
  | _ => literal? params images code

private theorem run {program : CompCert.V318.Concrete.CheckedProgram} {p : Primitives}
    {params : List (Param .impure)} {images : List Image} {depth fuel : Nat}
    {state entry : State} {args : List Value} {code : Code .impure}
    {B : Type} {encoding : Encoding B} {b : B}
    (literals : p.literal = LiteralEvaluation RuntimeLimits.lean64)
    (fit : ∀ child ∈ images, child.Buildable depth)
    (computed : result? fuel params images code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model p) params args (Model.enter state) = some entry) :
    ∃ r t, Exec (model p) .empty entry code (.returned r t) ∧
      (Represent.image encoding).holds (Model.leave state t) b r := by
  unfold result? at computed
  split at computed
  · rename_i i ok
    exact Traversal.exec_step fit ok (Option.some.inj computed) layout bound
  · exact literalRun literals fit computed layout bound

/-- Nullary constructors use their tag directly. -/
def taggedRoot (tag : Nat) (small : tag < smallNatBound RuntimeLimits.lean64) : RootImage :=
  ⟨.tagged tag, 1, small⟩

/-- Nonempty constructors have the full list of object fields. -/
def parentRoot (tag : Nat) (children : List RootImage)
    (ready : CtorReady RuntimeLimits.lean64 (Image.treeInfo tag (rootImages children).length)) :
    RootImage :=
  ⟨.ctor tag (rootImages children), .ctor ready (rootImages_fit children)⟩

/-- Natural literals in the immediate range have a unique readback. -/
def natOutput (n : Nat) (small : n < smallNatBound RuntimeLimits.lean64) : ObjectArgument n :=
  Encoding.nat.argument n ⟨1, small⟩

open CertiLean.EndToEnd Closing CertiLean.CompCert.V318 CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Use the same physical header as the reached proof, at an entry where
the compiler drops no arguments. -/
theorem header (input : Input) (inline : input.inlineClosure = true)
    {p : Primitives} {pre : List Value → State → Prop}
    (runs : CountedReachedRuns (input.headerProgram inline) (fun _ _ => input.headerRuntime inline)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection p id
      input.function input.declaration input.code pre)
    (nv : input.declaration.params.toList.all (fun a => !a.type.isVoid) = true) :
    CountedReachedRuns input.program (fun _ _ => input.treeRuntime)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code pre := by
  unfold Closing.Input.treeRuntime
  rw [input.program_eq_headerProgram inline]
  intro args state entry result body typed satisfied bound exec
  rw [nonvoidEntries_of_nonvoid fun a mem => by simpa using List.all_eq_true.1 nv a mem]
  exact runs args state entry result body typed satisfied bound exec

private theorem objects (n : Nat) (vs : List Value) :
    Mixed.inject (List.replicate n none) vs = vs := by
  induction n generalizing vs with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    cases vs with
    | nil => rfl
    | cons v vs => exact congrArg (v :: ·) (ih vs)

universe u

/-- Every represented call in this constructor branch terminates. The
actual layout establishes the shape requirement, including the number of
fields of every inspected constructor. The final readback is unique. -/
theorem totalOfExecution (input : Input) (p : Primitives) (ctx : ShapeContext)
    (graph : Mixed.Closed input)
    (runs : CountedReachedRuns input.program (fun _ _ => input.treeRuntime)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code
      (fun args s => ParametersShaped ctx s.heap input.declaration.params.toList args))
    (roots : List RootImage) (arity : roots.length = input.declaration.params.toList.length)
    (sig : Mixed.signature input (List.replicate roots.length none))
    (shapes : ∀ {state : State} {n : Nat} {args : List Value},
      Image.readAll (Image.read? n state) args = some (rootImages roots) →
        ParametersShaped ctx state.heap input.declaration.params.toList args)
    {A : Type u} {a : A} (out : ObjectArgument a) (result : A) (agree : a = result)
    (source : ∀ state args entry,
      InitialLayout input.program ((rootImages roots).map Image.tree) state args →
      bindParams (model p) input.declaration.params.toList args (Model.enter state) = some entry →
        ∃ r t, Exec (model p) .empty entry input.code (.returned r t) ∧
          (Represent.image (Closing.Input.TreeCheck.fixedImage out.image)).holds
            (Model.leave state t) () r) :
    let machine := clightMemorySystem input.program input.treeRuntime input.function
    let forest := Forest.images (rootImages roots) (rootImages_fit roots)
    let calls := (Mixed.inputs input Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      sig forest ((List.length_map ..).trans ((List.length_map ..).trans arity))).atCalls
      fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n i, Image.Holds Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
          n y.2 i y.1 ∧ out.rep b i) ↔ b = result := by
  obtain ⟨n, fit⟩ := Image.fits_all (rootImages_fit roots)
  let forest := Forest.images (rootImages roots) (rootImages_fit roots)
  have len : forest.trees.length = input.declaration.params.toList.length :=
    (List.length_map ..).trans ((List.length_map ..).trans arity)
  have correct := Mixed.totalWith graph sig forest len (Closing.Input.TreeCheck.fixedImage out.image)
    () runs (by
      intro state args layout
      rw [objects]
      obtain ⟨_, _, _, _, _, _, laid⟩ := layout
      exact shapes (readAll_of_layout fit laid)) (by
      intro state args entry layout bound
      rw [objects] at bound
      exact source state args entry layout bound)
  refine ⟨correct.2, ?_⟩
  intro x hx y hy b
  obtain ⟨d, held⟩ := correct.1 () x hx y hy
  constructor
  · rintro ⟨_, _, seen, represented⟩
    exact (out.unique held seen represented).trans agree
  · rintro rfl
    exact ⟨_, _, held, agree ▸ out.given⟩

/-- Helper-call certificates retain the original map of non-void arguments.
Only the presentation of the generated header changes at the entry. -/
theorem reachedHeader (input : Input) (inline : input.inlineClosure = true)
    {p : Primitives} {pre : List Value → State → Prop}
    (runs : CountedReachedRuns (input.headerProgram inline) (fun _ _ => input.headerRuntime inline)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code pre) :
    CountedReachedRuns input.program (fun _ _ => input.treeRuntime)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code pre := by
  unfold Closing.Input.treeRuntime
  rw [input.program_eq_headerProgram inline]
  exact runs

/-- The traversal can finish with a fresh constructor or by invoking a
closed worker. The same shape check and caller layout cover both cases. -/
theorem checkedImage (input : Input) (p : Primitives) (ctx : ShapeContext)
    (graph : Mixed.Closed input)
    (runs : CountedReachedRuns input.program (fun _ _ => input.treeRuntime)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code
      (fun args s => ParametersShaped ctx s.heap input.declaration.params.toList args))
    (roots : List RootImage) (arity : roots.length = input.declaration.params.toList.length)
    (sig : Mixed.signature input (List.replicate roots.length none))
    (shapes : checks ctx input.declaration.params.toList (rootImages roots) = true)
    {A : Type u} {a : A} (out : ObjectArgument a) (result : A) (agree : a = result)
    (computed : ImageProof p input.declaration.params.toList
      (.images (rootImages roots) (rootImages_fit roots)) input.code out.image) :
    let machine := clightMemorySystem input.program input.treeRuntime input.function
    let forest := Forest.images (rootImages roots) (rootImages_fit roots)
    let calls := (Mixed.inputs input Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      sig forest ((List.length_map ..).trans ((List.length_map ..).trans arity))).atCalls
      fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n i, Image.Holds Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
          n y.2 i y.1 ∧ out.rep b i) ↔ b = result := by
  refine totalOfExecution input p ctx graph runs roots arity sig (parameters shapes) out result agree ?_
  intro state args entry layout bound
  exact ImageProof.exec (encoding := Closing.Input.TreeCheck.fixedImage out.image) (b := ())
    computed layout bound

/-- The checked nonrecursive branch supplies the source execution. -/
theorem total (input : Input) (p : Primitives) (ctx : ShapeContext)
    (graph : Mixed.Closed input)
    (runs : CountedReachedRuns input.program (fun _ _ => input.treeRuntime)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code
      (fun args s => ParametersShaped ctx s.heap input.declaration.params.toList args))
    (literals : p.literal = LiteralEvaluation RuntimeLimits.lean64)
    (roots : List RootImage) (arity : roots.length = input.declaration.params.toList.length)
    (sig : Mixed.signature input (List.replicate roots.length none))
    (shapes : checks ctx input.declaration.params.toList (rootImages roots) = true)
    {A : Type u} {a : A} (out : ObjectArgument a) (result : A) (agree : a = result)
    (fuel : Nat) (computed : result? fuel input.declaration.params.toList
      (rootImages roots) input.code = some out.image) :
    let machine := clightMemorySystem input.program input.treeRuntime input.function
    let forest := Forest.images (rootImages roots) (rootImages_fit roots)
    let calls := (Mixed.inputs input Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      sig forest ((List.length_map ..).trans ((List.length_map ..).trans arity))).atCalls
      fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n i, Image.Holds Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
          n y.2 i y.1 ∧ out.rep b i) ↔ b = result := by
  refine totalOfExecution input p ctx graph runs roots arity sig (parameters shapes) out result agree ?_
  obtain ⟨_, fit⟩ := Image.fits_all (rootImages_fit roots)
  intro state args entry layout bound
  exact run literals fit computed layout bound
end CertiLean.Source.Claim.Dispatch
