/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.ReadKeeping

/-!
# A module of persistent reads and its calls

The closed calls of a module whose bodies read persistent statics and cells run the generated
functions only from the source states where their values are persistent: a body after owned reads
needs the tables persistent at its entry.

* `PersistentReadModule`: the premises of `CoveredReadModule` with bodies `PersistentReadReady` at
  every call relation and primitives that keep the uncounted objects.
* `PersistentReadModule.coveredCalls`: a closed call of such a module, of the name of a signature
  and from a state where the tables are persistent, has the outcome `CoveredCallAbove` when no value
  of the tables is an unboxed scalar, and a call
  of the name of a read keeps the state and returns its value. The body of a call runs under the
  calls from the states below the heap frontier that keep the uncounted objects of its entry
  (`Exec.keepsUncounted`), where the tables stay persistent, so the calls of the body keep the
  call contract at every state.

* `ReadModule persistent`: a `PersistentReadModule` when `persistent`, else a `CoveredReadModule`.
* `ReadCallRefines persistent`: the claim of the read routes at every caller state, where the values
  of the table are persistent and no unboxed scalars when `persistent`; `ReadModule.callRefines`:
  every signature of a `ReadModule persistent` has it at the table of the statics and the cells.

These hold for every program, module, table and run.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- A module `P` over `primitives` whose bodies read the persistent statics `pointers` and the
cells `cells` with the values `value`: the premises of `CoveredReadModule` with
`PersistentReadReady` bodies at every call relation, primitives that keep the uncounted
objects, and bodies without `del`. -/
structure PersistentReadModule (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure))
    (signatures : Name → Option (CountedSignature certified program runtime))
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue) :
    Prop where
  /-- The program is the one of the certificate. -/
  input_eq : program.input = certified.program
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- The parameters of every callee have distinct names. -/
  distinct :
    ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup
  /-- `above` passes to later worlds. -/
  transport : WarmTransport above
  /-- `above` passes to larger sets of reserved blocks. -/
  mono : WarmMono above
  /-- `above` places the statics and warms the cells at every callee. -/
  tables :
    ∀ name signature, signatures name = some signature →
      ∀ reserved allocation memory, above reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt signature.callee.directContext program.input
            reserved allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
            reserved allocation memory
  /-- The value of every cell has the IR type of its entry. -/
  valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1
  /-- A call of the name of a static keeps the state and returns its value. -/
  reads :
    ∀ entry ∈ pointers, ∀ {arguments state finalState result},
      primitives.call entry.1 arguments state finalState result →
        finalState = state ∧ result = value entry.1
  /-- A call of the name of a cell keeps the state and returns its value. -/
  onceReads :
    ∀ entry ∈ cells, ∀ {arguments state finalState result},
      primitives.call entry.1 arguments state finalState result →
        finalState = state ∧ result = value entry.1
  /-- No declaration of `P` has the name of a read. -/
  undeclared :
    ∀ d ∈ P, (∀ entry ∈ pointers, entry.1 ≠ d.name) ∧ ∀ entry ∈ cells, entry.1 ≠ d.name
  /-- The primitives keep every uncounted object uncounted. -/
  keep : primitives.KeepsUncounted
  /-- Every body is ready after persistent reads at its owned parameters, for every call relation
  and caller frame, with calls of the signatures. -/
  ready :
    ∀ name signature, signatures name = some signature → ∀ call frame headroom,
      PersistentReadReady certified program runtime projectionIds { primitives with call := call }
        signature.callee.directContext signature.callee.declaration.type
        signature.callee.lowered.function signatures frame headroom pointers cells
        (headroom + signature.cost)
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow))
          (signature.callee.declaration.params.toList.map (·.fvarId)))
        signature.callee.code
  /-- No body of `P` has a `del`. -/
  delFree : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body

/-- **The closed calls of a persistent read module run from the states where the tables are
persistent, for all programs.** For a `PersistentReadModule` `P`, a closed call of `P` over
`primitives.call` of the name of a signature, from a state in whose heap the value of every entry
of `pointers` and `cells` is persistent, has the outcome `CoveredCallAbove above` of the signature
when no value of `pointers` or `cells` is an unboxed scalar (`unscalar`: a read local of object type
holds a boxed value), and a call of the name of a read keeps the state and returns its value. By
`Source.closedCall_induction`: the body of a declaration, which has no `del`, runs under the calls
of its body from the states below the heap frontier that keep the uncounted objects of its entry
(`Exec.keepsUncounted`, with the primitives of `Primitives.KeepsUncounted.closedCall`); the tables
are persistent in each of them (`State.Persistent.of_keeps`), so they have the outcome
`CoveredCallAbove`, keep the call contract (`CoveredCallRunsAbove.of_calls`) and run from the
states where the tables are persistent (`CoveredCallRunsAboveWith.of_calls`). The target half of
the call is `PersistentReadReady.countedClightCallReturnAboveWith` and its source half
`PersistentReadReady.returns`. -/
theorem PersistentReadModule.coveredCalls
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (module :
      PersistentReadModule above projectionIds primitives P signatures pointers cells value)
    (unscalar :
      (∀ entry ∈ pointers, ∀ scalar, value entry.1 ≠ .scalar scalar) ∧
        ∀ entry ∈ cells, ∀ scalar, value entry.1 ≠ .scalar scalar)
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ signature : CountedSignature certified program runtime,
        signatures name = some signature →
          (∀ entry ∈ pointers, state.Persistent (value entry.1)) ∧
            (∀ entry ∈ cells, state.Persistent (value entry.1)) →
          CoveredCallAbove above projectionIds signature values state finalState result) ∧
      ((∃ entry ∈ pointers, entry.1 = name) ∨ (∃ entry ∈ cells, entry.1 = name) →
        finalState = state ∧ result = value name) := by
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      (∀ signature : CountedSignature certified program runtime,
          signatures name = some signature →
            (∀ entry ∈ pointers, state.Persistent (value entry.1)) ∧
              (∀ entry ∈ cells, state.Persistent (value entry.1)) →
            CoveredCallAbove above projectionIds signature values state finalState result) ∧
        ((∃ entry ∈ pointers, entry.1 = name) ∨ (∃ entry ∈ cells, entry.1 = name) →
          finalState = state ∧ result = value name))
    ?_ ?_ call
  · intro name values state finalState result primitive
    refine ⟨fun signature signature_eq => ?_, ?_⟩
    · rw [module.primitive _ _ _ _ _ primitive] at signature_eq
      cases signature_eq
    · rintro (⟨entry, member, rfl⟩ | ⟨entry, member, rfl⟩)
      · exact module.reads entry member primitive
      · exact module.onceReads entry member primitive
  · intro R closed inner d member body valueEq values state entryState result bodyState binding
      execution
    refine ⟨fun signature signature_eq persistent => ?_, ?_⟩
    · obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
      have code_eq : DeclValue.code body = .code signature.callee.code :=
        valueEq.symm.trans signature.callee.value
      injection code_eq with body_eq
      subst body_eq
      have heap_eq : entryState.heap = state.heap :=
        (CertiLean.Runtime.State.heap_next_of_bindParams binding).1
      have next_eq : entryState.next = state.next :=
        (CertiLean.Runtime.State.heap_next_of_bindParams binding).2
      have keepsEntry : ∀ {read : CertiLean.Runtime.Value}, state.Persistent read →
          entryState.Persistent read := fun persistent =>
        persistent.of_keeps fun _ object lookup uncounted =>
          ⟨object, by rw [heap_eq]; exact lookup, uncounted⟩
      have entryPersistent :
          (∀ entry ∈ pointers, entryState.Persistent (value entry.1)) ∧
            ∀ entry ∈ cells, entryState.Persistent (value entry.1) :=
        ⟨fun entry member => keepsEntry (persistent.1 entry member),
          fun entry member => keepsEntry (persistent.2 entry member)⟩
      let kept : Source.CallRel (Runtime.model primitives) := fun name values later after result =>
        (later.HeapBelowNext ∧ entryState.KeepsUncounted later) ∧ R name values later after result
      have runs :
          CoveredCallRunsAbove above program runtime projectionIds { primitives with call := kept }
            signatures :=
        CoveredCallRunsAbove.of_calls fun signature_eq call =>
          (inner _ _ _ _ _ call.2).1 _ signature_eq
            ⟨fun entry member => (entryPersistent.1 entry member).of_keeps call.1.2,
              fun entry member => (entryPersistent.2 entry member).of_keeps call.1.2⟩
      have reads :
          ∀ entry ∈ pointers, ∀ {arguments state finalState result},
            kept entry.1 arguments state finalState result →
              finalState = state ∧ result = value entry.1 :=
        fun entry member {_ _ _ _} call =>
          (inner _ _ _ _ _ call.2).2 (Or.inl ⟨entry, member, rfl⟩)
      have onceReads :
          ∀ entry ∈ cells, ∀ {arguments state finalState result},
            kept entry.1 arguments state finalState result →
              finalState = state ∧ result = value entry.1 :=
        fun entry member {_ _ _ _} call =>
          (inner _ _ _ _ _ call.2).2 (Or.inr ⟨entry, member, rfl⟩)
      have bound :
          bindParams (Runtime.model { primitives with call := kept })
              signature.callee.declaration.params.toList values (Source.Model.enter state) =
            some entryState :=
        (Source.bindParams_withCall (rt := Runtime.model primitives) kept _ _ _).trans binding
      have bodyKeeps :
          CertiLean.Runtime.Primitives.KeepsUncounted { primitives with call := R } :=
        { module.keep with
          call := fun call => (module.keep.closedCall module.delFree).call
            (closed _ _ _ _ _ call) }
      refine ⟨fun _ => rfl, fun frame entry scope allocated => ?_⟩
      have restricted :
          Exec (Runtime.model { primitives with call := kept }) .empty entryState
            signature.callee.code (.returned result bodyState) :=
        (CertiLean.Exec.keepsUncounted bodyKeeps execution (module.delFree _ member _ valueEq)
            CertiLean.JoinEnv.empty_delFree fun address object lookup => by
            rw [heap_eq] at lookup
            rw [next_eq]
            exact entry.below address object lookup).2 kept
          fun _ _ _ _ _ below keeps call => And.intro (And.intro below keeps) call
      have fact := CoveredFact.bindParams (module.distinct _ _ signature_eq) bound entry scope
      refine ⟨fun typed headroom bounded => ?_, fun headroom fits boxedArguments bounded => ?_⟩
      · exact PersistentReadReady.countedClightCallReturnAboveWith
          (primitives := { primitives with call := kept })
          (fun call => (module.keep.closedCall module.delFree).call (closed _ _ _ _ _ call.2))
          (CoveredCallRunsAboveWith.of_calls
            (fun signature_eq persists call => (inner _ _ _ _ _ call.2).1 _ signature_eq persists)
            runs.contract)
          signature.callee (module.ready _ signature signature_eq kept frame headroom) bounded
          module.input_eq signature.baseContext_eq module.transport module.mono
          (module.tables _ signature signature_eq) reads module.valueTyped onceReads typed bound
          fact persistent restricted
      · obtain ⟨returned, children, cascade, fits', boxedResult⟩ :=
          (module.ready _ signature signature_eq kept frame headroom).returns runs.contract
            (fun call => (module.keep.closedCall module.delFree).call (closed _ _ _ _ _ call.2))
            reads unscalar onceReads fact
            (ObjectLocalsBoxed.bindParams (module.distinct _ _ signature_eq)
              signature.callee.parameterTypes
              (fun _ member => (CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
              boxedArguments bound)
            entryPersistent (fits.of_heap_eq heap_eq) bounded restricted
        exact ⟨⟨CertiLean.Source.Ownership.Invariant.Rel.refl _, returned.below,
          returned.covers, returned.live⟩, children, cascade, fits', boxedResult⟩
    · rintro (⟨entry, mem, read_eq⟩ | ⟨entry, mem, read_eq⟩)
      · exact absurd read_eq ((module.undeclared d member).1 entry mem)
      · exact absurd read_eq ((module.undeclared d member).2 entry mem)

/-- A module of reads of the kind `persistent`: a `PersistentReadModule` (owned reads of persistent
statics) when `persistent`, else a `CoveredReadModule` (borrowed reads). -/
def ReadModule (persistent : Bool)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure))
    (signatures : Name → Option (CountedSignature certified program runtime))
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue) :
    Prop :=
  bif persistent then
    PersistentReadModule above projectionIds primitives P signatures pointers cells value
  else CoveredReadModule above projectionIds primitives P signatures pointers cells value

/-- A read module of borrowed reads is a `CoveredReadModule` (`ReadModule` at `false`). -/
theorem ReadModule.covered {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (module : ReadModule false above projectionIds primitives P signatures pointers cells value) :
    CoveredReadModule above projectionIds primitives P signatures pointers cells value :=
  module

/-- **The claim of the read routes at every caller state (compiler IR → C refinement under `above`).** For the
name `name` of the module `P` over `primitives` at the counted signature `signature`: every closed
call of `P` of the name on `values` from a source state `state`, where every value of the table
`pointers` is persistent and no unboxed scalar when `persistent`, has the outcome
`CoveredCallAbove above`: from every
caller world related to `state` in which `above` holds, the call of the generated function returns
a value related to the source result in a later world, and the source invariants pass to the final
state. -/
def ReadCallRefines (persistent : Bool)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (value : Name → SourceValue) (name : Name)
    (signature : CountedSignature certified program runtime) : Prop :=
  ∀ {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value},
    Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
      Source.Model.leave name values state finalState result →
    (persistent = true → ∀ entry ∈ pointers,
      state.Persistent (value entry.1) ∧ ∀ scalar, value entry.1 ≠ .scalar scalar) →
    CoveredCallAbove above projectionIds signature values state finalState result

/-- **Every signature of a read module has the claim of the read routes, for all programs.** For
a `ReadModule persistent` and a name that `signatures` maps to `signature`, `ReadCallRefines
persistent` holds at the names and identifiers of the statics `pointers` and of the slots of the
cells `cells`: `CoveredReadModule.coveredCalls` or `PersistentReadModule.coveredCalls`. -/
theorem ReadModule.callRefines {persistent : Bool}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (module :
      ReadModule persistent above projectionIds primitives P signatures pointers cells value)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) :
    ReadCallRefines persistent above projectionIds primitives P
      (pointers ++ cells.map fun entry => (entry.1, entry.2.2.1)) value name signature := by
  cases persistent
  · exact fun call _ => (CoveredReadModule.coveredCalls module call).1 signature signature_eq
  · exact fun call persistentValues =>
      (PersistentReadModule.coveredCalls module
        ⟨fun entry member => (persistentValues rfl entry (List.mem_append_left _ member)).2,
          fun entry member => (persistentValues rfl _ (List.mem_append_right _
            (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2.1)) member))).2⟩
        call).1 signature signature_eq
        ⟨fun entry member => (persistentValues rfl entry (List.mem_append_left _ member)).1,
          fun entry member => (persistentValues rfl _ (List.mem_append_right _
            (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2.1)) member))).1⟩

end CertiLean.CompCert.V318.Concrete.Runtime
