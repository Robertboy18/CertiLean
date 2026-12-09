/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Call.Module
import LeanCodegen.Simulation.Concrete.Call.Rows

/-!
# Calls of the header-row externs

A full application of an extern with a header row (`Source.rowOf?`: the integer and `Bool`
functions that `lean.h` defines as static inline functions) is the step `Source.Model.Prim.row`
of the source model: it keeps the state and returns `Row.eval` of the row on the decoded
arguments (`Source.Model.rowCall?`). This file runs that step on Clight, from the table bodies of
`Call.Rows` (`rowBodyOf?`, each with its header theorem `RowComputes`, through
`Computes.callReturn`), for every row, every program, runtime and argument values:

* `computes_of_rowCall?`: arguments related to the source arguments of a row call compute
  (`Computes`) a value related to the source result in every world.
* `ClightCallRun.of_computes`: a source call that keeps the state and whose related arguments
  compute a related result has a `ClightCallRun`.
* `clightCallRun_of_rowCall?`: every source row call has a `ClightCallRun` of the function of its
  table body.
* `headerFunctions ident`: the map of every header-row extern to the function of its table body
  over the naming `ident` of the C names, and `callsRefine_prim`: the modeled externs
  `Source.Model.prim` refine (`CallsRefine`) over it for every module that declares no header-row
  extern.
* `linkFunctions functions ident`: the functions `functions` of a module with
  the header functions at the names it does not map, and `callsRefine_linkFunctions`: the
  modeled extern calls of names that `functions` does not map refine over it.
* `HeaderLink name function`: `function` is the function of the table body of `name` over some
  injective naming of its C names, and `callsRefine_rows`: the modeled externs refine over the
  lookup of a list of such links (the table bodies a lowered file defines, each over its own
  naming).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Header

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.Runtime.Header.Inline

/-- A target value related (in a world `allocation`) to an unboxed scalar with a word of kind
`kind` is the Clight value of the word (`scalarValue`). -/
theorem value_of_word? {allocation : BlockAllocation} {kind : Source.ScalarKind}
    {s : LeanCodegen.Runtime.Scalar} {w : kind.Word} {v : Value}
    (decoded : kind.word? s = some w) (related : allocation.ValueRelation (.scalar s) v) :
    v = scalarValue kind w := by
  obtain ⟨representation, -⟩ := related
  cases representation <;> cases kind <;>
    simp only [Source.ScalarKind.word?, reduceCtorEq, Option.some.injEq] at decoded <;>
    subst decoded <;> rfl

/-- Target values related to source arguments with words of the kinds `kinds` are the Clight
values of the words (`scalarValues`). -/
theorem argumentValues_of_words? {allocation : BlockAllocation} :
    ∀ {kinds : List Source.ScalarKind} {arguments : List LeanCodegen.Runtime.Value}
      {words : Source.ScalarKind.Words kinds} {argumentValues : List Value},
      Source.ScalarKind.words? kinds arguments = some words →
      allocation.ArgumentsRelation arguments argumentValues →
        argumentValues = scalarValues kinds words
  | [], [], _, _, _, related => by
      cases related
      rfl
  | [], _ :: _, _, _, decoded, _ => by simp [Source.ScalarKind.words?] at decoded
  | _ :: _, [], _, _, decoded, _ => by simp [Source.ScalarKind.words?] at decoded
  | _ :: _, .tagged _ :: _, _, _, decoded, _ => by simp [Source.ScalarKind.words?] at decoded
  | _ :: _, .heap _ :: _, _, _, decoded, _ => by simp [Source.ScalarKind.words?] at decoded
  | _ :: _, .scalar _ :: _, _, _, decoded, .cons head tail => by
      obtain ⟨w, decodedHead, decoded⟩ := Option.bind_eq_some_iff.1 decoded
      obtain ⟨ws, decodedTail, rfl⟩ := Option.map_eq_some_iff.1 decoded
      rw [value_of_word? decodedHead head, argumentValues_of_words? decodedTail tail]
      rfl

/-- The unboxed scalar of a word is related in every world to the Clight value of the word. -/
theorem scalarValue_related (allocation : BlockAllocation) (kind : Source.ScalarKind)
    (w : kind.Word) : allocation.ValueRelation (.scalar (kind.scalar w)) (scalarValue kind w) := by
  cases kind
  · exact ⟨.uint8 w, trivial⟩
  · exact ⟨.uint16 w, trivial⟩
  · exact ⟨.uint32 w, trivial⟩
  · exact ⟨.uint64 w, trivial⟩
  · exact ⟨.usize w, trivial⟩

/-- **The header theorems at the source arguments.** For a name with the table body `body`,
every injective naming `ident` of the C names, argument values related (in
a world `allocation`) to arguments on which the row call of the name (`Source.Model.rowCall?`)
has the result `result` make the function of the body compute (`Computes`) a value related to
`result` in every world. The naming must be injective (`Function.Injective ident`), not only give
the two parameters distinct identifiers: the bodies of the signed comparisons also name the
temporaries `lhs` and `rhs`. certify supplies the LP64 naming
`LP64ClightContext.sourceIdentifier` and `LP64ClightContext.sourceIdentifier_injective`. -/
theorem computes_of_rowCall?
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {name : Name}
    {body : RowBody}
    (found : rowBodyOf? name = some body)
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    {arguments : List LeanCodegen.Runtime.Value}
    {result : LeanCodegen.Runtime.Value}
    (call : Source.Model.rowCall? name arguments = some result)
    {allocation : BlockAllocation}
    {argumentValues : List Value}
    (related : allocation.ArgumentsRelation arguments argumentValues) :
    ∃ v, Computes program runtime (body.function ident) argumentValues v ∧
      ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v := by
  obtain ⟨row, words, w, named, decoded, evaluated, rfl⟩ := Source.Model.rowCall?_eq_some call
  rw [rowOf?_of_rowBodyOf? found] at named
  obtain rfl := Option.some.inj named
  obtain rfl := argumentValues_of_words? decoded related
  exact ⟨_, body.computes program runtime ident injective words w evaluated,
    fun laterAllocation => scalarValue_related laterAllocation _ _⟩

/-- **A computing call is a Clight call run.** A source call from `state` back to `state` with
result `result` satisfying `resultTyped`, such that argument values related to `arguments` (in
any world) make `function` compute (`Computes`) a value related to `result` in every world, has
a `ClightCallRun` of `function`: the call returns to the caller's frame in a memory that
preserves every block of the calling memory. -/
theorem ClightCallRun.of_computes
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function}
    {resultTyped : LeanCodegen.Runtime.Value → Prop}
    {arguments : List LeanCodegen.Runtime.Value}
    {state : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (computes :
      ∀ (allocation : BlockAllocation) (argumentValues : List Value),
        allocation.ArgumentsRelation arguments argumentValues →
          ∃ v, Computes program runtime function argumentValues v ∧
            ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v)
    (typed : resultTyped result) :
    ClightCallRun program runtime projectionIds function resultTyped arguments state state
      result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation reservedValid argumentsRelation _casted
  obtain ⟨v, run, related⟩ := computes allocation argumentValues argumentsRelation
  obtain ⟨finalMemory, preservation, steps⟩ := run.callReturn memory
  obtain ⟨traces, steps⟩ := steps caller temporary callerLocals callerTemps continuation
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ := relation.preserveTarget preservation
  exact ⟨v, finalMemory, laterAllocation, traces, steps, extension,
    preservation.preservesReservedBlocks reservedValid, laterRelation, related laterAllocation,
    typed⟩

/-- Every source row call of the extern `name` with the table body `body`
(`Source.Model.rowCall?`) from `state` has a `ClightCallRun` of the function of the body, back to
`state`, for every injective naming `ident` of the C names and result predicate that the result
satisfies. -/
theorem clightCallRun_of_rowCall?
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {name : Name}
    {body : RowBody}
    (found : rowBodyOf? name = some body)
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    {resultTyped : LeanCodegen.Runtime.Value → Prop}
    {arguments : List LeanCodegen.Runtime.Value}
    {state : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (call : Source.Model.rowCall? name arguments = some result)
    (typed : resultTyped result) :
    ClightCallRun program runtime projectionIds (body.function ident)
      resultTyped arguments state state result :=
  ClightCallRun.of_computes
    (fun _ _ related => computes_of_rowCall? found injective call related) typed

/-- The Clight functions of the header-row externs: each name with a table body (`rowBodyOf?`)
maps to the function of its body, and no other name maps to a function. -/
def headerFunctions (ident : String → Clight.Ident) : Name → Option Clight.Function :=
  fun name => (rowBodyOf? name).map (·.function ident)

/-- A step of the modeled externs (`Source.Model.Prim`) of a name with a header row keeps the
state and is the source row call of the name (`Source.Model.rowCall?`). -/
theorem Prim.rowCall?
    {name : Name}
    {row : Source.Row}
    (named : Source.rowOf? name = some row)
    {arguments : List LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (call : Source.Model.Prim name arguments state finalState result) :
    finalState = state ∧ Source.Model.rowCall? name arguments = some result := by
  cases call with
  | row call => exact ⟨rfl, call⟩
  | cAlias canonical ne _ =>
      exact absurd (Source.rowOf?_mem named) (Source.not_mem_rowNames_of_mem_externNames _
        ((Source.eq_or_mem_of_canonical canonical).resolve_left ne))
  | uintToNat kindNamed =>
      exact absurd (Source.rowOf?_mem named) (Source.Model.narrowToNatNames_facts _
        (Source.ScalarKind.mem_narrowToNatNames kindNamed)).2.2
  | uintOfNat kindNamed =>
      exact absurd (Source.rowOf?_mem named) (Source.Model.ofNatNames_facts _
        (Source.ScalarKind.ofNatName_mem kindNamed)).2.2.1
  | intOfInt kindNamed =>
      exact absurd (Source.rowOf?_mem named) (Source.Model.ofIntNames_facts _
        (Source.ScalarKind.ofIntName_mem kindNamed)).2.2.1
  | uintOfBitVec kindNamed =>
      exact absurd (Source.rowOf?_mem named) (Source.Model.ofBitVecNames_facts _
        (Source.ScalarKind.ofBitVecName_mem kindNamed)).2.2.1
  | intArith =>
      exact absurd (Source.rowOf?_mem named) (Source.Model.IntOp.facts ‹Source.Model.IntOp›).2.2.1
  | _ =>
      -- the step's name is in `externNames` (by its index, as in
      -- `Source.Model.Prim.of_rowCall?`), so it has no header row: no `decide` of `Name` equality
      -- against every row name
      exact absurd (Source.rowOf?_mem named)
        (Source.not_mem_rowNames_of_mem_externNames _ (by mem_by_index))

/-- **The header-row externs refine.** For every injective naming `ident` of the C names and every
module `P` that declares no header-row extern, the modeled externs
(`Source.Model.prim`) refine (`CallsRefine`) over `headerFunctions ident`: a
call of a header-row extern keeps the state, and `clightCallRun_of_rowCall?` runs it on Clight
from the header theorems. -/
theorem callsRefine_prim
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    (undeclared : ∀ d ∈ P, Source.rowOf? d.name = none) :
    CallsRefine program runtime projectionIds P (headerFunctions ident)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  obtain ⟨body, found, rfl⟩ := Option.map_eq_some_iff.1 mapped
  have named := rowOf?_of_rowBodyOf? found
  obtain ⟨rfl, rowCall⟩ := Prim.rowCall? named call
  refine ⟨fun _ => rfl, clightCallRun_of_rowCall? found injective rowCall ?_⟩
  rintro ⟨d, member, rfl⟩
  rw [undeclared d member] at named
  cases named

/-- The Clight functions of a module linked with those of the header-row externs: a name that
`functions` maps keeps its function, and every other name maps to the function of its table body
(`headerFunctions ident`), if it has one. -/
def linkFunctions (functions : Name → Option Clight.Function)
    (ident : String → Clight.Ident) : Name → Option Clight.Function :=
  fun name => (functions name).or (headerFunctions ident name)

/-- `linkFunctions` keeps every function of `functions`. -/
theorem linkFunctions_of_eq_some {functions : Name → Option Clight.Function}
    {ident : String → Clight.Ident} {name : Name} {function : Clight.Function}
    (mapped : functions name = some function) :
    linkFunctions functions ident name = some function := by
  simp only [linkFunctions, mapped, Option.some_or]

/-- A name that `functions` does not map has its header function in `linkFunctions`. -/
theorem linkFunctions_of_eq_none {functions : Name → Option Clight.Function}
    {ident : String → Clight.Ident} {name : Name} (unmapped : functions name = none) :
    linkFunctions functions ident name =
      headerFunctions ident name := by
  simp only [linkFunctions, unmapped, Option.none_or]

/-- **The header-row externs refine over the functions of a module linked with the header
functions.** For every injective naming `ident` of the C names, every module `P` that declares
no header-row extern (`undeclared`), every function map `functions` and every call relation
`calls` whose calls are modeled extern steps (`Source.Model.Prim`, `modeled`) of names
that `functions` does not map (`unmapped`), the typed calls of `calls` refine (`CallsRefine`)
over `linkFunctions functions ident`: `CallsRefine.or` of
`CallsRefine.of_eq_none` over `functions` and `callsRefine_prim` over the header functions. -/
theorem callsRefine_linkFunctions
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List LeanCodegen.Runtime.Value → LeanCodegen.Runtime.State →
        LeanCodegen.Runtime.State → LeanCodegen.Runtime.Value → Prop}
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    (undeclared : ∀ d ∈ P, Source.rowOf? d.name = none)
    (modeled :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (unmapped :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result → functions name = none) :
    CallsRefine program runtime projectionIds P (linkFunctions functions ident)
      calls :=
  CallsRefine.or (CallsRefine.of_eq_none unmapped)
    ((callsRefine_prim program runtime projectionIds injective undeclared).mono
      modeled)

/-- `HeaderLink name function`: the extern `name` has a table body `body` (`rowBodyOf?`), and
`function` is the Clight function of that body over an injective naming `ident` of its C names by
Clight identifiers. -/
def HeaderLink (name : Name) (function : Clight.Function) : Prop :=
  ∃ body ident, rowBodyOf? name = some body ∧ Function.Injective ident ∧
    function = body.function ident

/-- `function` is linked to `name` when `headerFunctions ident` maps `name` to it over an injective
naming `ident`. -/
theorem HeaderLink.of_headerFunctions {name : Name} {function : Clight.Function}
    {ident : String → Clight.Ident} (injective : Function.Injective ident)
    (found : headerFunctions ident name = some function) :
    HeaderLink name function := by
  obtain ⟨body, bodyFound, rfl⟩ := Option.map_eq_some_iff.1 found
  exact ⟨body, ident, bodyFound, injective, rfl⟩

/-- No link of the empty list. -/
theorem headerLinks_nil : ∀ link ∈ ([] : List (Name × Clight.Function)), HeaderLink link.1 link.2 :=
  fun _ member => nomatch member

/-- The links of `(name, function) :: links` when `function` is linked to `name` and each link of
`links` holds. -/
theorem headerLinks_cons {name : Name} {function : Clight.Function}
    {links : List (Name × Clight.Function)} (head : HeaderLink name function)
    (tail : ∀ link ∈ links, HeaderLink link.1 link.2) :
    ∀ link ∈ (name, function) :: links, HeaderLink link.1 link.2 :=
  List.forall_mem_cons.2 ⟨head, tail⟩

/-- **The header-row externs refine over a list of linked functions.** For every list `links` of
names and Clight functions in which each function is the function of the table body of its name
over an injective naming (`HeaderLink`), and every module `P` that declares no header-row extern,
the modeled externs (`Source.Model.prim`) refine (`CallsRefine`) over the lookup of `links`:
a call of a linked name keeps the state, and `clightCallRun_of_rowCall?` runs it on Clight from
the `RowComputes` theorem of its body. Unlike `callsRefine_prim`, the naming may differ from
function to function. -/
theorem callsRefine_rows
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, HeaderLink link.1 link.2)
    (undeclared : ∀ d ∈ P, Source.rowOf? d.name = none) :
    CallsRefine program runtime projectionIds P (fun name => links.lookup name)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
  obtain ⟨body, ident, found, injective, rfl⟩ :=
    linked (name, function) (List.mem_append_right before List.mem_cons_self)
  have named := rowOf?_of_rowBodyOf? found
  obtain ⟨rfl, rowCall⟩ := Prim.rowCall? named call
  refine ⟨fun _ => rfl, clightCallRun_of_rowCall? found injective rowCall ?_⟩
  rintro ⟨d, member, rfl⟩
  rw [undeclared d member] at named
  cases named

end LeanCodegen.CompCert.V318.Concrete.Runtime.Header
