/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Union
public import CertiLean.Tactic.Certify.Built.CallbackGraphs

/-!
# Running callbacks from several certified files

`CallbackFile.of` takes the existing `certified_in` and `certifies_built` certificates for a
function and its C file. `CallbackFile.check` tests that the files agree and that every missing
callback named by a certificate is supplied by another entry. A file may provide more than one
entry.

`CallbackFile.program` constructs one program, its initial memory, a common map of code pointers
and a closed world with exactly the entry names and the functions their modules partially apply.
There is no recursion over the dependency graph. All its certificates are independent of the
world and `World.ofFiles` uses them at each callback depth.

When the entries read no closed terms, `CallbackFile.runGraphs` also constructs the C caller heap
and arguments and proves C returns for all terminating typed calls on every argument graph.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- An entry that a caller can put in a closure. The two certificates describe its own C file,
including the names `needs` for which the file still needs a callback from another file. -/
structure CallbackFile where
  input : Closing.Input
  root : RouteFunction
  need : RouteConfig
  needs : List Name
  certified : root.CertifiedIn input.file need
  built : root.CertifiesBuilt input.file need needs
  context : root.context = input.resolved.context input.runtime
  inline : input.inlineClosure = true
  known : ∀ ⦃entry⦄, entry ∈ root.contracts → entry ∈ Closing.mapContracts

namespace CallbackFile

/-- Use the two theorems of a certificate. The remaining fields are checks on its data. -/
abbrev of (input : Closing.Input) {root : RouteFunction} {need : RouteConfig} {needs : List Name}
    (certified : root.CertifiedIn input.file need)
    (built : root.CertifiesBuilt input.file need needs)
    (context : root.context = input.resolved.context input.runtime := by rfl)
    (inline : input.inlineClosure = true := by kernel_rfl)
    (known : ∀ ⦃entry⦄, entry ∈ root.contracts → entry ∈ Closing.mapContracts := by
      first | exact fun _ found => Closing.selectedContracts_subset found | known_contracts) :
    CallbackFile :=
  ⟨input, root, need, needs, certified, built, context, inline, known⟩

/-- All switches are available in a heap constructed by the graph route. -/
abbrev layout : RouteConfig := ⟨.all, true⟩

/-- Only a root or an independently certified partial application can supply a missing
callback. Two files that both need the same name cannot justify it for each other. -/
def provides (file : CallbackFile) : List Name :=
  file.root.declaration.name ::
    (modulePaps file.root.P).filter fun name => !file.needs.contains name

/-- Check the actual file inputs, then resolve the callbacks their certificates require. -/
noncomputable def check (files : List CallbackFile) : Bool :=
  (!files.isEmpty &&
    decide ((files.map input).Pairwise fun a b => a.agreeCheck b = true)) &&
  files.all fun file => file.needs.all (files.flatMap provides).contains

/-- Exactly the names permitted in the graph, including closures built by the modules. -/
def names (files : List CallbackFile) : List Name :=
  files.flatMap fun file => file.root.declaration.name :: modulePaps file.root.P

/-- The certified members of a file, with the same module and tables as its entry. -/
def Member (file : CallbackFile) (f : RouteFunction) : Prop :=
  ∃ fn decl code, f = { file.root with function := fn, declaration := decl, code } ∧
    (decl.name = file.root.declaration.name ∨ decl.name ∈ modulePaps file.root.P) ∧
    f.CertifiedIn file.input.file file.need

/-- Each root is included whether or not its own module builds its closures. -/
theorem root_mem (file : CallbackFile) : file.Member file.root :=
  ⟨_, _, _, rfl, .inl rfl, file.certified⟩

/-- Every offered name has a certificate in the file that offers it. -/
theorem provides_member {file : CallbackFile} {name : Name} (offered : name ∈ file.provides) :
    ∃ f, file.Member f ∧ f.declaration.name = name := by
  rcases List.mem_cons.mp offered with same | applied
  · exact ⟨_, file.root_mem, same.symm⟩
  obtain ⟨listed, own⟩ := List.mem_filter.mp applied
  obtain missing | ⟨fn, decl, code, rfl, cert⟩ := file.built.certified name listed
  · rw [List.contains_iff_mem.mpr missing] at own
    cases own
  · exact ⟨_, ⟨fn, decl, code, rfl, .inr listed, cert⟩, rfl⟩

/-- The program must have a file with a certificate for each missing callback. -/
theorem resolves {files : List CallbackFile} (ok : check files = true)
    {file : CallbackFile} (listed : file ∈ files)
    {name : Name} (required : name ∈ file.needs) :
    ∃ provider ∈ files, ∃ f, provider.Member f ∧ f.declaration.name = name := by
  have all := (Bool.and_eq_true_iff.mp ok).2
  have provided := List.all_eq_true.mp (List.all_eq_true.mp all file listed) name required
  obtain ⟨provider, inside, offered⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp provided)
  exact ⟨provider, inside, provides_member offered⟩

/-- The world contains each root and all certified functions the files partially apply.
A function of this world has the code map and tables of one of the entries. -/
structure Assembled (files : List CallbackFile) (gives : Source.Model.ForeignAnswers)
    (program : CheckedProgram)
    (initial : Memory.State) (codes : Name → Value)
    (w : HeaderWorld layout program (headerRouteBase (.tables gives) program)) : Prop where
  started : Global.initialMemory program.input = some initial
  roots : ∀ file ∈ files, program.input.Contains file.input.file ∧ w.functions file.root
  closed : w.Closed
  named : w.Named codes
  names_iff : ∀ name, w.Names name ↔ name ∈ names files
  members : ∀ ⦃f⦄, w.functions f → ∃ file ∈ files, file.Member f

/-- The input checks and the certificates suffice. This construction also works for entries
with closed terms. Their tables are still needed at the point of a call. -/
theorem program (files : List CallbackFile) (gives : Source.Model.ForeignAnswers)
    (ok : check files = true)
    (answers : ∀ file ∈ files, file.root.externs.on = true →
      Source.Model.Externs.tables gives = file.root.externs) :
    ∃ program initial codes w, Assembled files gives program initial codes w := by
  obtain ⟨nonempty, agree⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  have someFile : files.map input ≠ [] := by
    intro bad
    have none : files = [] := List.map_eq_nil_iff.mp bad
    rw [none] at nonempty
    cases nonempty
  obtain ⟨p, contains, starts, codes, named⟩ :=
    Closing.Input.exists_program (files.map input) someFile
      (List.forall_mem_map.mpr fun file _ => file.inline) (of_decide_eq_true agree)
  obtain ⟨initial, begun⟩ := id starts
  let entries := fun f => ∃ file ∈ files, file.Member f
  let w := World.ofFiles (more := layout) starts
    (RouteRuntime.base (asked := Closing.mapContracts) (externs := .tables gives)
      (fun _ => rfl) p (fun _ h => h)) rfl entries
    (by
      rintro _ ⟨file, listed, _, _, _, rfl, _⟩
      exact answers file listed)
    (by
      rintro _ ⟨file, listed, _, _, _, _, _, cert⟩
      exact ⟨_, _, cert, (contains _ (List.mem_map_of_mem listed)).upToLocals,
        ⟨RouteNeeds.all_extends _, fun _ => rfl⟩⟩)
    (by
      rintro _ ⟨file, _, _, _, _, rfl, _⟩
      exact file.known)
  have roots : ∀ file ∈ files, w.functions file.root :=
    fun file listed => ⟨file, listed, file.root_mem⟩
  have paps : ∀ file ∈ files, ∀ name ∈ modulePaps file.root.P, w.Names name := by
    intro file listed name applied
    obtain required | ⟨fn, decl, code, rfl, cert⟩ := file.built.certified name applied
    · obtain ⟨other, found, g, member, same⟩ := resolves ok listed required
      exact ⟨g, ⟨other, found, member⟩, same⟩
    · exact ⟨_, ⟨file, listed, fn, decl, code, rfl, .inr applied, cert⟩, rfl⟩
  refine ⟨p, initial, codes, w, begun, fun file listed =>
    ⟨contains _ (List.mem_map_of_mem listed), roots file listed⟩, ?_, ?_, ?_, fun _ m => m⟩
  · rintro _ ⟨file, listed, _, _, _, rfl, _⟩ name applied
    exact paps file listed name applied
  · rintro _ ⟨file, listed, _, _, _, rfl, _⟩
    exact file.context.symm ▸ named _ (List.mem_map_of_mem listed)
  · intro name
    rw [names, List.mem_flatMap]
    constructor
    · rintro ⟨_, ⟨file, listed, _, decl, _, rfl, isRoot, _⟩, rfl⟩
      exact ⟨file, listed, List.mem_cons.mpr isRoot⟩
    · rintro ⟨file, listed, found⟩
      rcases List.mem_cons.mp found with same | applied
      · exact ⟨_, roots file listed, same.symm⟩
      · exact paps file listed name applied

/-- For the empty starting heap, no entry or its module may use closed terms. -/
noncomputable def graphCheck (files : List CallbackFile) : Bool :=
  check files && files.all fun file => file.root.pointers.isEmpty && file.root.cells.isEmpty

/-- One program contains all files. All its certified callbacks run from the same C placement
of each caller graph. The caller chooses a graph by the names of functions in `files`. -/
def Runs (files : List CallbackFile) (gives : Source.Model.ForeignAnswers) : Prop :=
  ∃ p initial codes w, Assembled files gives p initial codes w ∧
    ∀ state, CallerGraph (fun name => name ∈ names files) codes state → ∀ digits : DigitTable,
      ∃ allocation memory, allocation.digits = digits ∧
        Memory.State.PreservesReservedBlocks initial.validBlock initial memory ∧
        HeapHeld .all codes True initial.validBlock allocation state memory ∧
        w.GraphRuns initial.validBlock allocation state memory

/-- Check a list of certificates, construct one program and prove all the calls in `Runs`.
The checks are on the files and the certificates. The caller supplies no code map, memory,
target words, casts or assumption on what callbacks do. -/
theorem runGraphs (files : List CallbackFile) (gives : Source.Model.ForeignAnswers)
    (ok : graphCheck files = true)
    (answers : ∀ file ∈ files, file.root.externs.on = true →
      Source.Model.Externs.tables gives = file.root.externs := by
      repeat' first
        | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
        | exact List.forall_mem_nil _
        | exact fun _ => rfl
        | exact fun on => absurd on Bool.false_ne_true) :
    Runs files gives := by
  obtain ⟨linked, clear⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p, initial, codes, w, assembled⟩ := program files gives linked answers
  refine ⟨p, initial, codes, w, assembled, ?_⟩
  intro state graph digits
  have same : (fun name => name ∈ names files) = w.Names :=
    funext fun name => propext (assembled.names_iff name).symm
  rw [same] at graph
  refine World.runGraphs assembled.closed assembled.named ?_ graph initial digits
  intro f member
  obtain ⟨file, listed, _, _, _, rfl, _⟩ := assembled.members member
  obtain ⟨noPointers, noCells⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp clear file listed)
  exact ⟨List.nil_of_isEmpty noPointers, List.nil_of_isEmpty noCells⟩

end CallbackFile

end CertiLean.EndToEnd
