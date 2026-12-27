/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.Closure.EveryWorld
public import CertiLean.EndToEnd.Union

/-!
# Linking a finite set of callback certificates

For each module, `certified_in` checks the function and `certifies_built`
checks the closures it builds, except for an explicit list of dependencies.
`Callback.check` resolves those names against the whole list at once.
Mutually recursive callbacks require no topological ordering.

`Callback.link` constructs a program and a closed world of its functions.
Callers still have to pass closures from that world and satisfy the memory
conditions of the functions they call.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The evidence for one function, including the C file in which it was checked. -/
structure Callback where
  input : Closing.Input
  fn : RouteFunction
  need : RouteConfig
  needs : List Name
  body : fn.CertifiedIn input.file need
  built : fn.CertifiesBuilt input.file need needs

namespace Callback

/-- Read the function, required memory invariants and dependencies from the two proofs. -/
def ofClaims (input : Closing.Input) {fn : RouteFunction} {need : RouteConfig} {needs : List Name}
    (body : fn.CertifiedIn input.file need) (built : fn.CertifiesBuilt input.file need needs) :
    Callback := ⟨input, fn, need, needs, body, built⟩

/-- Every dependency has a certificate. The same entry can serve any number of callers. -/
def check (cs : List Callback) : Bool :=
  cs.all fun c => c.needs.all fun name => cs.any fun d => d.fn.declaration.name == name

/-- Checking names suffices for the dependency premise of `World.exists_closed`. -/
theorem resolve {cs : List Callback} (ok : check cs = true) {c : Callback} (member : c ∈ cs)
    {name : Name} (required : name ∈ c.needs) :
    ∃ d ∈ cs, d.fn.declaration.name = name := by
  obtain ⟨d, found, same⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ok c member) name required)
  exact ⟨d, found, eq_of_beq same⟩

/-- Take the union of the memory invariants actually used by the functions. -/
def switches (cs : List Callback) : RouteConfig where
  drops := cs.any (·.need.drops)
  closures := cs.any (·.need.closures)
  tags := cs.any (·.need.tags)
  scalars := cs.any (·.need.scalars)
  arrays := cs.any (·.need.arrays)
  bytes := cs.any (·.need.bytes)
  writes := cs.any (·.need.writes)
  stringWrites := cs.any (·.need.stringWrites)
  floats := cs.any (·.need.floats)
  handles := cs.any (·.need.handles)
  cells := cs.any (·.need.cells)
  tasks := cs.any (·.need.tasks)
  byteWrites := cs.any (·.need.byteWrites)

/-- A common invariant has every component needed by each member. -/
theorem extends_of_mem {cs : List Callback} {c : Callback} (member : c ∈ cs) :
    (switches cs).Extends c.need := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals exact fun h => List.any_eq_true.mpr ⟨c, member, h⟩

/-- The common invariant is the least one that extends every certificate.
In particular linking adds no memory switch that all the callbacks omit. -/
theorem minimal {cs : List Callback} {more : RouteConfig}
    (all : ∀ c ∈ cs, more.Extends c.need) : more.Extends (switches cs) := by
  have enabled (p : RouteConfig → Bool)
      (lift : ∀ c ∈ cs, p c.need = true → p more = true) :
      cs.any (fun c => p c.need) = true → p more = true := by
    intro h
    obtain ⟨c, member, on⟩ := List.any_eq_true.mp h
    exact lift c member on
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact enabled (·.drops) fun c h => (all c h).drops
  · exact enabled (·.closures) fun c h => (all c h).closures
  · exact enabled (·.tags) fun c h => (all c h).tags
  · exact enabled (·.scalars) fun c h => (all c h).scalars
  · exact enabled (·.arrays) fun c h => (all c h).arrays
  · exact enabled (·.bytes) fun c h => (all c h).bytes
  · exact enabled (·.writes) fun c h => (all c h).writes
  · exact enabled (·.stringWrites) fun c h => (all c h).stringWrites
  · exact enabled (·.floats) fun c h => (all c h).floats
  · exact enabled (·.handles) fun c h => (all c h).handles
  · exact enabled (·.cells) fun c h => (all c h).cells
  · exact enabled (·.tasks) fun c h => (all c h).tasks
  · exact enabled (·.byteWrites) fun c h => (all c h).byteWrites

/-- Runtime contracts supplied by the certificates. -/
def contracts (cs : List Callback) : List Contract.Entry := cs.flatMap (·.fn.contracts)

/-- All the checked functions belong to a single closed world. The proof
uses the caller's program, including its choice of local names. -/
theorem world {cs : List Callback} (ok : check cs = true)
    {program : CheckedProgram} (starts : ∃ m, Global.initialMemory program.input = some m)
    (contains : ∀ c ∈ cs, program.input.ContainsUpToLocals c.input.file)
    {base : MpzGhost → Runtime.Interface} {externs : Source.Model.Externs}
    (runtime : RouteRuntime program base externs (contracts cs))
    (answers : ∀ c ∈ cs, c.fn.externs.on = true → externs = c.fn.externs)
    (tied : ((switches cs).drops || (switches cs).closures) = true) :
    ∃ w : HeaderWorld (switches cs) program base, w.Closed ∧
      ∀ c ∈ cs, w.functions c.fn ∧ ∀ name ∈ c.needs, w.Names name := by
  obtain ⟨w, closed, haveFn⟩ := World.exists_closed starts runtime tied
    (fun f => ∃ c ∈ cs, c.fn = f)
    (by rintro _ ⟨c, member, rfl⟩; exact answers c member)
    (by
      rintro _ ⟨c, member, rfl⟩
      refine ⟨_, _, _, c.body, c.built, contains c member, extends_of_mem member, ?_⟩
      intro name required
      obtain ⟨d, found, same⟩ := resolve ok member required
      exact ⟨d.fn, ⟨d, found, rfl⟩, same⟩)
    (by
      rintro _ ⟨c, member, rfl⟩ entry used
      exact List.mem_flatMap.mpr ⟨c, member, used⟩)
  refine ⟨w, closed, fun c member => ⟨haveFn ⟨c, member, rfl⟩, ?_⟩⟩
  intro name required
  obtain ⟨d, found, same⟩ := resolve ok member required
  exact ⟨d.fn, haveFn ⟨d, found, rfl⟩, same⟩

/-- A nonempty list with compatible C files gives a program with an initial
memory and a common code map. Its runtime uses the listed contracts and
the tables selected by `externs`. Every required callback is in the world. -/
theorem link (cs : List Callback) (nonempty : cs ≠ []) (ok : check cs = true)
    (inline : cs.all (·.input.inlineClosure) = true)
    (agree : cs.Pairwise fun a b => a.input.agreeCheck b.input = true)
    (externs : Source.Model.Externs)
    (answers : ∀ c ∈ cs, c.fn.externs.on = true → externs = c.fn.externs)
    (tied : ((switches cs).drops || (switches cs).closures) = true)
    (base : CheckedProgram → MpzGhost → Runtime.Interface :=
      headerRouteBaseAt (contracts cs) externs)
    (runtime : ∀ p, RouteRuntime p (base p) externs (contracts cs) := by
      exact RouteRuntime.least _ _) :
    ∃ program : CheckedProgram, (∃ m, Global.initialMemory program.input = some m) ∧
      (∀ c ∈ cs, program.input.Contains c.input.file) ∧
      (∃ codes, ∀ c ∈ cs, CodePointers program (c.input.resolved.context c.input.runtime) codes) ∧
      ∃ w : HeaderWorld (switches cs) program (base program),
        w.Closed ∧ ∀ c ∈ cs, w.functions c.fn ∧ ∀ name ∈ c.needs, w.Names name := by
  obtain ⟨program, contains, starts, codes, named⟩ := Closing.Input.exists_program (cs.map input)
    (by simpa using nonempty) (List.forall_mem_map.mpr (List.all_eq_true.mp inline))
    (List.pairwise_map.mpr agree)
  have haveFile := List.forall_mem_map.mp contains
  exact ⟨program, starts, haveFile, ⟨codes, List.forall_mem_map.mp named⟩,
    world ok starts (fun c member => (haveFile c member).upToLocals)
      (runtime program) answers tied⟩

end Callback
end CertiLean.EndToEnd
