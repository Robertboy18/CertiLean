/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CheckedStartup
public import CertiLean.Tactic.Certify.Scalar.PushGraphs
public import CertiLean.Tactic.Certify.Scalar.Realize
public import CertiLean.Tactic.Certify.CheckedTable.Check
public import CertiLean.Tactic.Certify.CheckedTable.Startup

/-!
# Calling a checked array writer

The graph rules cover both already initialized files and files without
global reads. Every typed assignment must satisfy the same body check.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open Contract (floatArrayPushEntry)

/-- The operation cannot collide with a runtime primitive. -/
theorem distinct (op : Unit) : floatTable.name op ∉ CertiLean.Runtime.Primitives.tableNames :=
  (outside op).2

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}

/-- The scalar writer runs on each caller graph above any initialized
heap holding the verified file. The header capacity and permissions for
old arrays are explicit. New buffers get both from their allocation. -/
def WarmGraphs (file : CheckedTable.File input) (member : Closing.Input) : Prop :=
  ∀ gives (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) [floatArrayPushEntry] →
    ∀ value : Name → SourceValue, file.TypedCells value →
    ∀ codes reserved a state memory,
      HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved a state memory →
      (file.need.byteWrites = true → ByteStorage a state memory) →
      Storage .float a state memory →
      file.warm value reserved a memory →
      GraphCalls file.need.toRouteNeeds (RouteStrings input.program) codes reserved a.digits state
        input.program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
        ((source file value).closeCallsAt file.globals file.declarations)
        member.function member.declaration member.code

/-- Check all members at every well-typed choice of the stored values.
The call preserves these values when it builds the caller graph. -/
theorem warmGraphs
    (inline : input.inlineClosure = true)
    (layout : ∀ value, file.TypedCells value → file.Layout floatTable value)
    (bodies : ∀ value apply {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
      file.Bodies floatTable bindings value apply inline layers)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (found : member ∈ file.members)
    (reads : file.need.floats = true) (closed : file.need.closures = false)
    (linked : functionAt input.program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_push") = some floatArrayPushEntry.fundef) :
    WarmGraphs file member := by
  intro gives base runtime value typed codes reserved a state memory held bytes floats warm
  refine onGraphs (inline := inline) (layout value typed)
    (fun {rt g} => bodies value _) internal linked reads closed found runtime held
    (fun h => h) bytes floats ?_
  exact fun _ _ => Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm

/-- Check every array of the requested element width in the realized
source heap. Freed addresses have no payload to check. -/
def capacities (w : Nat) (s : CertiLean.Runtime.State) : Bool :=
  (List.range s.next).all fun q =>
    match (s.heap q).map CertiLean.Runtime.HeapObject.payload with
    | some (CertiLean.Runtime.Payload.scalarArray v _ c _) => w != v || decide (24 + v * c < 2 ^ 64)
    | _ => true

/-- The well-formed heap contains no object outside the checked prefix. -/
theorem fits_of_check {s : CertiLean.Runtime.State} {w : Nat}
    (wf : s.WellFormed RuntimeLimits.lean64) (ok : capacities w s = true) : Fits w s := by
  intro p o found n c xs eq
  have inside := List.all_eq_true.mp ok p (List.mem_range.mpr (wf.heapBelowNext p o found))
  simpa only [found, Option.map_some, eq, bne_self_eq_false, Bool.false_or,
    decide_eq_true_eq] using inside

/-- Every argument graph over the initialized source heap has a concrete
target representation supporting the writer. -/
def afterGraphs (file : CheckedTable.File input) (member : Closing.Input) : AfterCells :=
  fun value reserved a state memory =>
    ∀ gives (base : MpzGhost → Runtime.Interface),
      RouteRuntime input.program base (.tables gives) [floatArrayPushEntry] →
      ∀ codes,
      AfterCells.graphs file.need.toRouteNeeds codes input.program
        (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
        (fun vs => (source file vs).closeCallsAt file.globals file.declarations)
        member.function member.declaration member.code value reserved a state memory

/-- Use the filled tables of the original file. Replay supplies
the capacity bound. The reader chooses a representation with full buffers,
preserving the values and the reserved blocks of the actual initialization. -/
theorem WarmGraphs.afterTied (runs : WarmGraphs file member)
    (more : RouteConfig) (ids : ProjectionHeaderClight.Identifiers)
    (le : RouteConfig.Extends more file.need) :
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program ids noCode file.module.cells)
      (AfterCells.whenChecked (capacities 8) (afterGraphs file member)) := by
  refine CheckedTable.File.afterTied (file := file) le ?_
  intro value reserved world state memory typed held bytes warm checked gives base runtime codes
  obtain ⟨m, h, kept, storage, carry⟩ := writerImage (held codes)
    (fits_of_check (held codes).wellFormed checked)
  exact runs gives base runtime value typed codes reserved world state m h
    (fun on => carry (bytes on)) storage
    (Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm (.refl _) kept)

/-- Specialize the file checks to the source application relation and
construct the target heap from the caller graph at every code map. -/
theorem graphsOfFile (inline : input.inlineClosure = true)
    (layout : ∀ value, file.TypedCells value → file.Layout floatTable value)
    (bodies : ∀ value apply {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
      file.Bodies floatTable bindings value apply inline layers)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (found : member ∈ file.members)
    (reads : file.need.floats = true) (closed : file.need.closures = false)
    (linked : functionAt input.program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_push") = some floatArrayPushEntry.fundef)
    (statics : file.module.statics = []) (cells : file.module.cells = [])
    (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface)
    (runtime : RouteRuntime input.program base (.tables gives) [floatArrayPushEntry])
    (codes : Name → Value) :
    GraphRuns codes input.program
      (fun entry heap => base
        (MpzGhost.withMalloc entry heap).headed)
      ((source file (fun _ => .tagged 0)).closeCallsAt file.globals file.declarations)
      member.function member.declaration member.code := by
  refine graphRuns (inline := inline) (layout _ ?_) (fun {rt g} => bodies _ _)
    internal linked reads closed found statics cells gives base runtime codes
  intro entry present
  rw [cells] at present
  cases present

end CertiLean.Tactic.Certify.ScalarPush
