/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Check
public import CertiLean.Tactic.Certify.CheckedTable.Applications

/-!
# Running a checked file over the streams of the calling thread

The file's unmodified calls, including those to the string tables, still
use the ordinary contracts. The three getters additionally have the current
thread's fixed slots. The code of all applications must satisfy the standard
counted callback premise at the chosen nesting depth. In particular, the
callee loaded from a stream must be available in the linked program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean CertiLean.EndToEnd

variable {roots : StreamChannel → SourceAddress} {slots : StreamChannel → Block}
  {input : Closing.Input} {file : CheckedTable.File input} {value : Name → SourceValue}
  {used : StreamChannel → Bool} {gives : Source.Model.ForeignAnswers}
  {codes : Name → Value} {baseRuntime : MpzGhost → Runtime.Interface}
  {calls : SourceCalls} {depth : Nat} {inline : input.inlineClosure = true}
  {initial : BlockAllocation} {heap : CertiLean.Runtime.Heap}

/-- No call of the ordinary primitive model, including its warm reads, has
the name of any getter in an accepted layout. -/
theorem separate (layout : file.Layout (StreamChannel.table roots) value)
    {apply : CheckedTable.Application} (ch : StreamChannel) (args s t v) :
    ¬ ((file.base value apply).withPartialApply file.globals).call ch.name args s t v := by
  intro called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    (StreamChannel.table roots |>.name ch) args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh ch)] at called
  exact Source.Model.Prim.not_of_not_mem (outside ch).1 called

/-- Run a checked member, allowing callbacks from any source, including
a redirected stream. The callbacks apply to exactly the missing arguments.
The placement and runtime contracts keep the same slot for every getter
in the invocation. No caller supplies a proof of any getter or file body
execution on the C side. -/
theorem runMember
    (layout : file.Layout (StreamChannel.table roots) value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (StreamChannel.table roots) (bindings slots used) value
        (MatchedApplyClosure calls) inline layers)
    (runtime : RouteRuntime input.program baseRuntime (.tables gives) (entries slots))
    (tables : TablesUnit file.need input.program (input.resolved.context input.runtime).functionInfo
      file.excluded)
    (ordinary : Closing.Input.declaresTable (input :: file.members) = false)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (callbacks : file.Callbacks value baseRuntime codes calls depth)
    (held : Placed roots slots initial) (linked : Linked input.program slots used)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need
        (nestedRouteBase input.program baseRuntime (depth + 1))
        (file.source (StreamChannel.table roots) value (MatchedApplyClosure calls) gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) initial heap
        args s bound result final := by
  have layers := RouteLayers.nested runtime.layers (depth + 1)
    (MpzGhost.withMalloc initial heap).headed
  have ready : ExternsUnit gives file.need (nestedRouteBase input.program baseRuntime (depth + 1))
      input file.members file.excluded :=
    ⟨nestedRouteBase_contracts (runtime.tables rfl) _, nestedRouteBase_contracts (runtime.arrays rfl) _,
      tables, ordinary⟩
  exact CheckedTable.File.run layout (bodies layers)
    (keepsInPlace (CheckedTable.File.inPlace callbacks) roots)
    ready (layout.internal internal ordinary)
    (fun _ => bindings_refine (MpzGhost.withMalloc_framed initial heap).headed held
      (nestedRouteBase_contracts runtime.contracts _ _) (separate layout) input.contains.nodup linked)
    (CheckedTable.File.Applications.ofCallbacks callbacks pointers initial heap)
    member body lookup

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
