/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Streams.Endpoint
public import CertiLean.Simulation.Concrete.Closure.FixedCalls
import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The stderr call made by a debug trace

Lean 4.37.0, runtime/object.cpp:2929–2939, evaluates `lean_io_eprintln`
on the owned message, checks the result, releases it, and only then calls
the thunk. A redirected stream can fail. This returning rule covers the
success case of the assertion. In particular it cannot treat this call
as a request that leaves the heap unchanged.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Print

open CertiLean.Source.Model (StreamChannel)

/-- The writer receives one owned string and returns an IO result. -/
abbrev Writer := SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop

/-- The unit result of the writer, with the zero tag required by the C++ assertion. -/
def Ok (state : CertiLean.Runtime.State) (result : SourceValue) : Prop :=
  ∃ address o, result = .heap address ∧ state.heap address = some o ∧
    o.payload = .constructor [.tagged 0] [] [] ∧ o.header.tag = 0

/-- The helper has one present argument and an erased IO world. -/
def arguments (message : SourceValue) : List SourceValue := [message, .tagged 0]

/-- There are no stored reads in the specialized stderr helper. -/
def emptyValue : Name → SourceValue := fun _ => .tagged 0

/-- Execute the actual specialized IO export in its emitted file, including
the final stream method. The caller gets its own locals back. -/
def write {input : Closing.Input} (file : CheckedTable.File input)
    (gives : Source.Model.ForeignAnswers) (roots : StreamChannel → SourceAddress)
    (methods : SourceCalls) : Writer := fun message state later result =>
  let p := (file.source (StreamChannel.table roots) emptyValue (MatchedApplyClosure methods)
    gives).closeCallsAt file.globals file.declarations
  let run := CertiLean.Runtime.model p
  ∃ entry final, message.IsObject ∧
    ParametersTyped input.declaration.params.toList (arguments message) ∧
    bindParams run input.declaration.params.toList (arguments message) (Source.Model.enter state) =
      some entry ∧
    Exec run .empty entry input.code (.returned result final) ∧
    later = Source.Model.leave state final

/-- The two heap properties needed by the caller's in-place checks. -/
def Keeps (writer : Writer) : Prop :=
  ∀ ⦃message state later result⦄, writer message state later result →
    state.KeepsCounted later ∧ state.KeepsConstructors later

/-- Derive preservation from the stream implementation and its method calls. -/
theorem write_keeps {input : Closing.Input} {file : CheckedTable.File input}
    {gives : Source.Model.ForeignAnswers} {roots : StreamChannel → SourceAddress}
    {base : MpzGhost → Runtime.Interface} {codes : Name → Value}
    {methods : SourceCalls} {depth : Nat}
    (callbacks : file.Callbacks emptyValue base codes methods depth) :
    Keeps (write file gives roots methods) := by
  rintro message state later result ⟨entry, final, _, _, assigned, body, rfl⟩
  have safe := (StdStream.keepsInPlace (CheckedTable.File.inPlace (gives := gives) callbacks)
    roots).closeCallsAt file.globals file.declarations
  obtain ⟨heap, next⟩ := CertiLean.Runtime.State.heap_next_of_bindParams assigned
  have law := CertiLean.Runtime.State.keepsConstructors_law
  constructor
  · have kept := body.keepsCounted safe.counted
    refine ⟨rfl, ?_⟩
    intro address object found persistent
    have earlier := kept.2 address object found persistent
    rw [heap] at earlier
    exact earlier
  · have before : state.KeepsConstructors entry := law.ofHeap heap next
    have after : final.KeepsConstructors (Source.Model.leave state final) := law.ofHeap rfl rfl
    exact law.trans (law.trans before (law.exec safe.constructors body)) after

/-- A returning trace releases the writer's successful result before
entering the continuation with boxed unit. -/
def Step (writer : Writer) (apply : CheckedTable.Application) (args : List SourceValue)
    (state later : CertiLean.Runtime.State) (result : SourceValue) : Prop :=
  ∃ erased message thunk reply written released, args = [erased, message, thunk] ∧
    writer message state written reply ∧ Ok written reply ∧
    CertiLean.Runtime.SynchronousRelease [reply] written [] released ∧
    apply thunk [.tagged 0] released later result

/-- The one extra name is the actual `dbgTrace` declaration. -/
def table (writer : Writer) (apply : CheckedTable.Application) : Source.Model.CallTable Unit where
  name := fun _ => ``dbgTrace
  symbol := fun _ => "lean_dbg_trace"
  dropped := fun _ => [true, false, false]
  Step := fun _ => Step writer apply
  name_inj := fun _ => Subsingleton.elim _ _

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- Neither the primitive table nor the ordinary extern table defines this call. -/
theorem outside : ``dbgTrace ∉ Source.primNames ∧
    ``dbgTrace ∉ CertiLean.Runtime.Primitives.tableNames := by
  decide +kernel

/-- The writer, release and callback each preserve the required heap laws. -/
theorem keepsInPlace {p : CertiLean.Runtime.Primitives} {writer : Writer}
    (safe : p.KeepsInPlace) (keeps : Keeps writer) :
    (p.withTable (table writer p.applyClosure)).KeepsInPlace := by
  have change {name args state later result}
      (call : (table writer p.applyClosure).Call name args state later result) :
      state.KeepsCounted later ∧ state.KeepsConstructors later := by
    obtain ⟨_, _, _, _, _, _, _, _, _, written, _, release, applied⟩ := call
    obtain ⟨first, second⟩ := keeps written
    have law := CertiLean.Runtime.State.keepsConstructors_law
    exact ⟨(first.trans release.keepsCounted).trans (safe.counted.applyClosure applied),
      law.trans (law.trans second (law.release release)) (safe.constructors.applyClosure applied)⟩
  exact ⟨{ safe.counted with
    call := fun called => called.elim safe.counted.call (fun call => (change call).1) },
    { safe.constructors with
    call := fun called => called.elim safe.constructors.call (fun call => (change call).2) }⟩

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
