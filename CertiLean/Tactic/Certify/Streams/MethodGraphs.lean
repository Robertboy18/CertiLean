/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Methods

/-!
# Stream methods in the caller's program

Programs may contain the methods of a redirected stream and the code
addressed by a static conversion closure. A file without pointer globals
starts from the ordinary empty world. Otherwise its checked plan supplies
the initial objects, values and reserved globals.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean CertiLean.EndToEnd CertiLean.EmitC.ToClight

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {plan : StaticPlan} {names : List (Name × String)}

/-- The file's own and every containing program's executions over worlds
of certified callbacks. The optional data is the caller's checked table
of static objects and their source and C names. -/
def ProgramMethods (file : CheckedTable.File input) (member : Closing.Input)
    (data : Option (StaticPlan × List (Name × String))) : Prop :=
  InPrograms file fun {i} f => ∀ other,
    let codes := codePointerMap i.program (i.resolved.context i.runtime) other
    match data with
    | none =>
      ∀ value, ∃ initial address first objects,
        Global.initialMemory i.program.input = some initial ∧
        GroundValueInitialWorld i.program [] [] [] initial address first objects ∧
        ∀ digits, Methods f member value codes (fun _ => False) digits
          (GroundStatics.initialSourceOf first.sourceNext objects)
    | some (plan, names) =>
      let items := i.programCertificate.surfaceUnit.items
      let statics := plan.statics items names
      let reserved := statics.PointerBlock i.program.input
      (∃ initial first, Global.initialMemory i.program.input = some initial ∧
        StaticWorld i.program.input items codes plan first initial ∧
        GroundStatics.Placed i.program.input statics reserved first initial) ∧
      ∀ digits, Methods f member (plan.value items names) codes reserved digits plan.state

/-- Pass a graph with no static data to worlds of certified callbacks
without changing the program, memory or code pointers. -/
theorem ProgramGraphs.methods (graphs : ProgramGraphs file member)
    (found : member ∈ file.members) (code : member.declaration.value = .code member.code) :
    ProgramMethods file member none := by
  constructor
  · intro other codes value
    obtain ⟨initial, address, first, objects, starts, world, calls⟩ := graphs.1 value other
    exact ⟨initial, address, first, objects, starts, world, fun d => (calls d).methods found code⟩
  · intro whole contains starts kept other codes value
    obtain ⟨initial, address, first, objects, init, world, calls⟩ :=
      graphs.2 contains starts kept value other
    exact ⟨initial, address, first, objects, init, world, fun d => (calls d).methods found code⟩

/-- The same conclusion with the actual statics, in particular with the
conversion closure stored by a newline wrapper. -/
theorem StaticProgramGraphs.methods (graphs : StaticProgramGraphs file member plan names)
    (found : member ∈ file.members) (code : member.declaration.value = .code member.code) :
    ProgramMethods file member (some (plan, names)) := by
  constructor
  · intro other
    have own := graphs.1 other
    exact ⟨own.1, fun d => (own.2 d).methods found code⟩
  · intro whole contains starts kept other
    have extension := graphs.2 contains starts kept other
    exact ⟨extension.1, fun d => (extension.2 d).methods found code⟩

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
