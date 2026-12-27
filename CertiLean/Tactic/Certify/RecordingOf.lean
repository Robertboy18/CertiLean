/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Record

/-!
# `recording_of%`

`recording_of% f g ...` elaborates to the quoted `Recording` that `certilean_record f g ...`
stores in `f.certified.record`: what Lean's compiler and the emitter's preparation compute for
`emitCForDecls` on `f g ...` in the current module, closed under the local declarations they
use (`recordingFor`). It adds no constant. A module that states results over the recording of
a function that certify does not certify writes `def recording : Recording := recording_of% f`:
the executable validates a constant `f.certified.record` as a certificate of `f`
(`certificateOwner?`), and rejects `f` in phase V when it generates no certificate of `f`.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Term

/--
`recording_of% f g ...` is the quoted `recordingFor #[f, g, ...]`, the value `certilean_record
f g ...` gives `f.certified.record`.
-/
syntax (name := recordingOf) "recording_of% " ident+ : term

/-- Elaborates `recording_of% f g ...`: resolves each name to one constant and returns the quoted `recordingFor` of
them, failing when the recording cannot be quoted. -/
@[term_elab recordingOf] def elabRecordingOf : TermElab := fun stx _ => do
  match stx with
  | `(recording_of% $ids*) =>
      let requested ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
      let recording ← liftM (m := CoreM) (recordingFor requested)
      match quoteRecording recording with
      | .ok value => pure value
      | .error message => throwError "recording_of%: cannot quote {message}"
  | _ => throwUnsupportedSyntax

end CertiLean.Tactic.Certify
