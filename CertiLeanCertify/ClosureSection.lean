/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLeanCertify.Preparation

/-!
# C sections for functions that build closures

Taking a function's address needs its prototype. Following all those addresses as calls can
put hundreds of unrelated bodies in a proof. Follow direct references and initializers first.
A closure passed directly to the sleep primitive runs before the primitive returns. Follow
that entry as a call. For an address used only to build a closure, retain its signature and
check the prototype against the one Lean emitted. Keep the original variable numbers, even
when they have gaps.

The ordinary bridge still checks the entire input recording, including any adaptation for once
cells. A separate check below compares each retained C item against that recording. This is
a certificate for the section. It does not certify a run of a callback just by taking its address.
-/

public meta section

open Lean Lean.Compiler.LCNF
open CertiLean.EndToEnd CertiLean.EmitC CertiLean.Tactic.Certify

namespace CertiLeanCertify.ClosureSection

private structure Work where
  pending : List Name := []
  bodies : NameSet := {}
  addresses : NameSet := {}

/-- A direct use wins even when an earlier instruction just took the address. -/
private def follow (localFns : NameMap (Decl .impure)) (f : Name) : StateM Work Unit := do
  if (← get).bodies.contains f then return
  modify fun w => { w with
    bodies := w.bodies.insert f
    pending := if localFns.contains f then f :: w.pending else w.pending }

private def reachable (env : Environment) (root : Name) (decls : Array (Decl .impure)) : Work :=
  let localFns := decls.foldl (init := ({} : NameMap (Decl .impure)))
    fun t d => t.insert d.name d
  let visit : StateM Work Unit := do
    follow localFns root
    -- Each declaration enters the work list at most once, including recursive ones.
    for _ in [:decls.size] do
      let f :: rest := (← get).pending | break
      modify fun w => { w with pending := rest }
      let some d := localFns.find? f | break
      d.value.forCodeM fun c => c.forM fun node => do
        let .let l rest := node | return ()
        match l.value with
        | .const g .. | .fap g .. => follow localFns g
        | .pap g .. =>
          -- The checked sleep wrapper calls this closure synchronously.
          -- Keep its body so the callback proof can check the actual code.
          if let .let host _ := rest then
            if let .fap ``dbgSleep #[.erased, _, .fvar callback] := host.value then
              if callback == l.fvarId then return ← follow localFns g
          modify fun w => { w with addresses := w.addresses.insert g }
        | _ => return ()
      if let some init := getBuiltinInitFnNameFor? env f <|> getInitFnNameFor? env f then
        follow localFns init
  (visit.run {}).2

/-- Link imports that a body calls or reads. An imported function used
only as the entry address of a closure keeps its original signature. -/
def direct (root : Name) (env : Environment) (decls : Array (Decl .impure)) : Option NameSet :=
  let w := reachable env root decls
  if w.pending.isEmpty then some w.bodies else none

/-- The IDs that index the retained bodies in the original internalized local context. -/
private def binders (decls : Array (Decl .impure)) : FVarIdHashSet :=
  (visit.run {}).2
where
  add (p : Param .impure) : StateM FVarIdHashSet Unit :=
    modify (·.insert p.fvarId)
  visit : StateM FVarIdHashSet Unit := do
    for d in decls do
      d.params.forM add
      d.value.forCodeM fun c => c.forM fun node => do
        match node with
        | .let l _ => modify (·.insert l.fvarId)
        | .jp j _ =>
          modify (·.insert j.fvarId)
          j.params.forM add
        | _ => return ()

private def restrictLocals (r : Recording) (kept : NameSet) : Resolve.InternalizedDeclarations :=
  let decls := r.internalized.declarations.filter fun d => kept.contains d.name
  let ids := binders decls
  let table := r.internalized.locals
  { declarations := decls
    locals := {
      letDecls := table.letDecls.filter fun p => ids.contains p.1
      params := table.params.filter fun p => ids.contains p.1
      funDecls := table.funDecls.filter fun p => ids.contains p.1 } }

/-- Only a prototype for a moved function may lose `LEAN_EXPORT`. Its name, parameter and
result types must be unchanged. Every other item, including every body, must occur verbatim. -/
private def agrees (full part : Recording) (moved : NameSet) : Bool := Id.run do
  let .ok before := full.resolved | return false
  let .ok after := part.resolved | return false
  let .ok original := before.emit full.runtime | return false
  let .ok selected := after.emit part.runtime | return false
  let mut addresses : Std.HashSet String := {}
  for info in before.functions.entries do
    if moved.contains info.signature.name then
      unless info.declarationMode == .ordinary && !info.hasInitAttribute do return false
      addresses := addresses.insert info.declarationCName
  let items := original.items.foldl (init := ({} : Std.HashSet String))
    fun seen x => seen.insert x.render
  for item in selected.items do
    if items.contains item.render then continue
    let .functionDeclaration d := item | return false
    unless d.linkage == .plain && addresses.contains d.name &&
        items.contains ({d with linkage := .exported} : Surface.FunctionDeclaration).render do
      return false
  return true

/-- Select the bodies needed by a reader, within its size limit. A local proof keeps
its initializers. A linked proof may keep a cut already made by the linker.
No section can introduce a cut by hiding a read of a closed term. -/
def select? (env : Environment) (root : Name) (r : Recording)
    (limit := Once.maxDeclarations) (linked := false) : Option Recording := do
  guard (r.declarationNames[0]? == some root)
  let w := reachable env root r.localDeclarations
  guard w.pending.isEmpty
  let names := r.declarationNames.filter w.bodies.contains
  let locals := r.localDeclarations.filter fun d => w.bodies.contains d.name
  guard (locals.size ≤ limit && locals.any (·.name == root))
  let addresses := r.localDeclarations.filter fun d =>
    !w.bodies.contains d.name && w.addresses.contains d.name
  let others := r.otherModuleDeclarations.filter fun s =>
    w.bodies.contains s.name || w.addresses.contains s.name
  guard (!addresses.isEmpty || (linked && others.any fun s =>
    w.addresses.contains s.name && !w.bodies.contains s.name))
  let sigs := others ++ addresses.map (·.toSignature)
  let queries := (locals.map (·.name) ++ sigs.map (·.name)).toList
  let part : Recording := {
    moduleName := r.moduleName
    declarationNames := names
    environment := .ofView r.emitEnvironment queries
    localDeclarations := locals
    internalized := restrictLocals r w.bodies
    otherModuleDeclarations := sigs
    closureMaxArgs := r.closureMaxArgs }
  guard (!part.isCut || (linked && r.isCut))
  guard (agrees r part (addresses.foldl (init := {}) fun set d => set.insert d.name))
  return part

/-- Check the full bridge, then check that the constant on which the kernel works has precisely
the fields of the verified section. Failure to quote either value rejects the comparison. -/
def check (name root : Name) (full evaluated : Recording)
    (limit := Once.maxDeclarations) (linked := false) : DecisionM Unit := do
  bridgeRecorded name full
  let some part := select? (← getEnv) root full limit linked
    | reject "B (bridge)" s!"the emitted C for {root} has no matching closure section"
  if let (.ok a, .ok b) := (quoteRecording part, quoteRecording evaluated) then
    if a == b then return
  reject "B (bridge)" s!"the evaluated closure section of {name} differs"

end CertiLeanCertify.ClosureSection
