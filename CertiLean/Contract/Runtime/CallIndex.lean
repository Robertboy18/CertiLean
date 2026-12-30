/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Base.KernelForm
public import CertiLean.Contract.Runtime.CalledExternalsKey
public import CertiLean.EmitC.NumberTrie

/-!
# Indexed closure check for Clight calls

A check of a call graph asks about the same definitions and sets of names
at many different statements. Use one index for each table. In particular,
check each local against the common set of callees instead of scanning the
locals of every function for every call. All three indices preserve the
original check, including first-match lookup and rejection of shadowing.
-/

@[expose] public section

namespace CertiLean.Source.Claim.CallIndex

open CertiLean.CompCert.V318 Concrete CertiLean.EmitC

/-- The original first definition wins even in a table with repeated names. -/
def find (id : Clight.Ident) (entries : List (Clight.Ident × Clight.GlobDef)) :
    Option Clight.GlobDef :=
  let key := fun i : Clight.Ident => i.toNat % 65521
  let table := KeyTrie.ofList key (KeyTrie.depthFor entries.length) entries
  lookupKey id.toNat (table.bucket (key id))

private theorem find_eq : find = @List.lookup Clight.Ident Clight.GlobDef _ := by
  funext id entries
  simp only [find, lookupKey_toNat]
  exact KeyTrie.lookup_bucket_ofList (fun x : Clight.Ident => x.toNat % 65521) _ _ id

/-- Numeric lookup in a list of positive identifiers. -/
def contains (ids : List Clight.Ident) (id : Clight.Ident) : Bool :=
  (KeyTrie.ofNumbers (ids.map (·.toNat))).hasNumber id.toNat

private theorem contains_eq : contains = @List.contains Clight.Ident _ := by
  funext ids id
  apply Bool.eq_iff_iff.mpr
  simp only [contains, KeyTrie.hasNumber_ofNumbers, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨_, member, eq⟩ => Clight.Positive.toNat_injective eq ▸ member,
    fun member => ⟨id, member, rfl⟩⟩

/-- Reverse the disjointness check to share the index across all bodies. -/
private theorem avoids (locals callees : List Clight.Ident) :
    (locals.all fun x => !contains callees x) = (callees.all fun y => !locals.contains y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [contains_eq, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  constructor <;> intro h x hx hy <;>
    exact h x (List.contains_iff_mem.mp hy) (List.contains_iff_mem.mpr hx)

/-- Traverse only the functions in the proposed closure. -/
kernel_form callees : calleesOf using find_eq

/-- Reuse the original signature and membership checks at every call. -/
kernel_form accepts : calledCallee using callees_eq, find_eq, contains_eq

/-- Check the same set of externals using the shared definition index. -/
kernel_form externals : calledExternalsCheck using callees_eq, find_eq

/-- Check membership, signatures and the absence of shadowing with shared indices. -/
noncomputable def check (p : CheckedProgram) (fs : List Clight.Ident) : Bool :=
  fs.all fun id =>
    match find id p.input.definitions with
    | some (.function (.internal fn)) =>
      fn.body.callsWithin (accepts p fs) &&
        ((fn.parameters ++ fn.variables).map Prod.fst).all fun localId =>
          !contains (callees p fs) localId
    | _ => false

/-- The same answer on every program and every proposed list of functions. -/
theorem check_eq (p : CheckedProgram) (fs : List Clight.Ident) :
    check p fs = callsClosedCheckKey p fs := by
  rw [callsClosedCheckKey_eq]
  simp only [check, callsClosedCheck, find_eq, callees_eq, accepts_eq, avoids]
  rfl

/-- Use the indexed test in a certificate stated in terms of the original test. -/
theorem closed {p : CheckedProgram} {fs : List Clight.Ident} (h : check p fs = true) :
    callsClosedCheckKey p fs = true :=
  (check_eq p fs).symm.trans h

/-- The indexed external-call check certifies the original lookup condition. -/
theorem allowed {p : CheckedProgram} {fs : List Clight.Ident}
    {permitted : List Clight.ExternalFunction} (h : externals p fs permitted = true) :
    calledExternalsCheckKey p fs permitted = true := by
  rw [calledExternalsCheckKey_eq, ← externals_eq]
  exact h

end CertiLean.Source.Claim.CallIndex
