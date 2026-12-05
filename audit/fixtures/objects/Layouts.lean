/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.LP64

/-!
# The object composites of `ToClight.Objects` in `clightgen`'s notation

Run from the repository root, after `lake build LeanCodegen`:

```bash
lake env lean audit/fixtures/objects/Layouts.lean
```

For each composite of `ToClight.Objects.composites` with the LP64 identifiers
(`LP64ClightContext.sourceIdentifier`), in order, the script prints

    composite T: Composite _T Struct (MEMBERS :: nil) noattr
    layout T: SIZE ALIGNMENT OFFSET...

the composite definition in the notation of `clightgen`'s output on one line, identifiers named
by their C names with a leading `_`, and its size, alignment and the offsets of its members that
are not bit fields in the layout environment of the composites (`ToClight.Objects.environment?`,
CompCert's layout functions). `check.sh` checks that these lines are the lines `normalize.py`
prints for `clightgen`'s output on `layouts.c`. This is an audit script: no theorem depends on it.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

namespace LeanCodegen.Audit.ObjectLayouts

/-- The C names of the members of the object composites. -/
def memberNames : List String := [
  "m_rc", "m_cs_sz", "m_other", "m_tag", "m_header", "m_objs", "m_size", "m_capacity", "m_data",
  "m_length", "m_fun", "m_arity", "m_num_fixed", "m_value", "m_closure", "m_head_dep",
  "m_next_dep", "m_prio", "m_canceled", "m_keep_alive", "m_deleted", "m_imp"]

/-- The identifier of a C name in the LP64 context. -/
def identifier : String → Clight.Ident :=
  LP64ClightContext.sourceIdentifier

/-- An identifier as `clightgen` prints it: its C name with a leading `_`, or `?` when it is not
one of the names of the object composites. -/
def identifierText (ident : Clight.Ident) : String :=
  match (ToClight.Objects.typeNames ++ memberNames).find? (identifier · == ident) with
  | some name => "_" ++ name
  | none => "?"

/-- `noattr`, or `?` for another attribute. -/
def attrText (attr : Clight.Attr) : String :=
  if attr = Clight.noAttr then "noattr" else "?"

/-- A type in the notation of `clightgen` (`Clightdefs.v`), in parentheses unless it is a name. -/
def typeText : Clight.CType → String
  | .void => "tvoid"
  | .int .i8 .signed attr => if attr = Clight.noAttr then "tschar" else "?"
  | .int .i8 .unsigned attr => if attr = Clight.noAttr then "tuchar" else "?"
  | .int .i16 .signed attr => if attr = Clight.noAttr then "tshort" else "?"
  | .int .i16 .unsigned attr => if attr = Clight.noAttr then "tushort" else "?"
  | .int .i32 .signed attr => if attr = Clight.noAttr then "tint" else "?"
  | .int .i32 .unsigned attr => if attr = Clight.noAttr then "tuint" else "?"
  | .int .ibool _ attr => if attr = Clight.noAttr then "tbool" else "?"
  | .long .signed attr => if attr = Clight.noAttr then "tlong" else "?"
  | .long .unsigned attr => if attr = Clight.noAttr then "tulong" else "?"
  | .pointer element attr =>
      if attr = Clight.noAttr then s!"(tptr {typeText element})" else "?"
  | .array element length attr =>
      if attr = Clight.noAttr then s!"(tarray {typeText element} {length})" else "?"
  | .struct name attr => s!"(Tstruct {identifierText name} {attrText attr})"
  | .union name attr => s!"(Tunion {identifierText name} {attrText attr})"
  | _ => "?"

/-- `Signed` or `Unsigned`. -/
def signednessText : Clight.Signedness → String
  | .signed => "Signed"
  | .unsigned => "Unsigned"

/-- `I8`, `I16`, `I32` or `IBool`. -/
def intSizeText : Clight.IntSize → String
  | .i8 => "I8"
  | .i16 => "I16"
  | .i32 => "I32"
  | .ibool => "IBool"

/-- A member in the notation of `clightgen`. -/
def memberText : Clight.Member → String
  | .plain name type => s!"Member_plain {identifierText name} {typeText type}"
  | .bitfield name size signedness attr width padding =>
      s!"Member_bitfield {identifierText name} {intSizeText size} " ++
        s!"{signednessText signedness} {attrText attr} {width} {padding}"

/-- A composite definition in the notation of `clightgen`, on one line. -/
def compositeText (definition : Clight.CompositeDefinition) : String :=
  let kind := match definition.kind with
    | .struct => "Struct"
    | .union => "Union"
  let members := String.intercalate " :: " (definition.members.map memberText ++ ["nil"])
  s!"Composite {identifierText definition.name} {kind} ({members}) {attrText definition.attr}"

/-- The size, alignment and offsets of the members that are not bit fields of the composite named
`name`, in the layout environment of the object composites, or `?` where it has none. -/
def layoutText (name : String) (definition : Clight.CompositeDefinition) : String :=
  let size := (ToClight.Objects.compositeSize? identifier (identifier name)).map toString
  let alignment := ((ToClight.Objects.environment? identifier).bind
    fun environment => environment (identifier name)).map (toString ·.alignment)
  let offsets := definition.members.filterMap fun
    | .plain member _ =>
        let memberName := (memberNames.find? (identifier · == member)).getD "?"
        some ((ToClight.Objects.memberOffset? identifier name memberName).map toString)
    | .bitfield .. => none
  String.intercalate " " ((size :: alignment :: offsets).map (·.getD "?"))

/-- The lines of the script, two per object composite. -/
def lines : List String :=
  (ToClight.Objects.typeNames.zip (ToClight.Objects.composites identifier)).flatMap
    fun (name, definition) =>
      [s!"composite {name}: {compositeText definition}",
        s!"layout {name}: {layoutText name definition}"]

#eval for line in lines do IO.println line

end LeanCodegen.Audit.ObjectLayouts
