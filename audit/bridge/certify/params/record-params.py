#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""Add the record CCOMP_RECORD_PARAMS=<file> to a copy of ccomp-cert's CompCert 3.18 tree (option 2
of the design note audit/bridge/certify/README.md: the values of
the 24 Parameters that Compiler.transf_clight_program reads, as one compilation used them).

    record-params.py TREE               edit a copy of the certified CompCert 3.18 tree
    record-params.py --files            print the edited paths, relative to the tree
    record-params.py rocq RECORD MODULE write to the standard output the Rocq module MODULE of the
                                        values that RECORD (the file the record wrote) gives
                                        as closed Rocq terms (params/CompilerParams.v's
                                        RecordedParameters)
    record-params.py oracles RECORD MODULE rtlgen|ltl
                                        write to the standard output the file Oracles_MODULE.v
                                        (rtlgen: RTLgen.more_likely) or OraclesLTL_MODULE.v (ltl:
                                        Allocation.regalloc, Linearize.enumerate_aux), the oracles
                                        as tables keyed by their arguments

The script holds only our own lines (the LICENSE rule of apply-export-clight.py: CompCert's sources
are under the INRIA Non-Commercial License; no CompCert line is changed or removed).  Each edit is
an anchor (a regular expression that must match exactly one line) or the end of the file, and our
lines.  Before editing, each file's sha256 must be that of ccomp-cert's tree (CompCert 3.18's file,
or apply-export-clight.py's result for driver/Driver.ml and cfrontend/PrintClight.ml), and after
editing that of our result; it writes nothing otherwise.  Two files are new, lib/Recordparams.ml
and backend/Recordltl.ml.

What the lines do.  Each of the 24 is implemented in OCaml (extraction/extraction.v:63-113,
x86/extractionMachdep.v:23-34).  At the end of the module that implements it (or, for
SelectOp.symbol_is_relocatable, which SelectOp itself uses, right after its definition) a binding
of the same name shadows it, calls it, and passes the answer to Recordparams before returning it;
the modules without an .mli export the last binding, and those with one declare the same type.  So
the compiler's answers are unchanged, and the record has one line per distinct answer, with the
number of calls that gave it: the 9 Compopts switches and Archi.win64 (a Bool), the 5 print hooks
(unit; the extraction prints only when a -d option asks), symbol_is_relocatable (the ident, its
name, the Bool), compile_switch (its three arguments and the comptree, as Rocq terms),
should_inline (the ident, its name, the Bool), inlining_analysis (unit-valued here: the number of
calls), inlining_info (the OCaml record type), regalloc (the function's entry node,
the RTL function as a Rocq term, the md5 of the marshalled LTL function and the
LTL function as a Rocq term, or Error), enumerate_aux (the entry node, the LTL
function and the reach set as Rocq terms, and the node list), more_likely (with a key of its
arguments, CompilerParams.v's more_likely_key computed in OCaml) and if_conversion_heuristic (the
Bool, in call order).  Recordparams writes the record
at exit when the environment names a file (CCOMP_RECORD_PARAMS=<file>), and the driver refuses it
with two or more source files.  No Rocq file changes, so the extraction is unchanged and only OCaml
code recompiles (make -f Makefile.extr depend ccomp).  The file comes from the
environment, not from an option -record-params <file>: ccomp writes its command line
into line 2 of the .s (# Command line), so with the option the recording compilation's .s could
not be byte for byte that of ccomp-cert at the same command line.

The three oracles as Rocq values.  A second new file, backend/Recordltl.ml, prints
an LTL function (also an RTL function and a reach set, PMap.t bool) as a closed Rocq
term on one line: its code as PTree_Properties.of_list of its
nodes, idents and nodes as positives, numbers, signatures and external functions by
export/ExportBase.ml's printers (ccomp-cert links that file for -export-clight), the other
constructors by the tables OP_CONDITIONS, OP_ADDRESSINGS and OP_OPERATIONS below (x86/Op.v's
constructor names and argument types, nothing else of that file).  The regalloc line carries the RTL
function after the word rtl and its answer after the word ltl; the enumerate_aux line
carries the LTL function after ltl and the reach set after reach.  The more_likely line carries the key of its three arguments: a hash of
their constructors in preorder, the OCaml twin of CompilerParams.v's more_likely_key (our own
function; CompCert's heuristic, backend/RTLgenaux.ml:70-115, is not copied, here or in Rocq).
The key reads each branch without the Sskip halves of its sequences
(ml_skip_norm, CompilerParams.v's skip_norm): a row file reads the Clight program that
export/ExportClight.ml prints, and that printer writes Ssequence(Sskip, s) and Ssequence(s, Sskip)
as s (:104-107), so the row's CminorSel branches are ccomp's without those Sskips. At
Certify2_classify the 13 calls' arguments, set beside Make(Row)'s 13 Sifthenelse statements, agree
up to them, and differ in 10 of 10 keys without the normalization.
record-params.py oracles RECORD MODULE rtlgen writes the file Oracles_<MODULE>.v, the module
<MODULE>_more_likely: more_likely as a table keyed by that key (true at any other key).  With ltl it
writes OraclesLTL_<MODULE>.v, the module <MODULE>_ltl: regalloc keyed by the whole RTL function
(rtl_function_eq; Error nil at any other) and enumerate_aux keyed by the whole LTL function and
reach set (ltl_function_eq, reach_eq; nil at any other), never by the entry node alone
(two different functions of one compilation can share an entry node, as regalloc #1 and #3 of
Certify5_identityWrap do, tests/records/RealPair_Certify5_identity.v), with the lemmas
regalloc_recorded and enumerate_aux_recorded (an answer other than the default is the one recorded
for that very argument).  Each refuses a record where one key has two answers, and a record in an
older format (rtlgen: no keys; ltl: keyed by the entry node alone).  The module of the 20 that record-params.py rocq writes names these files in its
comment when the record has the keys; if_conversion_heuristic stays unkeyed.
"""
import hashlib
import os
import re
import sys

RECORDER = """\
(* CCOMP_RECORD_PARAMS=<file> ccomp (LeanCodegen, audit/bridge/certify/params/record-params.py):
   the answers of the 24 Parameters of CompCert 3.18 that Compiler.transf_clight_program reads,
   as this compilation used them, one line per distinct answer with its number of calls. *)
let dest : string option ref = ref None
let order : string list ref = ref []
let table : (string, int ref) Hashtbl.t = Hashtbl.create 64
let note key =
  match Hashtbl.find_opt table key with
  | Some n -> incr n
  | None -> Hashtbl.add table key (ref 1); order := key :: !order
let flag name (v: bool) = note (Printf.sprintf "%s %b" name v); v
let seqs : (string, int ref) Hashtbl.t = Hashtbl.create 16
let seq name =
  match Hashtbl.find_opt seqs name with
  | Some n -> incr n; !n
  | None -> Hashtbl.add seqs name (ref 1); 1
let write () =
  match !dest with
  | None -> ()
  | Some file ->
      let oc = open_out file in
      Printf.fprintf oc "record-params v1\\n";
      List.iter (fun k -> Printf.fprintf oc "%s calls %d\\n" k !(Hashtbl.find table k)) (List.rev !order);
      Printf.fprintf oc "end %d\\n" (List.length !order);
      close_out oc
let () =
  match Sys.getenv_opt "CCOMP_RECORD_PARAMS" with
  | Some file when file <> "" -> dest := Some file; at_exit write
  | _ -> ()
"""

HEAD = "(* CCOMP_RECORD_PARAMS (LeanCodegen, audit/bridge/certify/params/record-params.py) *)\n"

# x86/Op.v's constructors, each with the kinds of its arguments (c comparison, i Int.int, l Int64.int,
# z Z, p ident, o Ptrofs.int, f float, s float32, a addressing, k condition, t typ)
OP_CONDITIONS = ("Ccomp:c Ccompu:c Ccompimm:c,i Ccompuimm:c,i Ccompl:c Ccomplu:c Ccomplimm:c,l Ccompluimm:c,l "
                 "Ccompf:c Cnotcompf:c Ccompfs:c Cnotcompfs:c Cmaskzero:i Cmasknotzero:i")
OP_ADDRESSINGS = "Aindexed:z Aindexed2:z Ascaled:z,z Aindexed2scaled:z,z Aglobal:p,o Abased:p,o Abasedscaled:z,p,o Ainstack:o"
OP_OPERATIONS = (
    "Omove Ointconst:i Olongconst:l Ofloatconst:f Osingleconst:s Oindirectsymbol:p Ocast8signed Ocast8unsigned "
    "Ocast16signed Ocast16unsigned Oneg Osub Omul Omulimm:i Omulhs Omulhu Odiv Odivu Omod Omodu Oand Oandimm:i Oor "
    "Oorimm:i Oxor Oxorimm:i Onot Oshl Oshlimm:i Oshr Oshrimm:i Oshrximm:i Oshru Oshruimm:i Ororimm:i Oshldimm:i "
    "Olea:a Omakelong Olowlong Ohighlong Ocast32signed Ocast32unsigned Onegl Oaddlimm:l Osubl Omull Omullimm:l "
    "Omullhs Omullhu Odivl Odivlu Omodl Omodlu Oandl Oandlimm:l Oorl Oorlimm:l Oxorl Oxorlimm:l Onotl Oshll "
    "Oshllimm:i Oshrl Oshrlimm:i Oshrxlimm:i Oshrlu Oshrluimm:i Ororlimm:i Oleal:a Onegf Oabsf Oaddf Osubf Omulf "
    "Odivf Omaxf Ominf Onegfs Oabsfs Oaddfs Osubfs Omulfs Odivfs Osingleoffloat Ofloatofsingle Ointoffloat "
    "Ofloatofint Ointofsingle Osingleofint Olongoffloat Ofloatoflong Olongofsingle Osingleoflong Ocmp:k Osel:k,t")
MREGS = "AX BX CX DX SI DI BP R8 R9 R10 R11 R12 R13 R14 R15 X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 FP0"
KINDS = {"c": "cmp_", "i": "int_", "l": "long_", "z": "z_", "p": "pos_", "o": "ofs_", "f": "float_", "s": "single_",
         "a": "addr_", "k": "cond_", "t": "typ_"}


def printer(name, mod, spec):
    """An OCaml printer of one of Op.v's types: each constructor as the Rocq term Op.<C> <args>."""
    cases = []
    for item in spec.split():
        c, _, kinds = item.partition(":")
        ks = kinds.split(",") if kinds else []
        if not ks:
            cases.append(f'  | {mod}.{c} -> "{mod}.{c}"')
            continue
        vs = [f"a{i}" for i in range(len(ks))]
        fmt = " ".join(["%s"] * len(ks))
        cases.append(f'  | {mod}.{c} ({", ".join(vs)}) -> sp "({mod}.{c} {fmt})" '
                     + " ".join(f"({KINDS[k]} {v})" for k, v in zip(ks, vs)))
    return f"let {name} = function\n" + "\n".join(cases) + "\n"


RECORDLTL = ("""\
(* CCOMP_RECORD_PARAMS (LeanCodegen, audit/bridge/certify/params/record-params.py): an LTL function
   (an answer of Allocation.regalloc, or an argument of Linearize.enumerate_aux), an RTL function (an
   argument of Allocation.regalloc) and a reach set (PMap.t bool, an argument of enumerate_aux) as
   closed Rocq terms on one line, for the record.  Idents, nodes and registers as positives;
   numbers, signatures and external functions by export/ExportBase.ml. *)
let flat s = Stdlib.String.map (fun c -> if c = '\\n' then ' ' else c) s
let pr f x = flat (Format.asprintf "%a" f x)
let sp = Stdlib.Printf.sprintf
let list_ f l = "[" ^ Stdlib.String.concat "; " (Stdlib.List.map f l) ^ "]"
let int_ = pr ExportBase.coqint
let long_ = pr ExportBase.coqint64
let ofs_ = pr ExportBase.coqptrofs
let float_ = pr ExportBase.coqfloat
let single_ = pr ExportBase.coqsingle
let z_ = pr ExportBase.coqZ
let pos_ = pr ExportBase.positive
let typ_ = pr ExportBase.asttype
let chunk_ c = "AST." ^ ExportBase.name_of_chunk c
let sig_ = pr ExportBase.signatur
let ef_ = pr ExportBase.external_function
let cmp_ = function
""" + "\n".join(f'  | Integers.{c} -> "Integers.{c}"' for c in ["Ceq", "Cne", "Clt", "Cle", "Cgt", "Cge"]) + """
let mreg_ = function
""" + "\n".join(f'  | Machregs.{r} -> "Machregs.{r}"' for r in MREGS.split()) + """
let slot_ = function
  | Locations.Local -> "Locations.Local"
  | Locations.Incoming -> "Locations.Incoming"
  | Locations.Outgoing -> "Locations.Outgoing"
let loc_ = function
  | Locations.R r -> sp "(Locations.R %s)" (mreg_ r)
  | Locations.S (s, z, t) -> sp "(Locations.S %s %s %s)" (slot_ s) (z_ z) (typ_ t)
""" + printer("cond_", "Op", OP_CONDITIONS) + printer("addr_", "Op", OP_ADDRESSINGS)
    + printer("op_", "Op", OP_OPERATIONS) + """\
let rec ba_ f = function
  | AST.BA x -> sp "(AST.BA %s)" (f x)
  | AST.BA_int n -> sp "(AST.BA_int %s)" (int_ n)
  | AST.BA_long n -> sp "(AST.BA_long %s)" (long_ n)
  | AST.BA_float n -> sp "(AST.BA_float %s)" (float_ n)
  | AST.BA_single n -> sp "(AST.BA_single %s)" (single_ n)
  | AST.BA_loadstack (c, o) -> sp "(AST.BA_loadstack %s %s)" (chunk_ c) (ofs_ o)
  | AST.BA_addrstack o -> sp "(AST.BA_addrstack %s)" (ofs_ o)
  | AST.BA_loadglobal (c, id, o) -> sp "(AST.BA_loadglobal %s %s %s)" (chunk_ c) (pos_ id) (ofs_ o)
  | AST.BA_addrglobal (id, o) -> sp "(AST.BA_addrglobal %s %s)" (pos_ id) (ofs_ o)
  | AST.BA_splitlong (a, b) -> sp "(AST.BA_splitlong %s %s)" (ba_ f a) (ba_ f b)
  | AST.BA_addptr (a, b) -> sp "(AST.BA_addptr %s %s)" (ba_ f a) (ba_ f b)
let rec br_ f = function
  | AST.BR x -> sp "(AST.BR %s)" (f x)
  | AST.BR_none -> "AST.BR_none"
  | AST.BR_splitlong (a, b) -> sp "(AST.BR_splitlong %s %s)" (br_ f a) (br_ f b)
let ros_ = function
  | Datatypes.Coq_inl r -> sp "(inl %s)" (mreg_ r)
  | Datatypes.Coq_inr id -> sp "(inr %s)" (pos_ id)
let instr_ = function
  | LTL.Lop (op, args, res) -> sp "(LTL.Lop %s %s %s)" (op_ op) (list_ mreg_ args) (mreg_ res)
  | LTL.Lload (c, a, args, d) -> sp "(LTL.Lload %s %s %s %s)" (chunk_ c) (addr_ a) (list_ mreg_ args) (mreg_ d)
  | LTL.Lgetstack (sl, ofs, ty, d) -> sp "(LTL.Lgetstack %s %s %s %s)" (slot_ sl) (z_ ofs) (typ_ ty) (mreg_ d)
  | LTL.Lsetstack (s, sl, ofs, ty) -> sp "(LTL.Lsetstack %s %s %s %s)" (mreg_ s) (slot_ sl) (z_ ofs) (typ_ ty)
  | LTL.Lstore (c, a, args, s) -> sp "(LTL.Lstore %s %s %s %s)" (chunk_ c) (addr_ a) (list_ mreg_ args) (mreg_ s)
  | LTL.Lcall (sg, ros) -> sp "(LTL.Lcall %s %s)" (sig_ sg) (ros_ ros)
  | LTL.Ltailcall (sg, ros) -> sp "(LTL.Ltailcall %s %s)" (sig_ sg) (ros_ ros)
  | LTL.Lbuiltin (ef, args, res) -> sp "(LTL.Lbuiltin %s %s %s)" (ef_ ef) (list_ (ba_ loc_) args) (br_ mreg_ res)
  | LTL.Lbranch n -> sp "(LTL.Lbranch %s)" (pos_ n)
  | LTL.Lcond (c, args, s1, s2) -> sp "(LTL.Lcond %s %s %s %s)" (cond_ c) (list_ mreg_ args) (pos_ s1) (pos_ s2)
  | LTL.Ljumptable (r, tbl) -> sp "(LTL.Ljumptable %s %s)" (mreg_ r) (list_ pos_ tbl)
  | LTL.Lreturn -> "LTL.Lreturn"
let func (f : LTL.coq_function) =
  sp "(LTL.mkfunction %s %s (@PTree_Properties.of_list LTL.bblock %s) %s)" (sig_ f.LTL.fn_sig) (z_ f.LTL.fn_stacksize)
    (list_ (fun (n, b) -> sp "(%s, %s)" (pos_ n) (list_ instr_ b)) (Maps.PTree.elements f.LTL.fn_code))
    (pos_ f.LTL.fn_entrypoint)
let rros_ = function
  | Datatypes.Coq_inl r -> sp "(inl %s)" (pos_ r)
  | Datatypes.Coq_inr id -> sp "(inr %s)" (pos_ id)
let rinstr_ = function
  | RTL.Inop s -> sp "(RTL.Inop %s)" (pos_ s)
  | RTL.Iop (op, args, res, s) -> sp "(RTL.Iop %s %s %s %s)" (op_ op) (list_ pos_ args) (pos_ res) (pos_ s)
  | RTL.Iload (c, a, args, d, s) -> sp "(RTL.Iload %s %s %s %s %s)" (chunk_ c) (addr_ a) (list_ pos_ args) (pos_ d) (pos_ s)
  | RTL.Istore (c, a, args, src, s) -> sp "(RTL.Istore %s %s %s %s %s)" (chunk_ c) (addr_ a) (list_ pos_ args) (pos_ src) (pos_ s)
  | RTL.Icall (sg, ros, args, res, s) -> sp "(RTL.Icall %s %s %s %s %s)" (sig_ sg) (rros_ ros) (list_ pos_ args) (pos_ res) (pos_ s)
  | RTL.Itailcall (sg, ros, args) -> sp "(RTL.Itailcall %s %s %s)" (sig_ sg) (rros_ ros) (list_ pos_ args)
  | RTL.Ibuiltin (ef, args, res, s) -> sp "(RTL.Ibuiltin %s %s %s %s)" (ef_ ef) (list_ (ba_ pos_) args) (br_ pos_ res) (pos_ s)
  | RTL.Icond (c, args, s1, s2) -> sp "(RTL.Icond %s %s %s %s)" (cond_ c) (list_ pos_ args) (pos_ s1) (pos_ s2)
  | RTL.Ijumptable (r, tbl) -> sp "(RTL.Ijumptable %s %s)" (pos_ r) (list_ pos_ tbl)
  | RTL.Ireturn None -> "(RTL.Ireturn None)"
  | RTL.Ireturn (Some r) -> sp "(RTL.Ireturn (Some %s))" (pos_ r)
let rtl_func (f : RTL.coq_function) =
  sp "(RTL.mkfunction %s %s %s (@PTree_Properties.of_list RTL.instruction %s) %s)" (sig_ f.RTL.fn_sig)
    (list_ pos_ f.RTL.fn_params) (z_ f.RTL.fn_stacksize)
    (list_ (fun (n, i) -> sp "(%s, %s)" (pos_ n) (rinstr_ i)) (Maps.PTree.elements f.RTL.fn_code))
    (pos_ f.RTL.fn_entrypoint)
let reach_ ((d, t) : bool Maps.PMap.t) =
  sp "(%b, @PTree_Properties.of_list bool %s)" d (list_ (fun (n, b) -> sp "(%s, %b)" (pos_ n) b) (Maps.PTree.elements t))
""")

def shadow_flags(names):
    return "\n" + HEAD + "".join(f'let {n} u = Recordparams.flag "Compopts.{n}" ({n} u)\n' for n in names)

def hook(name, args):
    a = " ".join(args)
    return f'\n{HEAD}let print_if {a} = Recordparams.note "Compiler.{name} tt"; print_if {a}\n'

# (path, sha256 in ccomp-cert's tree (None: a new file), sha256 after the edits)
FILES = [
    ("lib/Recordparams.ml", None, "96a87f99b37badfc8c712b790bb2698bfc37a81da7f136edac61b266c29ca8e8"),
    ("backend/Recordltl.ml", None, "cb1255e3bc55c0dd1aee7d201787989b6088c4aa10bd7924b1cadb39b5433fb5"),
    ("extraction/Compopts.ml", "a83f22435fad207630710cb1578165757f8df6afef1a9331fbe7991ff0685dab", "3c535860e8b0b68ffe6f3fcfb6c29a7d17e10d827873ea9107261a4898f25b8e"),
    ("extraction/Archi.ml", "c635886366e6099998f26202ccff45cc17e157bffde81c6b78819a4f1fca3a6b", "eca2b5795d10547c8fcfc8c3e31c6a865b58223ee793f03ba6f4033995a7302e"),
    ("extraction/SelectOp.ml", "aad03c858c5469f8597fe92fe76cba41cdce92eda400564b0fb437198694a9f1", "53be58259a98d64c419ff97181ee8befb7146c5b9b88e632767b5ae7d3f77e28"),
    ("cfrontend/PrintClight.ml", "4fd49ecfbb286150767f5666fba2e9517adadad18285a5211b52aa96c0bf7560", "9648403fe5212e1bfefa81b3963e047a51b2d7fca085400a4a76abaa53b9fee3"),
    ("backend/PrintCminor.ml", "f69256dbbd128c5c384560b572114e0ee29d336560af6ab5caae8e3860deee6b", "ed0c3c90eac47ed1007c3972c0919d319197ceac2b1a9543f967fc04962601f2"),
    ("backend/PrintRTL.ml", "15e5b86a40057e7b3ff4f271ee14568b37e9ab3fd5ab8dcf55e76d3576f01db2", "a01001962e339d40106636e86da2f5accd3100733e7bda896803e0bce37623bb"),
    ("backend/PrintLTL.ml", "c3ae6bd4a7501451f330b276518182434dfcc8b011aa79ac4cdd27fbf7429642", "16af7ed8f76c3cd166d99d4a979b6b183ceaf6ce28ddcb4f7275ddfdb2e49866"),
    ("backend/PrintMach.ml", "2206fe5e2261a9b118a05c4224ed78b6dd0a0c06487ec192641b401543cc9a82", "025ee46c09341360cfee499f77c16d96b4a09a63001853eaa30cd55e620ef0c9"),
    ("backend/Regalloc.ml", "80f7dfbd7aeda08cd8672883aab9d4c6d57d3df9e47886993629bc703ae4476d", "00cf9199554edfdbc65c565dca6177587e98c1fc9e5cbeafa5d2f25b609242ca"),
    ("backend/Linearizeaux.ml", "c5c2d68a921a675887433e98ecefc2ba752ec69b6279609f62b35f1e12b5f2ce", "3a609e44887bee7675a3326685521271ce55e09c87595a315055d78ca6bd4913"),
    ("backend/RTLgenaux.ml", "ed9d34c7fd384fcf647b09d70afca45f5e9eb7d84d4e3559d8745705c05da153", "ae7e841080c1c3eb586acd025a2192c0e6d3035ef18dfb665ff41abaee2f0543"),
    ("common/Switchaux.ml", "0866785d357e2b809dbf554be25a66a124ac41ddab814ad1114700f55be664ec", "8f5775285e860487b234b7f75290a7f2d9a563202fb17424fb153b2a88c867e4"),
    ("backend/Selectionaux.ml", "174594d7660715763a41da80678832ac14ba8ff5e7090b0f130b3885d540292c", "ada390e1e654ca7ae376abff3dc16dafab1d685f4c5888fef4c3f334831dfd68"),
    ("backend/Inliningaux.ml", "0732363d56582f5a2b016d1515e675acc6ed46f5869997a9339195aa132eacb7", "fb0c55d065b319da928f8fca6672dbb33c2675ac280f43984cc8a6492a4b7939"),
    ("driver/Driver.ml", "b85ff11d52674192bf80f40198f250d830f034786b0520d49917341a927df40c", "64315bf9bed55207697665e60a058136890b5549e066b70aecfd6ce4bee62e92"),
]

POS = "Stdlib.string_of_int (Camlcoq.P.to_int {0})"

# (path, anchor (None: the end of the file), "before" or "after", our lines)
EDITS = [
    ("extraction/Compopts.ml", None, "after", shadow_flags(
        ["optim_for_size", "propagate_float_constants", "generate_float_constants", "va_strict", "optim_tailcalls",
         "optim_constprop", "optim_CSE", "optim_redundancy", "debug"])),
    ("extraction/Archi.ml", None, "after", "\n" + HEAD + 'let win64 = Recordparams.flag "Archi.win64" win64\n'),
    ("extraction/SelectOp.ml", r"^\(\*\* val coq_Olea_ptr : addressing -> operation \*\*\)$", "before", HEAD + """\
let symbol_is_relocatable id =
  let v = symbol_is_relocatable id in
  Recordparams.note (Stdlib.Printf.sprintf "SelectOp.symbol_is_relocatable %d %s %b"
    (Camlcoq.P.to_int id) (Camlcoq.extern_atom id) v); v

"""),
    ("cfrontend/PrintClight.ml", None, "after", hook("print_Clight", ["prog"])),
    ("backend/PrintCminor.ml", None, "after", hook("print_Cminor", ["prog"])),
    ("backend/PrintRTL.ml", None, "after",
     "\n" + HEAD + 'let print_if passno prog =\n  Recordparams.note (Stdlib.Printf.sprintf "Compiler.print_RTL %s tt" (Camlcoq.Z.to_string passno));\n'
     "  print_if passno prog\n"),
    ("backend/PrintLTL.ml", None, "after", hook("print_LTL", ["prog"])),
    ("backend/PrintMach.ml", None, "after", hook("print_Mach", ["prog"])),
    ("backend/Regalloc.ml", None, "after", "\n" + HEAD + """\
let regalloc f =
  let r = regalloc f in
  let i = Recordparams.seq "Allocation.regalloc" in
  let arg = Stdlib.Printf.sprintf "entry %d rtl %s" (Camlcoq.P.to_int f.RTL.fn_entrypoint) (Recordltl.rtl_func f) in
  Recordparams.note (match r with
    | Errors.OK tf ->
        Stdlib.Printf.sprintf "Allocation.regalloc #%d %s OK md5 %s ltl %s" i arg
          (Stdlib.Digest.to_hex (Stdlib.Digest.string (Stdlib.Marshal.to_string (tf : LTL.coq_function) [])))
          (Recordltl.func tf)
    | Errors.Error _ -> Stdlib.Printf.sprintf "Allocation.regalloc #%d %s Error" i arg);
  r
"""),
    ("backend/Linearizeaux.ml", None, "after", "\n" + HEAD + """\
let enumerate_aux f reach =
  let r = enumerate_aux f reach in
  let i = Recordparams.seq "Linearize.enumerate_aux" in
  Recordparams.note (Stdlib.Printf.sprintf "Linearize.enumerate_aux #%d entry %d ltl %s reach %s [%s]" i
    (Camlcoq.P.to_int f.LTL.fn_entrypoint) (Recordltl.func f) (Recordltl.reach_ reach)
    (Stdlib.String.concat "; " (Stdlib.List.map (fun n -> Stdlib.string_of_int (Camlcoq.P.to_int n)) r)));
  r
"""),
    ("backend/RTLgenaux.ml", None, "after", "\n" + HEAD + """\
(* the key of the arguments: CompilerParams.v's more_likely_key, in OCaml *)
let ml_mix h t = (h * 31 + t) mod 1000000007
let rec ml_expr h = function
  | CminorSel.Evar _ -> ml_mix h 1
  | CminorSel.Eop (_, el) -> ml_exprlist (ml_mix h 2) el
  | CminorSel.Eload (_, _, el) -> ml_exprlist (ml_mix h 3) el
  | CminorSel.Econdition (c, a, b) -> ml_expr (ml_expr (ml_condexpr (ml_mix h 4) c) a) b
  | CminorSel.Elet (a, b) -> ml_expr (ml_expr (ml_mix h 5) a) b
  | CminorSel.Eletvar _ -> ml_mix h 6
  | CminorSel.Ebuiltin (_, el) -> ml_exprlist (ml_mix h 7) el
  | CminorSel.Eexternal (_, _, el) -> ml_exprlist (ml_mix h 8) el
and ml_exprlist h = function
  | CminorSel.Enil -> ml_mix h 9
  | CminorSel.Econs (a, l) -> ml_exprlist (ml_expr (ml_mix h 10) a) l
and ml_condexpr h = function
  | CminorSel.CEcond (_, el) -> ml_exprlist (ml_mix h 11) el
  | CminorSel.CEcondition (a, b, c) -> ml_condexpr (ml_condexpr (ml_condexpr (ml_mix h 12) a) b) c
  | CminorSel.CElet (a, c) -> ml_condexpr (ml_expr (ml_mix h 13) a) c
let rec ml_exitexpr h = function
  | CminorSel.XEexit _ -> ml_mix h 14
  | CminorSel.XEjumptable (a, _) -> ml_expr (ml_mix h 15) a
  | CminorSel.XEcondition (c, a, b) -> ml_exitexpr (ml_exitexpr (ml_condexpr (ml_mix h 16) c) a) b
  | CminorSel.XElet (a, x) -> ml_exitexpr (ml_expr (ml_mix h 17) a) x
let ml_eos h = function
  | Datatypes.Coq_inl a -> ml_expr (ml_mix h 18) a
  | Datatypes.Coq_inr _ -> ml_mix h 19
let rec ml_stmt h = function
  | CminorSel.Sskip -> ml_mix h 21
  | CminorSel.Sassign (_, a) -> ml_expr (ml_mix h 22) a
  | CminorSel.Sstore (_, _, al, a) -> ml_expr (ml_exprlist (ml_mix h 23) al) a
  | CminorSel.Scall (_, _, eos, al) -> ml_exprlist (ml_eos (ml_mix h 24) eos) al
  | CminorSel.Stailcall (_, eos, al) -> ml_exprlist (ml_eos (ml_mix h 25) eos) al
  | CminorSel.Sbuiltin (_, _, al) -> ml_mix (ml_mix h 26) (Stdlib.List.length al)
  | CminorSel.Sseq (a, b) -> ml_stmt (ml_stmt (ml_mix h 27) a) b
  | CminorSel.Sifthenelse (c, a, b) -> ml_stmt (ml_stmt (ml_condexpr (ml_mix h 28) c) a) b
  | CminorSel.Sloop a -> ml_stmt (ml_mix h 29) a
  | CminorSel.Sblock a -> ml_stmt (ml_mix h 30) a
  | CminorSel.Sexit _ -> ml_mix h 31
  | CminorSel.Sswitch x -> ml_exitexpr (ml_mix h 32) x
  | CminorSel.Sreturn None -> ml_mix h 33
  | CminorSel.Sreturn (Some a) -> ml_expr (ml_mix h 34) a
  | CminorSel.Slabel (_, a) -> ml_stmt (ml_mix h 35) a
  | CminorSel.Sgoto _ -> ml_mix h 36
(* each branch without the Sskip halves of its sequences (CompilerParams.v's skip_norm): the row
   file reads the Clight that export/ExportClight.ml prints, and its printer drops them (:104-107) *)
let rec ml_skip_norm = function
  | CminorSel.Sseq (a, b) ->
      (match ml_skip_norm a, ml_skip_norm b with
       | CminorSel.Sskip, b' -> b'
       | a', CminorSel.Sskip -> a'
       | a', b' -> CminorSel.Sseq (a', b'))
  | CminorSel.Sifthenelse (c, a, b) -> CminorSel.Sifthenelse (c, ml_skip_norm a, ml_skip_norm b)
  | CminorSel.Sloop a -> CminorSel.Sloop (ml_skip_norm a)
  | CminorSel.Sblock a -> CminorSel.Sblock (ml_skip_norm a)
  | CminorSel.Slabel (l, a) -> CminorSel.Slabel (l, ml_skip_norm a)
  | s -> s
let more_likely c ifso ifnot =
  let v = more_likely c ifso ifnot in
  Recordparams.note (Stdlib.Printf.sprintf "RTLgen.more_likely #%d key %d %b" (Recordparams.seq "RTLgen.more_likely")
    (ml_stmt (ml_stmt (ml_condexpr 0 c) (ml_skip_norm ifso)) (ml_skip_norm ifnot)) v); v
"""),
    ("common/Switchaux.ml", None, "after", "\n" + HEAD + """\
let rec coq_comptree = function
  | CTaction n -> Stdlib.Printf.sprintf "(CTaction %d)" (Nat.to_int n)
  | CTifeq (z, n, t) -> Stdlib.Printf.sprintf "(CTifeq (%s) %d %s)" (Z.to_string z) (Nat.to_int n) (coq_comptree t)
  | CTiflt (z, t1, t2) -> Stdlib.Printf.sprintf "(CTiflt (%s) %s %s)" (Z.to_string z) (coq_comptree t1) (coq_comptree t2)
  | CTjumptable (o, s, l, t) ->
      Stdlib.Printf.sprintf "(CTjumptable (%s) (%s) [%s] %s)" (Z.to_string o) (Z.to_string s)
        (Stdlib.String.concat "; " (Stdlib.List.map (fun n -> Stdlib.string_of_int (Nat.to_int n)) l)) (coq_comptree t)
let compile_switch modulus default table =
  let t = compile_switch modulus default table in
  Recordparams.note (Stdlib.Printf.sprintf "Selection.compile_switch #%d (%s) %d [%s] %s" (Recordparams.seq "Selection.compile_switch")
    (Z.to_string modulus) (Nat.to_int default)
    (Stdlib.String.concat "; " (Stdlib.List.map (fun (k, n) -> Stdlib.Printf.sprintf "((%s), %d)" (Z.to_string k) (Nat.to_int n)) table))
    (coq_comptree t));
  t
"""),
    ("backend/Selectionaux.ml", None, "after", "\n" + HEAD + """\
let if_conversion_heuristic id cond ifso ifnot ty kont =
  let v = if_conversion_heuristic id cond ifso ifnot ty kont in
  Recordparams.note (Stdlib.Printf.sprintf "Selection.if_conversion_heuristic #%d %d %s %b" (Recordparams.seq "Selection.if_conversion_heuristic")
    (Camlcoq.P.to_int id) (Camlcoq.extern_atom id) v); v
"""),
    ("backend/Inliningaux.ml", None, "after", "\n" + HEAD + """\
let () = Recordparams.note "Inlining.inlining_info the OCaml record type Inliningaux.inlining_info"
let inlining_analysis p = Recordparams.note "Inlining.inlining_analysis (an inlining_info)"; inlining_analysis p
let should_inline io id f =
  let v = should_inline io id f in
  Recordparams.note (Stdlib.Printf.sprintf "Inlining.should_inline %d %s %b" (Camlcoq.P.to_int id) (Camlcoq.extern_atom id) v); v
"""),
    ("driver/Driver.ml", r"the option -export-clight needs exactly one source file", "after", """\
    if !Recordparams.dest <> None && !num_source_files >= 2 then
      fatal_error no_loc "CCOMP_RECORD_PARAMS needs exactly one source file";
"""),
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def edit(tree):
    results = {}
    for path, before, after in FILES:
        full = os.path.join(tree, path)
        if before is None:
            if os.path.exists(full):
                return f"{path} exists already"
            out = {"lib/Recordparams.ml": RECORDER, "backend/Recordltl.ml": RECORDLTL}[path].encode("utf-8")
        else:
            with open(full, "rb") as f:
                data = f.read()
            if sha(data) != before:
                return f"{path}: sha256 {sha(data)}, not ccomp-cert's {before}"
            lines = data.decode("utf-8").splitlines(keepends=True)
            inserts = []
            for epath, anchor, where, text in EDITS:
                if epath != path:
                    continue
                if anchor is None:
                    inserts.append((len(lines), text))
                    continue
                hits = [i for i, line in enumerate(lines) if re.search(anchor, line)]
                if len(hits) != 1:
                    return f"{path}: the anchor {anchor!r} matches {len(hits)} lines, not 1"
                inserts.append((hits[0] + (1 if where == "after" else 0), text))
            for at, text in sorted(inserts, key=lambda p: p[0], reverse=True):
                lines[at:at] = [text]
            out = "".join(lines).encode("utf-8")
        if sha(out) != after:
            return f"{path}: the result has sha256 {sha(out)}, not {after}"
        results[path] = out
    for path, out in results.items():
        with open(os.path.join(tree, path), "wb") as f:
            f.write(out)
        print(f"edited {path}: sha256 {sha(out)}")
    return None


# ---- the Rocq module of the recorded values -------------------------------------------------------

SWITCHES = ["optim_for_size", "propagate_float_constants", "generate_float_constants", "va_strict",
            "optim_tailcalls", "optim_constprop", "optim_CSE", "optim_redundancy", "debug"]
HOOKS = {"print_Clight": "Clight.program", "print_Cminor": "Cminor.program", "print_LTL": "LTL.program",
         "print_Mach": "Mach.program"}


class RecordError(Exception):
    pass


def parse(path):
    with open(path) as f:
        lines = f.read().splitlines()
    if not lines or lines[0] != "record-params v1" or not re.fullmatch(r"end \d+", lines[-1]) \
            or int(lines[-1].split()[1]) != len(lines) - 2:
        raise RecordError(f"{path}: not a complete record (first line record-params v1, last line end <n>)")
    out = []
    for line in lines[1:-1]:
        m = re.fullmatch(r"(\S+) (.*) calls (\d+)", line)
        if not m:
            raise RecordError(f"{path}: a malformed line: {line}")
        out.append((m.group(1), m.group(2), int(m.group(3))))
    return out


def zlit(text):
    """The record prints a Z as (z) and a nat as bare digits.  Rocq reads a numeral by the open scope
    (Coqlib opens Z_scope), not by its type, so every (z) becomes (z)%Z and every bare n becomes n%nat."""
    text = re.sub(r"\((-?\d+)\)", r"(\1)%Z", text)
    return re.sub(r"(?<=[ \[])(\d+)(?!\d)", r"\1%nat", text)


def boolean(name, values):
    if len(values) != 1:
        raise RecordError(f"{name}: {len(values)} distinct answers {sorted(values)}, not one constant")
    return next(iter(values))


def rocq(record, module):
    rows = parse(record)
    by = {}
    for name, answer, calls in rows:
        by.setdefault(name, []).append((answer, calls))
    used = set()
    defs, notes = [], []
    for s in SWITCHES:
        key = "Compopts." + s
        used.add(key)
        if key in by:
            v = boolean(key, {a for a, _ in by[key]})
            n = sum(c for _, c in by[key])
            defs.append(f"  Definition {s} : unit -> bool := fun _ => {v}.  (* {n} calls, each {v} *)")
        else:
            defs.append(f"  Definition {s} : unit -> bool := fun _ => false.  (* not read at this row *)")
    used.add("Archi.win64")
    if "Archi.win64" not in by:
        raise RecordError("Archi.win64: no answer recorded")
    defs.append(f"  Definition win64 : bool := {boolean('Archi.win64', {a for a, _ in by['Archi.win64']})}.")
    for h, ty in HOOKS.items():
        key = "Compiler." + h
        used.add(key)
        n = sum(c for a, c in by.get(key, []))
        if any(a != "tt" for a, _ in by.get(key, [])):
            raise RecordError(f"{key}: an answer other than tt")
        defs.append(f"  Definition {h} : {ty} -> unit := fun _ => tt.  ({'*'} {n} calls {'*'})")
    used.add("Compiler.print_RTL")
    n = sum(c for _, c in by.get("Compiler.print_RTL", []))
    if any(not re.fullmatch(r"-?\d+ tt", a) for a, _ in by.get("Compiler.print_RTL", [])):
        raise RecordError("Compiler.print_RTL: an answer other than <pass> tt")
    defs.append(f"  Definition print_RTL : Z -> RTL.program -> unit := fun _ _ => tt.  (* {n} calls *)")
    # symbol_is_relocatable and should_inline: a table on the ident, one answer per ident
    for key, short, dflt in [("SelectOp.symbol_is_relocatable", "symbol_is_relocatable", "false"),
                             ("Inlining.should_inline", "should_inline_table", "false")]:
        used.add(key)
        table = {}
        for a, c in by.get(key, []):
            m = re.fullmatch(r"(\d+) (\S+) (true|false)", a)
            if not m:
                raise RecordError(f"{key}: a malformed answer {a}")
            pos, nm, v = int(m.group(1)), m.group(2), m.group(3)
            if table.get(pos, (nm, v))[1] != v:
                raise RecordError(f"{key}: two answers at the ident {pos} ({nm})")
            table[pos] = (nm, v)
        body = "".join(f"\n    if Pos.eqb id {p}%positive then {v} else  (* {nm} *)" for p, (nm, v) in sorted(table.items()))
        defs.append(f"  Definition {short} (id : ident) : bool :={body}\n    {dflt}.  (* {len(table)} idents recorded; any other: {dflt} *)")
    used.update(["Inlining.inlining_info", "Inlining.inlining_analysis"])
    if "Inlining.inlining_info" not in by:
        raise RecordError("Inlining.inlining_info: not recorded")
    defs.append("  Definition inlining_info : Type := unit.  (* ccomp-cert's is an OCaml record (Inliningaux.ml); "
                "the recorded should_inline answers are a function of the ident alone at this row *)")
    n = sum(c for _, c in by.get("Inlining.inlining_analysis", []))
    defs.append(f"  Definition inlining_analysis : RTL.program -> inlining_info := fun _ => tt.  (* {n} calls *)")
    defs.append("  Definition should_inline : inlining_info -> ident -> RTL.function -> bool := fun _ id _ => should_inline_table id.")
    # compile_switch: a table on its three arguments, default CTaction default (any value is sound: validate_switch)
    used.add("Selection.compile_switch")
    entries = []
    for a, c in by.get("Selection.compile_switch", []):
        m = re.fullmatch(r"#\d+ (\(-?\d+\)) (\d+) \[(.*)\] (\(.*\))", a)
        if not m:
            raise RecordError(f"Selection.compile_switch: a malformed answer {a}")
        entries.append((zlit(m.group(1)), m.group(2), zlit(m.group(3)), zlit(m.group(4))))
    tbl = ";\n      ".join(f"({m}, {d}%nat, [{t}], {tree})" for m, d, t, tree in entries)
    defs.append("  Definition compile_switch_answers : list (Z * nat * table * comptree) :=\n"
                f"    [{tbl}].  (* {len(entries)} calls *)")
    defs.append("  Definition compile_switch (modulus : Z) (default : nat) (cases : table) : comptree :=\n"
                "    match List.find (fun e => let '(m, d, t, _) := e in\n"
                "      Z.eqb m modulus && Nat.eqb d default && table_eqb t cases) compile_switch_answers with\n"
                "    | Some (_, _, _, tree) => tree\n    | None => CTaction default\n    end.")
    lemmas = [f"Lemma {module}_switch_{i + 1}_valid : Switch.validate_switch {m} {d}%nat [{t}] {tree} = true.\n"
              "Proof. vm_compute. reflexivity. Qed."
              for i, (m, d, t, tree) in enumerate(entries)]
    lemmas += [f"Lemma {module}_switch_{i + 1}_replayed : {module}.compile_switch {m} {d}%nat [{t}] = {tree}.\n"
               "Proof. vm_compute. reflexivity. Qed."
               for i, (m, d, t, tree) in enumerate(entries)]
    # the four oracles: not in this module; three of them are tables keyed by their arguments in the
    # files of record-params.py oracles when the record has their keys
    try:
        keyed = bool(oracle_defs(by, "rtlgen")) and bool(oracle_defs(by, "ltl"))
    except RecordError:  # two answers at one key: the oracles file refuses it, this module does not
        keyed = False
    for key in ["Allocation.regalloc", "Linearize.enumerate_aux", "RTLgen.more_likely", "Selection.if_conversion_heuristic"]:
        used.add(key)
        where = ("a table keyed by its arguments in " + ("Oracles" if key == "RTLgen.more_likely" else "OraclesLTL")
                 + f"_{module}.v (record-params.py oracles)") if keyed and key != "Selection.if_conversion_heuristic" \
            else "not a Rocq term keyed by its arguments"
        notes.append(f"   {key}: {len(by.get(key, []))} answers recorded ({sum(c for _, c in by.get(key, []))} calls), {where}")
    unknown = sorted(set(by) - used)
    if unknown:
        raise RecordError(f"answers of names outside the 24: {unknown}")
    return (f"(* Generated by audit/bridge/certify/params/record-params.py rocq {os.path.basename(record)} {module}.\n"
            "   The values of the 24 Parameters that one ccomp-cert compilation used, as closed Rocq terms\n"
            "   where the record gives one (20 of 24).  The other four:\n" + "\n".join(notes) + " *)\n"
            "From Stdlib Require Import ZArith List Bool.\nImport ListNotations.\n"
            "From compcert Require Import Coqlib AST Switch.\n"
            "From compcert Require Clight Cminor RTL LTL Mach.\n"
            "From LeanCodegenParams Require Import CompilerParams.\n"
            f"Module {module} <: RecordedParameters.\n" + "\n".join(defs) + f"\nEnd {module}.\n\n"
            + "\n".join(lemmas) + "\n")


def oracle_defs(by, part):
    """The oracles as Rocq tables keyed by their arguments, the definitions of one file: PART "rtlgen"
    (more_likely) or "ltl" (regalloc, enumerate_aux); [] when the record has an answer in the older
    form (no key, no term)."""
    def table(key, pattern, keyof, valof, label=lambda m: None):
        out = {}
        for a, c in by.get(key, []):
            m = re.fullmatch(pattern, a)
            if not m:
                return None
            k, v = keyof(m), valof(m)
            if out.get(k, v) != v:
                raise RecordError(f"{key}: two answers at the key {label(m) or k}")
            out[k] = v
        return out
    if part == "rtlgen":
        ml = table("RTLgen.more_likely", r"#\d+ key (\d+) (true|false)", lambda m: int(m.group(1)), lambda m: m.group(2))
        if ml is None:
            return []
        n_ml = sum(c for _, c in by.get("RTLgen.more_likely", []))
        rows = ";\n      ".join(f"({k}%Z, {v})" for k, v in ml.items())
        return [
            "  (** [more_likely]: the answer at the key of its arguments ([CompilerParams.more_likely_key]);\n"
            "      at any other key [true] (RTLgenproof holds at every answer). *)",
            f"  Definition more_likely_answers : list (Z * bool) :=\n    [{rows}].  (* {n_ml} calls, {len(ml)} keys *)",
            f"  Definition more_likely_calls : nat := {n_ml}%nat.",
            "  Definition more_likely (c : CminorSel.condexpr) (ifso ifnot : CminorSel.stmt) : bool :=\n"
            "    match List.find (fun e => Z.eqb (fst e) (more_likely_key c ifso ifnot)) more_likely_answers with\n"
            "    | Some (_, v) => v\n    | None => true\n    end."]
    # Keyed by the whole argument (regalloc: the RTL function; enumerate_aux: the
    # LTL function and the reach set), never by the entry node alone; a record in the older form
    # (the entry node only) is refused
    def short(m, what, *groups):
        text = " ".join(m.group(g) for g in groups)
        return f"{what} with entry node {m.group(1)} (sha256 {hashlib.sha256(text.encode()).hexdigest()[:16]})"
    ra = table("Allocation.regalloc", r"#\d+ entry (\d+) rtl (\(RTL\.mkfunction .+?\)) (?:OK md5 [0-9a-f]{32} ltl (.+)|Error)",
               lambda m: m.group(2), lambda m: f"OK {m.group(3)}" if m.group(3) else "Error nil",
               lambda m: short(m, "the RTL function", 2))
    ea = table("Linearize.enumerate_aux", r"#\d+ entry (\d+) ltl (\(LTL\.mkfunction .+\)) reach (\((?:true|false), .+\)) \[([0-9; ]*)\]",
               lambda m: f"{m.group(2)}, {m.group(3)}",
               lambda m: "[" + "; ".join(f"{n}%positive" for n in re.findall(r"\d+", m.group(4))) + "]",
               lambda m: short(m, "the LTL function and reach set", 2, 3))
    if ra is None or ea is None:
        return []
    def entries(key):
        return {int(re.match(r"#\d+ entry (\d+) ", a).group(1)) for a, _ in by.get(key, [])}
    eas = ";\n      ".join(f"({k}, {v})" for k, v in ea.items())
    ras = ";\n      ".join(f"({k}, {v})" for k, v in ra.items())
    return [
        "  (** [enumerate_aux]: the recorded node list at the recorded LTL function and reach set,\n"
        "      compared whole ([ltl_function_eq], [reach_eq]); at any other argument: [nil]\n"
        "      (Linearize.v's [enumerate] checks the list, [check_reachable]). *)",
        "  Definition enumerate_aux_answers : list (LTL.function * PMap.t bool * list positive) :=\n"
        f"    [{eas}].  (* {len(ea)} arguments, {len(entries('Linearize.enumerate_aux'))} entry nodes *)",
        "  Definition enumerate_aux (f : LTL.function) (reach : PMap.t bool) : list LTL.node :=\n"
        "    match List.find (fun e => let '(g, r, _) := e in\n"
        "      proj_sumbool (ltl_function_eq g f) && proj_sumbool (reach_eq r reach)) enumerate_aux_answers with\n"
        "    | Some (_, _, l) => l\n    | None => nil\n    end.",
        "  (** [regalloc]: the recorded LTL function at the recorded RTL function, compared whole\n"
        "      ([rtl_function_eq]); at any other: [Error nil] (Allocation.v's [check_function]\n"
        "      validates an answer). *)",
        "  Definition regalloc_answers : list (RTL.function * res LTL.function) :=\n"
        f"    [{ras}].  (* {len(ra)} arguments, {len(entries('Allocation.regalloc'))} entry nodes *)",
        "  Definition regalloc (f : RTL.function) : res LTL.function :=\n"
        "    match List.find (fun e => proj_sumbool (rtl_function_eq (fst e) f)) regalloc_answers with\n"
        "    | Some (_, r) => r\n    | None => Error nil\n    end.",
        "  (** Each answer other than the default is the one recorded for that very argument. *)",
        "  Lemma regalloc_recorded : forall f, regalloc f = Error nil \\/ In (f, regalloc f) regalloc_answers.\n"
        "  Proof.\n"
        "    intro f. unfold regalloc.\n"
        "    match goal with |- context [List.find ?p regalloc_answers] =>\n"
        "      destruct (List.find p regalloc_answers) as [[g r]|] eqn:E end; [|left; reflexivity].\n"
        "    apply List.find_some in E. destruct E as [Hin Heq]. cbn [fst] in Heq.\n"
        "    destruct (rtl_function_eq g f) as [e|e]; [subst g; right; exact Hin|cbn in Heq; discriminate Heq].\n"
        "  Qed.",
        "  Lemma enumerate_aux_recorded : forall f reach,\n"
        "    enumerate_aux f reach = nil \\/ In (f, reach, enumerate_aux f reach) enumerate_aux_answers.\n"
        "  Proof.\n"
        "    intros f reach. unfold enumerate_aux.\n"
        "    match goal with |- context [List.find ?p enumerate_aux_answers] =>\n"
        "      destruct (List.find p enumerate_aux_answers) as [[[g r] l]|] eqn:E end; [|left; reflexivity].\n"
        "    apply List.find_some in E. destruct E as [Hin Heq]. cbn beta iota in Heq.\n"
        "    destruct (ltl_function_eq g f) as [e|e]; [|cbn in Heq; discriminate Heq].\n"
        "    destruct (reach_eq r reach) as [e'|e']; [|cbn in Heq; discriminate Heq].\n"
        "    subst g r. right; exact Hin.\n"
        "  Qed."]


# The decidable equalities that the LTL tables compare their arguments with: whole
# RTL and LTL functions and reach sets.  PTree.t is canonical in CompCert 3.18 (lib/Maps.v), so the
# Leibniz equality of two trees is the equality of their bindings: ptree_eq decides it by
# PTree.beq, with PTree.beq_correct and PTree.extensionality (decide equality cannot: Maps.v
# defines tree and tree' under Unset Elimination Schemes, so there is no tree'_rect).
# Each is Defined (vm_compute runs them); option values are compared by opt_eq, as Coqlib's
# option_eq takes A implicitly (and so do AST.v's eq_builtin_arg and eq_builtin_res).
ORACLE_EQ = """\
Definition ptree_eq {A : Type} (eqA : forall x y : A, {x = y} + {x <> y}) :
  forall x y : PTree.t A, {x = y} + {x <> y}.
Proof.
  intros x y.
  destruct (@PTree.beq A (fun a b => proj_sumbool (eqA a b)) x y) eqn:E; [left|right].
  - apply PTree.extensionality; intros i.
    generalize (proj1 (@PTree.beq_correct A (fun a b => proj_sumbool (eqA a b)) x y) E i).
    destruct (PTree.get i x) as [a|], (PTree.get i y) as [b|]; cbn; intros Ei.
    + revert Ei; destruct (eqA a b) as [e|n]; cbn; intros Ei; [rewrite e; reflexivity | discriminate Ei].
    + contradiction.
    + contradiction.
    + reflexivity.
  - intros EQ; subst y.
    assert (T : @PTree.beq A (fun a b => proj_sumbool (eqA a b)) x x = true).
    { apply (proj2 (@PTree.beq_correct A (fun a b => proj_sumbool (eqA a b)) x x)).
      intros i. destruct (PTree.get i x) as [a|]; [|exact I].
      cbn. destruct (eqA a a) as [e|n]; [reflexivity | exfalso; apply n; reflexivity]. }
    rewrite T in E; discriminate E.
Defined.
Definition sum_eq {A B : Type} (eqA : forall x y : A, {x = y} + {x <> y})
  (eqB : forall x y : B, {x = y} + {x <> y}) : forall x y : A + B, {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition opt_eq {A : Type} (eqA : forall x y : A, {x = y} + {x <> y}) :
  forall x y : option A, {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition rtl_instruction_eq : forall x y : RTL.instruction, {x = y} + {x <> y}.
Proof.
  generalize peq (list_eq_dec peq) Op.eq_operation Op.eq_addressing Op.eq_condition chunk_eq signature_eq
    external_function_eq (sum_eq peq peq) (list_eq_dec (eq_builtin_arg peq)) (eq_builtin_res peq)
    (opt_eq peq); intros.
  decide equality.
Defined.
Definition rtl_function_eq : forall x y : RTL.function, {x = y} + {x <> y}.
Proof. generalize signature_eq (list_eq_dec peq) zeq (ptree_eq rtl_instruction_eq) peq; intros. decide equality. Defined.
Definition ltl_instruction_eq : forall x y : LTL.instruction, {x = y} + {x <> y}.
Proof.
  generalize Machregs.mreg_eq (list_eq_dec Machregs.mreg_eq) Op.eq_operation Op.eq_addressing Op.eq_condition
    chunk_eq signature_eq external_function_eq (sum_eq Machregs.mreg_eq peq)
    (list_eq_dec (eq_builtin_arg Locations.Loc.eq)) (eq_builtin_res Machregs.mreg_eq) Locations.slot_eq
    zeq typ_eq peq (list_eq_dec peq); intros.
  decide equality.
Defined.
Definition ltl_function_eq : forall x y : LTL.function, {x = y} + {x <> y}.
Proof.
  generalize signature_eq zeq (ptree_eq (list_eq_dec ltl_instruction_eq)) peq; intros. decide equality.
Defined.
Definition reach_eq : forall x y : PMap.t bool, {x = y} + {x <> y}.
Proof. unfold PMap.t. generalize bool_dec (ptree_eq bool_dec); intros. decide equality. Defined.
"""


def oracles(record, module, part):
    """The file Oracles_MODULE.v (PART rtlgen: Module MODULE_more_likely) or OraclesLTL_MODULE.v
    (PART ltl: Module MODULE_ltl)."""
    by = {}
    for name, answer, calls in parse(record):
        by.setdefault(name, []).append((answer, calls))
    defs = oracle_defs(by, part)
    if not defs:
        before = "rtlgen keying" if part == "rtlgen" else "ltl keying: regalloc and enumerate_aux keyed by the entry node alone"
        raise RecordError(f"{os.path.basename(record)} has no keyed answers for {part} (a record from before {before})")
    name = {"rtlgen": f"{module}_more_likely", "ltl": f"{module}_ltl"}[part]
    imports = ("From Stdlib Require Import ZArith List Bool.\nImport ListNotations.\n"
               "From compcert Require Import Coqlib Errors.\nFrom compcert Require CminorSel.\n"
               "From LeanCodegenParams Require Import CompilerParams.\n") if part == "rtlgen" else (
               "From Stdlib Require Import String ZArith List Bool.\nImport ListNotations.\n"
               "From compcert Require Import Coqlib Maps AST Errors Integers Floats.\n"
               "From compcert Require RTL Op Locations Machregs LTL.\n"
               "Local Open Scope string_scope.  (* the names of external functions in the LTL terms *)\n"
               + ORACLE_EQ)
    what = ("[RTLgen.more_likely]" if part == "rtlgen" else "[Allocation.regalloc] and [Linearize.enumerate_aux]")
    return (f"(* Generated by audit/bridge/certify/params/record-params.py oracles {os.path.basename(record)} {module} {part}.\n"
            f"   {what} at the answers that one ccomp-cert compilation gave, each a table keyed by\n"
            "   its whole arguments.  A row file's own lemmas check\n"
            "   that its calls are in the table. *)\n"
            + imports + f"Module {name}.\n" + "\n".join(defs) + f"\nEnd {name}.\n")


def main(argv):
    if argv[1:] == ["--files"]:
        for path, _, _ in FILES:
            print(path)
        return 0
    if len(argv) == 5 and argv[1] == "oracles" and argv[4] in ("rtlgen", "ltl"):
        try:
            sys.stdout.write(oracles(argv[2], argv[3], argv[4]))
        except (RecordError, OSError) as e:
            print(f"record-params.py oracles: {e}", file=sys.stderr)
            return 1
        return 0
    if len(argv) == 4 and argv[1] == "rocq":
        try:
            sys.stdout.write(rocq(argv[2], argv[3]))
        except (RecordError, OSError) as e:
            print(f"record-params.py rocq: {e}", file=sys.stderr)
            return 1
        return 0
    if len(argv) != 2:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    err = edit(argv[1])
    if err:
        print(f"record-params.py: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
