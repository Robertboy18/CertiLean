#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""Add the option -export-clight of ccomp-cert to a pristine CompCert 3.18 tree.

    apply-export-clight.py TREE      edit TREE/cfrontend/PrintClight.ml and TREE/driver/Driver.ml
    apply-export-clight.py --files   print the two paths, relative to the tree

The script holds only our own lines.  CompCert's sources are under the INRIA Non-Commercial
License, so this repository holds none of their lines (no patch with context or removed lines);
each edit is a short anchor (a regular expression that must match exactly one line of the
pristine file) and our lines, inserted before or after that line.  No CompCert line is changed or
removed.  Before editing, the script checks the sha256 of each file against the file of the
CompCert 3.18 release (tarball sha256 564b312b...c1cf0, commit 14d61604); after editing, it checks
the sha256 of the result.  It fails, and writes nothing, if a hash differs or an anchor matches no
line or two lines.

What the lines do: the extracted Compiler.transf_clight_program calls PrintClight.print_if (the
extraction of Compiler.print_Clight) on the output of SimplExpr, the Clight program that it then
passes to SimplLocals.transf_program.  A second print_if, added after CompCert's and shadowing it
(PrintClight.ml has no .mli, so the module exports the last binding), calls CompCert's and then
export_hook on the same program.  The driver sets export_hook, for the option -export-clight
<file>, to clightgen's printer ExportClight.print_program (not normalized) writing <file>; it is an
error with two or more source files.  The option has a line in the help text.  No Rocq file
changes, so the extraction is unchanged and only OCaml code recompiles
(build-ccomp-cert.sh).
"""
import hashlib
import os
import re
import sys

# (path, sha256 of CompCert 3.18's file, sha256 after the edits)
FILES = [
    ("cfrontend/PrintClight.ml",
     "17d28e6c69abb8a773a69130b57f591f99c7e6b44a1279bb1f6b6f153456426d", "4fd49ecfbb286150767f5666fba2e9517adadad18285a5211b52aa96c0bf7560"),
    ("driver/Driver.ml",
     "d63f0b5ce7d656c6e1c6e357fbd1fc4520a4e99d491c8f9591053359676c953e", "b85ff11d52674192bf80f40198f250d830f034786b0520d49917341a927df40c"),
]

# (path, anchor, "before" or "after", our lines)
EDITS = [
    ("cfrontend/PrintClight.ml", r"^let print_if prog = ", "after", """\

(* ccomp-cert (audit/bridge/frontend/apply-export-clight.py of LeanCodegen): this
   print_if shadows the one above, so the extracted Compiler calls it; it calls the
   one above and then export_hook on the same program.  The driver sets export_hook
   for the option -export-clight; it does nothing otherwise. *)
let export_hook : (Clight.program -> unit) ref = ref (fun _ -> ())
let print_if prog = print_if prog; !export_hook prog
"""),
    ("driver/Driver.ml", r"^let nolink ", "before", """\
(* ccomp-cert: the destination of -export-clight, the Clight program that
   Compiler.transf_c_program passes to Compiler.transf_clight_program, written
   with ExportClight's printer (the printer of clightgen) *)
let option_export_clight : string option ref = ref None

"""),
    ("driver/Driver.ml", r"^  set_dest AsmToJSON\.destination ", "after", """\
  (* ccomp-cert: export the Clight program before SimplLocals, if requested *)
  PrintClight.export_hook :=
    (match !option_export_clight with
     | None -> (fun _ -> ())
     | Some file ->
         (fun prog ->
           let oc = open_out file in
           ExportClight.print_program (Format.formatter_of_out_channel oc)
                                      prog sourcename false;
           close_out oc));
"""),
    ("driver/Driver.ml", r"^  -sdump +Save ", "after", """\
  -export-clight <file>  Save the Clight program passed to SimplLocals
                 in <file>, in Coq syntax (the printer of clightgen)
"""),
    ("driver/Driver.ml", r'^  Exact "-sdump-folder", ', "before", """\
  Exact "-export-clight", String (fun s -> option_export_clight := Some s);
"""),
    ("driver/Driver.ml", r"ambiguous '-o' option", "after", """\
    if !option_export_clight <> None && !num_source_files >= 2 then
      fatal_error no_loc "the option -export-clight needs exactly one source file";
"""),
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main(argv):
    if argv[1:] == ["--files"]:
        for path, _, _ in FILES:
            print(path)
        return 0
    if len(argv) != 2:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    tree = argv[1]
    results = {}
    for path, before, after in FILES:
        with open(os.path.join(tree, path), "rb") as f:
            data = f.read()
        if sha(data) != before:
            print(f"apply-export-clight.py: {path}: sha256 {sha(data)}, not CompCert 3.18's {before}",
                  file=sys.stderr)
            return 1
        lines = data.decode("utf-8").splitlines(keepends=True)
        inserts = []
        for epath, anchor, where, text in EDITS:
            if epath != path:
                continue
            hits = [i for i, line in enumerate(lines) if re.search(anchor, line)]
            if len(hits) != 1:
                print(f"apply-export-clight.py: {path}: the anchor {anchor!r} matches {len(hits)} lines, not 1",
                      file=sys.stderr)
                return 1
            inserts.append((hits[0] + (1 if where == "after" else 0), text))
        for at, text in sorted(inserts, key=lambda p: p[0], reverse=True):
            lines[at:at] = [text]
        out = "".join(lines).encode("utf-8")
        if sha(out) != after:
            print(f"apply-export-clight.py: {path}: the result has sha256 {sha(out)}, not {after}",
                  file=sys.stderr)
            return 1
        results[path] = out
    for path, out in results.items():
        with open(os.path.join(tree, path), "wb") as f:
            f.write(out)
        print(f"edited {path}: {sum(t.count(chr(10)) for p, _, _, t in EDITS if p == path)} lines added, "
              f"sha256 {sha(out)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
