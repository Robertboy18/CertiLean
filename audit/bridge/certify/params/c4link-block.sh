# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# audit/bridge/certify/params/c4link-block.sh: the compose block of the link from each row's compilation equation to the release
# route, sourced by compose/run.sh (in its shell, at the repository root, with run.sh's tree, plugin
# and c45_bridge) after the front-end block, whose c4.sh writes build/frontend/c4/Compare<X>.vo and
# whose c5.sh --table writes build/frontend/c4/Entry<rowid>.vo.  params/check-c4link.sh: at each row
# of params/rows/ export_eq_<M> and compare_eq_<M> (the stage's copy <M>Wrap.prog of the
# pinned export is c4.sh's Compare<M>Wrap.E, by reflexivity), and rowgen.py
# release-check, params/release/ReleaseMake.v and <tag>_release_row of params/release/ReleaseRow_<M>.v (release.py's release
# application at tp := RowVal_<M>.asm13 with the compilation equation clight_asm_eq proved at
# Make(Row)), each in fail mode against trusted-compiled.txt.  It also checks (link 2)
# params/release/Witness.v (rowgen.py witness, ONE file over the 14 certify rows: at each row the
# row's <tag>_release_row at its type, asm13's behaviour, with link 2 at the row
# (ReleaseRow_<M>.RA.link2_at, the row's instance of ReleaseMake.v's ReleaseAt; each <tag>_release_row
# is that instance's release_at) and RowC's equation RowC.Compiler.transf_clight_program
# Compare<M>Wrap.E = OK asm13, each a Check; CompCert's own equation is OPEN and not used), and then
# audit/bridge/certify/artifact.sh at every row of the table over the AsmBridge set: the pinned
# ccomp's .s on the row's C program is byte for byte the row's asm13 printed by the pinned tree's own
# driver (PrintAsm.print_program of Asmexpand.expand_program), and one changed instruction and
# one changed immediate are rejected.  Any failure fails the compose.
# The rows are certify's table, never a hand list:
# check-c4link.sh links and proves the rows of audit/bridge/certify/entries.txt (`rowgen.py rows`), and
# artifact.sh checks those and the rows of rowgen/rows.txt that are no certify row (`rowgen.py rows
# --artifact`, WrapOf); a row of entries.txt without its recorded line of rowgen/rows.txt fails both.
# check-c4link.sh also checks ReleaseMake.v's composed theorem release_checked (link 3 as its premises)
# at Stock and each row's <tag>_release_checked, in fail mode.
# check-c4link.sh also runs `rowgen.py regen-check` (every
# generated file of params/ regenerated and `diff -r` with the committed rows/, release/ and at/ but
# their hand-written files: 0 lines), printed below as its "c4link: rowgen: regenerate, diff:" line.
# Then link 3
# at the imported check, each row's params/release/ReleaseBox_<M>.v (the row's <tag>_release with no Box
# premise, at the imported BridgeGeneralEntry.Entry.check_sound) when build/bridge/certify/box/rocq/
# BoxImport.vo exists (params/box-export.sh, ONE import for every row) ("c4link: Box N of 14").
C4_BRIDGE=$c45_bridge LEAN_IMPORT=$plugin bash audit/bridge/certify/params/check-c4link.sh "$tree" \
    build/bridge/certify/asmbridge-gate/all build/frontend/c4 build/bridge/certify/c4link > build/bridge/certify-c4link.log 2>&1 ||
  { tail -40 build/bridge/certify-c4link.log; echo "certify c4 link and release at Make(Row): FAILED (log: build/bridge/certify-c4link.log)"; exit 1; }
grep '^c4link: ok row \|^c4link: rowgen: \|^c4link: rows of \|^c4link: ok ReleaseMake\|^c4link: ok Witness\|^c4link: Box ' build/bridge/certify-c4link.log | cut -c1-400
tail -1 build/bridge/certify-c4link.log
c4l_rows=$(python3 audit/bridge/certify/params/rowgen.py rows --artifact) ||
  { echo "certify artifact rows: FAILED (rowgen.py rows --artifact: a row of entries.txt has no recorded line)"; exit 1; }
rm -rf build/bridge/certify/artifact
# shellcheck disable=SC2086
COMPCERT_TREE=$tree HELPER_EXPORTS="$root/build/helper-exports" sh audit/bridge/certify/artifact.sh build/bridge/certify/artifact \
    build/bridge/certify/asmbridge-gate/all build/frontend/asm/pinned build/frontend/include $c4l_rows > build/bridge/certify-artifact.log 2>&1 ||
  { tail -40 build/bridge/certify-artifact.log; echo "certify artifact check (link 2): FAILED (log: build/bridge/certify-artifact.log)"; exit 1; }
grep '^artifact: \(pinned ccomp\|Asm13.v\|Extr.v\|ok row \)' build/bridge/certify-artifact.log | cut -c1-400
tail -1 build/bridge/certify-artifact.log
