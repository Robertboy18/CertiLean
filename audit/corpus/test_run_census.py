"""Tests of scripts/run_census.py with a stand-in for certify that takes time, takes memory, refuses or crashes.

    python3 audit/corpus/test_run_census.py

Every run is compared with the report that one run of the whole module gives.
"""

import json
import os
from pathlib import Path
import signal
import struct
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))
import run_census  # noqa: E402

TOOLCHAIN = Path(os.environ.get("LEAN_SYSROOT") or Path.home() / ".elan/toolchains" / (
    ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---"))

CERTIFY = r'''
import json, os, sys, time
modules = json.load(open(os.environ["MODULES"]))
arguments, module = sys.argv[1:-1], sys.argv[-1]
with open(os.environ["CALLS"], "a") as calls:
    calls.write(json.dumps(sys.argv[1:]) + "\n")
if "--unknown" in arguments:
    sys.exit(print("usage: certify <Module>", file=sys.stderr) or 2)
if module not in modules:
    sys.exit(print("certify: no source file for", module, file=sys.stderr) or 2)
index, count = map(int, arguments[arguments.index("--shard") + 1].split("/")) if "--shard" in arguments else (1, 1)
small = "--linked-heartbeats" in arguments
rows = []
for place, (name, does) in enumerate(sorted(modules[module].items())):
    if place % count == index - 1:
        if "crash" in does and not (small and "limits" in does):
            print("Stack overflow detected. Aborting.", file=sys.stderr, flush=True)
            os.abort()
        if not (small and "limits" in does):
            time.sleep(does.get("seconds", 0))
            memory = b"x" * int(does.get("gigabytes", 0) * 2 ** 30)
            time.sleep(0.3 if memory else 0)
            del memory
        rows.append(dict(name=name, nameComponents=[name], status=does.get("status", "certified"),
                         externs=does.get("externs", [])))
print("certify: %s: 1 linked publication retries in 5 thousand heartbeats (budget 9), 2 not run" % module,
      file=sys.stderr)
certified = sum(row["status"] == "certified" for row in rows)
externs = list(dict.fromkeys(e for row in rows for e in row["externs"]))
report = dict(module=module, functions=rows, certified=certified, notCertified=len(rows) - certified,
              trusted=dict(axioms=["propext"], csimp=[], externs=externs, initializerExterns=[], tableBodies=[],
                           otherModuleCalls=[]),
              trustPolicy=dict(standardOnly=True, extra=[]), auxiliaries=[])
if count > 1:
    names = sorted(modules[module]) + arguments.count("--other") * ["other"]
    sys.path.insert(0, os.environ["SCRIPTS"])
    from join_shards import digest
    report.update(shard="%d/%d" % (index, count), allFunctions=dict(number=len(names), digest=digest([n] for n in names)))
print(json.dumps(report))
if "--exit-one" in arguments:
    sys.exit(1)
'''


def functions(number, **special):
    """Functions f00, f01, ... that take no time. `special` says what single ones do."""
    return {f"f{k:02}": special.get(f"f{k:02}", dict(externs=[f"e{k % 3}"])) for k in range(number)}


def compiled(*imports):
    """The bytes of an .olean file with these imports, as Lean lays them out."""
    base, data = 0x10000, bytearray(104)

    def put(shape, *words, more=b""):
        """Add an object with these fields. Returns its address."""
        place = len(data)
        data.extend(struct.pack(f"<iHBB{len(words)}Q", 0, *shape, *words) + more + bytes(-len(more) % 8))
        return base + place

    def name(module):
        address = 1
        for part in module.split("."):
            letters = part.encode() + b"\0"
            text = put((1, 0, 249), len(letters), len(letters), len(part), more=letters)
            address = put((32, 2, 1), address, text, 0)
        return address

    items = [put((24, 1, 0), name(module), 1 << 8) for module in imports]
    root = put((72, 7, 0), put((1, 0, 246), len(items), len(items), *items), *[1] * 6, 0)
    data[:6] = b"olean\4"
    struct.pack_into("<3Q", data, 80, base, len(data) - 104, root)
    return bytes(data)


class RunCensus(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.temp = Path(temporary.name)
        self.out = self.temp / "out"
        (self.temp / "certify.py").write_text(CERTIFY)
        self.library, self.toolchain = self.temp / "library", self.temp / "toolchain/lib/lean"
        self.write({self.library / "CertiLean.olean": compiled("Init", "CertiLean.A"),
                    self.library / "CertiLean/A.olean": compiled("Init"),
                    self.toolchain / "Init.olean": compiled("Init.B"), self.toolchain / "Init/B.olean": compiled(),
                    self.toolchain / "Init/B.olean.private": b"one", self.toolchain / "Std/C.olean": compiled("Init")})
        self.env = {**os.environ, "MODULES": str(self.temp / "modules.json"), "CALLS": str(self.temp / "calls"),
                    "LEAN_PATH": os.pathsep.join(["./first", str(self.library)]), "LEAN_SRC_PATH": "././.:./sources",
                    "LEAN_SYSROOT": str(self.temp / "toolchain"), "SCRIPTS": str(SCRIPTS)}

    @staticmethod
    def write(files):
        for path, data in files.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)

    def census(self, modules, table=None, names=None, options=(), **limits):
        (self.temp / "modules.json").write_text(json.dumps(modules))
        table = table or {name: (1, 0.1, len(rows)) for name, rows in modules.items()}
        return run_census.Census(self.out, names or list(modules), table, self.program(), options, self.temp, self.env,
                                 **{**dict(workers=4, memory=8, tick=0.01), **limits})

    def program(self):
        return [sys.executable, "-S", "-E", str(self.temp / "certify.py")]

    def report(self, name):
        return json.loads((self.out / f"{name}.json").read_text())

    def whole(self, name):
        """The report of one run of the module, without limits."""
        run = subprocess.run([*self.program(), name], env=self.env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                             check=True)
        return json.loads(run.stdout)

    def calls(self):
        return [json.loads(line) for line in (self.temp / "calls").read_text().splitlines()]

    def log(self):
        rows = (self.out / "progress.log").read_text().splitlines()
        return [dict(zip(run_census.LOG, row.split("\t"))) for row in rows[1:]]

    def test_module_plans(self):
        """Only the matching module uses a plan. A changed search order invalidates a resume."""
        plans = self.temp / "plans"
        report = plans / "App.Tools.json"
        self.write({report: b"{}"})
        modules = {"App.Tools": functions(3), "App.Other": functions(1)}
        self.assertFalse(self.census(modules, plans=plans).run())
        self.assertCountEqual([call[2:] for call in self.calls()],
                              [["--plan", str(report.resolve()), "App.Tools"], ["App.Other"]])
        self.census(modules, plans=plans)
        report.write_text('{"functions":[]}')
        with self.assertRaisesRegex(ValueError, "another build"):
            self.census(modules, plans=plans)

    def test_order_and_parts(self):
        modules = dict(Short=functions(3), Long=functions(7), New=functions(2), Middle=functions(1))
        census = self.census(modules, dict(Short=(5, 0.1, 3), Long=(2000, 0.1, 7), Middle=(700, 0.1, 1)), workers=1)
        self.assertFalse(census.run())
        self.assertEqual([call[2:] for call in self.calls()],
                         [["New"], ["Middle"]] + [["--shard", f"{k}/4", "Long"] for k in (1, 2, 3, 4)] + [["Short"]])
        for name in modules:
            self.assertEqual(self.report(name), self.whole(name))
        self.assertFalse((self.out / "parts").exists())
        self.assertEqual({row["result"] for row in self.log()}, {"done"})
        self.assertEqual({row["skipped"] for row in self.log()}, {"2"})
        times = run_census.read_times(self.out / "times.tsv")
        self.assertEqual({name: row[2] for name, row in times.items()}, dict(Short=3, Long=7, New=2, Middle=1))

    def test_invalid_batch_retries_original_shards(self):
        """The single-report fixture ignores --shards. Never accept that as a batch."""
        census = self.census(dict(M=functions(4)), dict(M=(1200, 0.1, 4)), workers=1, batch_shards=2)
        self.assertFalse(census.run())
        self.assertEqual([call[2:-1] for call in self.calls()],
                         [["--shards", "1/2,2/2"], ["--shard", "1/2"], ["--shard", "2/2"]])
        self.assertEqual(self.report("M"), self.whole("M"))

    def test_wall_limit(self):
        """One endless function: the others keep their rows, and it gets the smaller limits."""
        modules = dict(M=functions(40, f17=dict(seconds=99, limits=1, externs=["late"])))
        self.assertFalse(self.census(modules, wall=1, workers=8).run())
        report = self.report("M")
        self.assertEqual(report.pop("smallerLimits"),
                         [dict(name="f17", options=run_census.LEAST, reason="wall limit (1 s)")])
        (self.temp / "modules.json").write_text(json.dumps(dict(M=functions(40, f17=dict(externs=["late"])))))
        self.assertEqual(report, self.whole("M"))

    def test_memory_limit(self):
        modules = dict(M=functions(6, f02=dict(gigabytes=0.4)), N=functions(4))
        self.assertTrue(self.census(modules, part_memory=0.2).run())
        self.assertEqual([row["name"] for row in self.report("M")["functions"]], ["f00", "f01", "f03", "f04", "f05"])
        reason = "memory limit (0 GB), then memory limit (0 GB)"
        self.assertEqual(self.report("M")["missing"], [dict(shard="3/6", reason=reason)])
        self.assertEqual((self.out / "missing.tsv").read_text(), f"M\t3/6\t{reason}\n")
        self.assertEqual(self.report("N"), self.whole("N"))
        self.assertGreaterEqual(max(float(row["gigabytes"]) for row in self.log()), 0.2)

    @unittest.skipUnless(Path("/proc/self/status").exists(), "reads /proc")
    def test_size_of_an_ended_process(self):
        """It has no size any more. What was read before must stay, not become 0, also for the shared files."""
        with subprocess.Popen([sys.executable, "-c", "import sys; sys.stdin.read()"], stdin=subprocess.PIPE) as process:
            self.assertEqual(list(run_census.used_memory([process.pid])), [process.pid])
            process.stdin.close()
            os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOWAIT)
            self.assertEqual(run_census.used_memory([process.pid]), {})
            self.assertEqual(process.wait(), 0)

    def test_crash(self):
        modules = dict(M=functions(20, f03=dict(crash=1), f11=dict(crash=1, limits=1)))
        self.assertTrue(self.census(modules).run())
        report = self.report("M")
        self.assertEqual(len(report["functions"]), 19)
        self.assertEqual([row["name"] for row in report["smallerLimits"]], ["f11"])
        self.assertIn("signal 6: Stack overflow detected", report["missing"][0]["reason"])

    def test_refused(self):
        census = self.census(dict(M=functions(2)), dict(M=(1, 0.1, 2), Gone=(5000, 0.1, 9)), ["Gone", "M"])
        self.assertFalse(census.run())
        self.assertRegex(census.summary(), r"^longest part M 1/1 with \d s, divided: none$")
        self.assertEqual((self.out / "missing.tsv").read_text(),
                         "Gone\tall\trefused: certify: no source file for Gone\n")
        self.assertIn("no source file for Gone", (self.out / "Gone.err").read_text())
        self.assertFalse((self.out / "Gone.json").exists())
        self.assertFalse(self.census(dict(M=functions(2)), None, ["Gone", "M"]).open)

    def test_hopeless_module(self):
        """A module that crashes whatever its functions do ends with a reason after a bounded number of runs."""
        modules = dict(M=functions(600, **{f"f{k:02}": dict(crash=1) for k in range(600)}), N=functions(2))
        self.assertTrue(self.census(modules).run())
        self.assertFalse((self.out / "M.json").exists())
        self.assertRegex((self.out / "missing.tsv").read_text(), "^M\tall\t.*signal 6: Stack overflow")
        self.assertLess(len(self.calls()), 20)
        self.assertEqual(self.report("N"), self.whole("N"))

    def test_wrong_number_of_functions(self):
        """The table can have an old number of functions. Only a function alone gets the smaller limits."""
        for number in (1, 2, 30, None):
            with self.subTest(number=number):
                self.out = self.temp / f"out{number}"
                modules = dict(M=functions(5, f03=dict(seconds=99, limits=1)))
                self.assertFalse(self.census(modules, dict(M=(1, 0.1, number)), wall=0.5, workers=8).run())
                self.assertEqual([row["name"] for row in self.report("M")["smallerLimits"]], ["f03"])
                self.assertEqual(len(self.report("M")["functions"]), 5)

    def test_idle_workers_help(self):
        modules = dict(M=functions(8, **{f"f{k:02}": dict(seconds=0.5) for k in range(8)}))
        census = self.census(modules, workers=9)
        with mock.patch.object(run_census, "HELP_AFTER", 0.3):
            started = time.monotonic()
            self.assertFalse(census.run())
        self.assertLess(time.monotonic() - started, 3)
        self.assertRegex(census.summary(),
                         r"^longest part M \d/8 with \d s, divided: M 1/1 after \d s \(workers are idle\)$")
        self.assertEqual(self.report("M"), self.whole("M"))
        self.assertIn("not needed", {row["result"] for row in self.log()})

    def test_room(self):
        """Parts wait for the memory that they are expected to need. One that needs more waits for its turn."""
        modules = {name: functions(1, f00=dict(gigabytes=0.3)) for name in "AB"}
        self.assertFalse(self.census(modules, dict.fromkeys(modules, (1, 0.5, 1)), memory=1.0).run())
        self.assertEqual({row["result"] for row in self.log()}, {"done"})
        self.out = self.temp / "short"
        census = self.census(modules, dict.fromkeys(modules, (1, 0.01, 1)), memory=0.45)
        watch, wait4 = census.watch, os.wait4

        def simultaneous():
            # Sample both peaks together once, even if a child has already exited.
            # Reap stopped children normally and use real measurements on retries.
            census.watch = watch
            peaks = {part.process.pid: (0.3, 0) for part in census.running}
            self.assertEqual(len(peaks), 2)
            with mock.patch.object(run_census, "used_memory", return_value=peaks), \
                    mock.patch.object(os, "wait4", side_effect=lambda pid, flags:
                                      (0, 0, None) if flags == os.WNOHANG else wait4(pid, flags)):
                watch()

        census.watch = simultaneous
        self.assertFalse(census.run())
        self.assertIn("waits for room", {row["result"] for row in self.log()})
        for name in modules:
            self.assertEqual(self.report(name), self.whole(name))

    def test_room_without_a_measurement(self):
        """Such a part counts with an estimate for a kernel check at the ceiling, and never blocks a run."""
        for options, room in ((), 25), (["--kernel-heartbeats", "50000"], 7), (["--kernel-heartbeats", "0"], 34):
            self.out = self.temp / f"out{room}"
            census = self.census(dict(A=functions(1), B=functions(1)), dict(A=(1, None, 1), B=(1, 1.0, 1)),
                                 options=options, memory=60)
            self.assertEqual([round(module.room, 1) for module in census.modules], [room, 1.3])
        modules = {name: functions(1, f00=dict(seconds=0.2)) for name in "ABC"}
        self.out = self.temp / "few"
        census = self.census(modules, dict.fromkeys(modules, (1, None, 1)), memory=30)
        together, watch = [], census.watch
        census.watch = lambda: (together.append(len(census.running)), watch())
        self.assertFalse(census.run())
        self.assertEqual(max(together), 1)

    def test_resume(self):
        """A run that is stopped goes on with the parts that are left, with another table too."""
        modules = dict(M=functions(9, f04=dict(seconds=3, limits=1), f07=dict(seconds=99)), N=functions(3))
        census = self.census(modules, dict(M=(2000, 0.1, 9), N=(1, 0.1, 3)), wall=1.2)
        with mock.patch.object(run_census.Census, "show", side_effect=KeyboardInterrupt), \
                mock.patch.object(run_census.time, "monotonic", side_effect=self.faster(60)):
            with self.assertRaises(KeyboardInterrupt):
                census.wall = 1e9
                census.run()
        self.assertFalse(census.running)
        kept = {path.name for path in (self.out / "parts").glob("*.json")}
        self.assertTrue(kept)
        before = len(self.calls())
        census = self.census(modules, dict(M=(5000, 0.1, 9), N=(1, 0.1, 3)), wall=1.2)
        self.assertTrue(census.run())
        again = {f"M.shard-{call[call.index('--shard') + 1].replace('/', '-')}.json" for call in self.calls()[before:]
                 if "--shard" in call}
        self.assertFalse(kept & again)
        report = self.report("M")
        self.assertEqual([row["name"] for row in report["functions"]], [f"f{k:02}" for k in range(9) if k != 7])
        self.assertEqual([row["name"] for row in report["smallerLimits"]], ["f04"])
        self.assertEqual(self.report("N"), self.whole("N"))
        with self.assertRaisesRegex(ValueError, "other options \\(bin/certify\\)"):
            self.census(modules, options=["--statements"])

    def test_resume_after_subset(self):
        """Finishing N must not discard the first completed shard of M."""
        modules = dict(M=functions(2), N=functions(1))
        census = self.census(modules, dict(M=(1200, 0.1, 2)), names=["M"], workers=1)
        with mock.patch.object(census, "settle", side_effect=[None, KeyboardInterrupt]), \
                self.assertRaises(KeyboardInterrupt):
            census.run()
        saved = self.out / "parts/M.shard-1-2.json"
        self.assertTrue(saved.exists())
        self.assertFalse(self.census(modules, names=["N"]).run())
        self.assertTrue(saved.exists())
        self.assertFalse(self.census(modules, names=["M"]).run())
        self.assertEqual(sum("1/2" in call for call in self.calls()), 1)
        self.assertEqual(self.report("M"), self.whole("M"))
        self.assertFalse((self.out / "parts").exists())

    def test_strict_requires_direct_check(self):
        """Never give a successful collection exit status the meaning of a strict verdict."""
        modules = dict(M=functions(1))
        for cached in (False, True):
            if cached:
                self.assertFalse(self.census(modules).run())
            with self.subTest(cached=cached), self.assertRaisesRegex(ValueError, "certify --strict"):
                self.census(modules, options=["--strict"]).run()

    def test_failed_child_with_json(self):
        """A complete report does not override a failing exit status."""
        modules = dict(M=functions(1))
        for _ in range(2):
            self.assertTrue(self.census(modules, options=["--exit-one"]).run())
            self.assertFalse((self.out / "M.json").exists())
            self.assertIn("exit code 1", (self.out / "M.failed").read_text())

    def test_other_options(self):
        """Two lists of options are the same only when all of them are, with their spaces."""
        modules, options = dict(M=functions(1)), ["--package", "a b"]
        self.assertFalse(self.census(modules, options=options).run())
        self.assertFalse(self.census(modules, options=options).open)
        for other in ([], ["--package", "a", "b"], ["--package a", "b"], options + ["--ground"]):
            with self.subTest(other=other), self.assertRaisesRegex(ValueError, "other options \\(bin/certify\\)"):
                self.census(modules, options=other)

    def packages(self):
        """A package `App` whose modules import a module of a package `Other`, which imports another one."""
        self.write({**{self.temp / f"App/{name}.lean": b"import Other.Helper\n" for name in "AB"},
                    self.temp / "Other/Helper.lean": b"import Other.Deep\n",
                    self.library / "Other/Helper.olean": compiled("Init", "Other.Deep"),
                    self.library / "Other/Deep.olean": compiled("Init"),
                    self.library / "Other/Deep.olean.private": b"one"})
        return {name: functions(2) for name in ("App.A", "App.B")}

    def interrupted(self, modules):
        """A run of these modules that is stopped when the first of them has its report."""
        census = self.census(modules, workers=1)
        end = census.end

        def stop(module, reason=None):
            end(module, reason)
            raise KeyboardInterrupt

        with mock.patch.object(census, "end", stop), self.assertRaises(KeyboardInterrupt):
            census.run()
        self.assertEqual([path.name for path in self.out.glob("*.json")], ["App.A.json"])

    def test_another_build(self):
        """After a change of any file that certify reads, no run goes on with the reports of the build before it."""
        modules = self.packages()
        self.interrupted(modules)
        certify = self.temp / "certify.py"
        changes = {self.library / "Other/Helper.olean": "Other/Helper.olean",  # App.A and App.B import only this one
                   self.library / "Other/Deep.olean.private": "Other/Deep.olean",
                   self.library / "Other/Deep.ir": "Other/Deep.olean",  # a new file
                   self.library / "CertiLean/A.olean": "CertiLean/A.olean",
                   self.toolchain / "Init/B.olean.private": "Init/B.olean",
                   self.temp / "App/A.lean": "App/A.lean", self.temp / "Other/Helper.lean": "Other/Helper.lean",
                   self.temp / "sources/Other/Deep.lean": "Other/Deep.lean",  # a new file, where commands look for it
                   self.temp / "lake-manifest.json": "bin/certify", certify: "bin/certify"}
        for path, name in changes.items():
            with self.subTest(path=path):
                before = path.read_bytes() if path.exists() else None
                self.write({path: (before or b"") + b"# two"})
                with self.assertRaisesRegex(ValueError, f"another build or with other options \\({name}\\)$"):
                    self.census(modules)
                if before is None:
                    path.unlink()
                else:
                    path.write_bytes(before)
        # certify reads none of these: no import leads to them, and it takes a listed module from its source
        self.write({self.toolchain / "Std/C.olean": b"two", self.library / "App/A.olean": b"two",
                    self.library / "CertiLean/Old.olean": b"left by another version of Lean"})
        census = self.census(modules)
        self.assertEqual([module.name for module in census.open], ["App.B"])
        self.assertFalse(census.run())

    def test_another_list(self):
        """A run can get another list of modules. The build must be that of all reports in the directory."""
        modules = self.packages()
        self.assertFalse(self.census(modules, names=["App.A"]).run())
        self.assertEqual([module.name for module in self.census(modules).open], ["App.B"])
        self.assertEqual([module.name for module in self.census(modules, names=["Init.B"]).open], ["Init.B"])
        for text in (b"import Other.Deep\n", b"import Other.New\n"):  # the second has no line in build.txt
            self.write({self.temp / "App/A.lean": text})
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "another build.*\\(App/A.lean\\)$"):
                self.census(modules, names=["Init.B"])
        good = (self.out / "build.txt").read_text()
        for text in ("certify 0 --json --blockers\n", good + "bin/certify\tother\n"):  # an earlier version, two builds
            (self.out / "build.txt").write_text(text)
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "build.txt is not as this version of the"):
                self.census(modules)

    def test_results_without_a_seal(self):
        """No run goes on with a report, a reason or a part when build.txt lacks a line for one of the files that it
        depends on, whatever the other lines say."""
        modules = self.packages()
        self.interrupted(modules)
        seal, parts = self.out / "build.txt", self.out / "parts"
        good = {row.split("\t")[0]: row for row in seal.read_text().splitlines(True)}
        needed = ["App/A.lean", "CertiLean.olean", "CertiLean/A.olean", "Init.lean", "Init.olean", "Init/B.lean",
                  "Init/B.olean", "Other/Deep.lean", "Other/Deep.olean", "Other/Helper.lean", "Other/Helper.olean",
                  "bin/certify"]
        self.assertEqual(set(good) - set(needed), {"App/B.lean"})  # App.B has no result
        for lacks in (None, needed, *([name] for name in needed)):
            text = None if lacks is None else "".join(row for name, row in good.items() if name not in lacks)
            lines = f"results for App.A, but build.txt has no line for {', '.join((lacks or needed)[:10])}"
            for file in ("App.A.json", "App.A.failed", "parts/App.A.shard-2-4.json", "parts/App.A.shard-1-1.failed",
                         "parts/App.A.shard-1-1.why"):
                for options in ([], ["--statements"]):
                    same = not options or "bin/certify" in (lacks or needed)
                    with self.subTest(lacks=lacks, file=file, options=options):
                        for path in [*self.out.glob("*.json"), *self.out.glob("*.failed"), *parts.iterdir()]:
                            path.unlink()
                        (self.out / file).write_text("{}")
                        seal.unlink() if text is None else seal.write_text(text)
                        with self.assertRaisesRegex(ValueError, lines if same else "other options \\(bin/certify\\)"):
                            self.census(modules, options=options)
                        self.assertEqual(seal.read_text() if seal.exists() else None, text)
                        seal.write_text("".join(good.values()))
        seal.write_text("".join(row for name, row in good.items() if name != "App/B.lean"))
        self.census(modules)  # no result depends on this line
        good = "".join(good.values())
        self.assertEqual(seal.read_text(), good)
        (parts / "App.A.shard-1-1.why").unlink()
        seal.unlink()
        census = self.census(modules)  # without results, a directory gets a new seal
        self.assertEqual(seal.read_text(), good)
        self.assertEqual([module.name for module in census.open], ["App.A", "App.B"])

    def test_file_changes_while_the_imports_are_read(self):
        """A file gets another import after its imports were read. The seal has the digest of what was read, not of
        a file whose imports nobody watches, and no result is taken."""
        modules = self.packages()
        self.census(modules)
        good = (self.out / "build.txt").read_text()
        for function, file, data in (("source_imports", self.temp / "App/A.lean", b"import Other.New\n"),
                                     ("compiled_imports", self.library / "Other/Helper.olean", compiled("Other.New"))):
            with self.subTest(function=function):
                self.out, before, find = self.temp / function, file.read_bytes(), getattr(run_census, function)

                def edit(read, path):
                    if path == file:
                        self.write({file: data})
                    return find(read, path)

                with mock.patch.object(run_census, function, edit):
                    census = self.census(modules)
                self.assertEqual(file.read_bytes(), data)
                self.assertEqual((self.out / "build.txt").read_text(), good)
                with self.assertRaisesRegex(ValueError, "changed while this ran"):
                    census.run()
                self.assertFalse([*self.out.glob("*.json"), *self.out.glob("parts/*.json")])
                self.write({file: before})

    def test_files_change_between_two_reads(self):
        """Each file is as build.txt says when it is read, but never all of them at once: no result is taken again."""
        modules, manifest, source = self.packages(), self.temp / "lake-manifest.json", self.temp / "App/A.lean"
        self.write({manifest: b"first"})
        self.census(modules).run()
        find = run_census.source_imports

        def edit(read, path):
            if path == source:
                self.write({source: read + b"-- edited\n", manifest: b"first"})
            return find(read, path)

        self.write({manifest: b"second"})
        with mock.patch.object(run_census, "source_imports", edit):
            with self.assertRaisesRegex(ValueError, "changed while this read them"):
                self.census(modules)

    def test_build_changes_between_two_results(self):
        """Two parts end between two looks at them, and a file changes after the first: neither result is taken."""
        census = self.census(self.packages(), tick=2)
        ended, seen = census.ended, []

        def change(part, *more):
            seen.append(part)
            if len(seen) == 2:
                self.write({self.library / "Other/Deep.olean.private": b"second"})
            return ended(part, *more)

        census.ended = change
        with self.assertRaisesRegex(ValueError, "changed while this ran"):
            census.run()
        self.assertEqual(len(seen), 2)
        self.assertFalse([*self.out.glob("*.json"), *self.out.glob("parts/*.json")])

    def test_build_changes_before_a_limit(self):
        """A part that a limit stops after a change of the build leaves no reason behind."""
        modules = {**self.packages(), "App.B": functions(1, f00=dict(seconds=99))}
        census = self.census(modules, names=["App.B"], wall=0.5)
        self.write({self.library / "Other/Deep.olean.private": b"second"})
        with self.assertRaisesRegex(ValueError, "changed while this ran"):
            census.run()
        self.assertFalse([*self.out.glob("*.failed"), *self.out.glob("parts/*.failed"), *self.out.glob("parts/*.why")])

    def test_part_and_its_parts_end_together(self):
        """A part and those that idle workers made of it end between two looks at them. The first result counts."""
        modules = dict(M=functions(5, **{f"f{k:02}": dict(seconds=0.4) for k in range(5)}))
        census = self.census(modules, workers=9, tick=1.5)
        with mock.patch.object(run_census, "HELP_AFTER", 0):
            self.assertFalse(census.run())
        self.assertEqual(self.report("M"), self.whole("M"))
        self.assertEqual([(row["part"], row["result"]) for row in self.log()],
                         [("1/1", "workers are idle, divided"), ("1/1", "done")] +
                         [(f"{k}/5", "not needed") for k in range(1, 6)])

    def test_build_changes_during_a_run(self):
        """The result of a part that ran while a file changed, appeared or went away is not taken. One can appear in
        a place that Lean searches before the one of the build."""
        modules = self.packages()
        for path in (self.library / "Other/Deep.olean.private", self.library / "Other/Deep.ir",
                     self.temp / "certify.py", self.temp / "first/Other/New.olean", self.toolchain / "Init/B.olean"):
            with self.subTest(path=path):
                self.out = self.temp / f"out {path.name}"
                census = self.census(modules)
                if path.name == "B.olean":
                    path.unlink()
                else:
                    self.write({path: (path.read_bytes() if path.exists() else b"") + b"# two"})
                with self.assertRaisesRegex(ValueError, "changed while this ran"):
                    census.run()
                self.assertFalse(list(self.out.glob("*.json")))

    def test_imports_of_a_source(self):
        nested = "/- one /- import A -/ import B -/\n-- import C\nimport D.«E-F.G»--\nimport H/-I-/"
        new = ("module\n\nprelude\npublic import A\nmeta import B\npublic meta import C\nimport all D₁'\n\n"
               "public section\nimport E")
        for text, imports in (("", {"Init"}), ("def x := 1 -- import A", {"Init"}), ("/-! one -/ import A", {"Init"}),
                              ("prelude\nimport A.B open C", {"A/B"}), (nested, {"Init", "D/E-F.G", "H"}),
                              (new, {"A", "B", "C", "D₁'"}), ("import A\n#eval 1", {"Init", "A"}),
                              ("import Vendor™\nimport MyLib.Other", {"Init", "Vendor™", "MyLib/Other"}),
                              ("import Å.ℝ!\nimport 𝒜?.«a b».C\nimport αₙ.B", {"Init", "Å/ℝ!", "𝒜?/a b/C", "αₙ/B"}),
                              ("/-/- one -/ import A", {"Init", "A"}), ("imports A\nimport B", {"Init"}),
                              ("-- one\rdef ignored\nimport A\n", {"Init", "A"}),
                              ("-- one\r\nimport A\r\n-- two\r\r\nimport B\r\ndef x := 1", {"Init", "A", "B"})):
            with self.subTest(text=text):
                self.assertEqual(run_census.source_imports(text.encode(), "X.lean"), imports)
        for text, line in (("import A\n/- import B", 2), ("import", 1), ("import A.\nimport B", 1), ("import «A", 1),
                           ("import A\nimport B⟩\nimport C", 2), ("import λ\nimport B", 1), ("import A-B\nimport C", 1),
                           ("module\nimport all\nimport A", 3), ("import A\nimport 1", 2)):
            with self.subTest(text=text):
                with self.assertRaisesRegex(ValueError, f"the imports of X.lean are not known: line {line} has"):
                    run_census.source_imports(text.encode(), "X.lean")
        modules = self.packages()
        (self.temp / "App/B.lean").write_bytes(b"import Other.Helper/- one")
        with self.assertRaisesRegex(ValueError, "the imports of .*/App/B.lean are not known"):
            self.census(modules)
        for name in ("A..B", "«A", "A.B»", "A."):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, f"^{name} is not the name of a module$"):
                self.census(modules, names=["App.A", name])

    def test_imports_of_a_compiled_file(self):
        """Its imports are read, or it is an error that names the file: none is overlooked."""
        self.assertEqual(run_census.compiled_imports(compiled("Init", "A.B-é.C"), "X.olean"), {"Init", "A/B-é/C"})
        self.assertEqual(run_census.compiled_imports(compiled(), "X.olean"), set())
        good = compiled("Init", "A.B")
        root = struct.unpack_from("<Q", good, 96)[0] - 0x10000
        name = good.index(b"Init\0") - 24  # where the characters of a name start, less those of its sizes
        for bad in (b"", b"one", good[:200], good.replace(b"olean\4", b"olean\2"),
                    good[:name] + struct.pack("<Q", 2 ** 20) + good[name + 8:],
                    good[:root + 6] + b"\x08" + good[root + 7:], good[:96] + struct.pack("<Q", 2 ** 63) + good[104:]):
            with self.subTest(bad=bad):
                with self.assertRaisesRegex(ValueError, "the imports of X.olean are not known"):
                    run_census.compiled_imports(bad, "X.olean")
        modules = self.packages()
        (self.library / "Other/Deep.olean").write_bytes(b"one")
        with self.assertRaisesRegex(ValueError, "the imports of .*/Other/Deep.olean are not known"):
            self.census(modules)

    @unittest.skipUnless((TOOLCHAIN / "src/lean/Init.lean").exists(), "reads the files of the toolchain")
    def test_imports_of_the_toolchain(self):
        """The compiled file and the source of each module of the toolchain have the same imports."""
        names = run_census.toolchain_modules(dict(LEAN_SYSROOT=str(TOOLCHAIN)))
        self.assertGreater(len(names), 1000)
        for name in names:
            path = run_census.module_path(name)
            compiled_file, source = TOOLCHAIN / f"lib/lean/{path}.olean", TOOLCHAIN / f"src/lean/{path}.lean"
            self.assertEqual(run_census.compiled_imports(compiled_file.read_bytes(), compiled_file),
                             run_census.source_imports(source.read_bytes(), source), name)

    def test_parts_of_two_modules(self):
        """Parts that do not have the same functions of the module do not join."""
        modules = dict(M=functions(6), N=functions(2))
        census = self.census(modules, dict(M=(2000, 0.1, 6), N=(1, 0.1, 2)), workers=1)
        start = census.start

        def other(part):
            census.options = ["--json", "--blockers"] + ["--other"] * (part.label == "3/4")
            start(part)

        census.start = other
        self.assertTrue(census.run())
        self.assertFalse((self.out / "M.json").exists())
        self.assertRegex((self.out / "missing.tsv").read_text(), "^M\tall\t.*do not fit together.*shard 3/4\n$")
        self.assertEqual(self.report("N"), self.whole("N"))

    def test_toolchain_libraries(self):
        """Selecting Lake or Lean leaves the default census intact. Lake source edits invalidate reports."""
        lake = self.toolchain.parents[1] / "src/lean/lake/Lake/Build/Trace.lean"
        self.write({self.toolchain / "Lake.olean": compiled(), self.toolchain / "Lean.olean": compiled(),
                    self.toolchain / "Lake/Build/Trace.olean": compiled(), lake: b"import Init"})
        self.assertEqual(run_census.toolchain_modules(self.env, ["Lake"]), ["Lake", "Lake.Build.Trace"])
        self.assertEqual(run_census.toolchain_modules(self.env, ["Lean"]), ["Lean"])
        (self.toolchain / "LakeMain.olean").write_bytes(compiled())
        installed = run_census.toolchain_modules(self.env, None)
        self.assertIn("LakeMain", installed)
        self.assertIn("Lake.Build.Trace", installed)
        self.assertEqual(installed, sorted(set(installed)))
        self.assertEqual(run_census.toolchain_modules(self.env), ["Init", "Init.B", "Std", "Std.C"])

        def digest():
            files = run_census.Files(self.temp, self.env, self.temp / "certify.py")
            return files.digest("Lake/Build/Trace.lean")

        before = digest()
        lake.write_bytes(b"import Init.B")
        self.assertNotEqual(before, digest())

    def test_choice_of_modules_and_functions(self):
        """The list is that of the toolchain, not of the table. No option of the caller leaves functions out."""
        self.assertEqual(run_census.toolchain_modules(self.env), ["Init", "Init.B", "Std", "Std.C"])
        for options in (["--shard", "1/2"], ["--statements", "--functions", "names"]):
            with self.subTest(options=options), self.assertRaisesRegex(ValueError, "leave functions out"):
                self.census(dict(M=functions(2)), options=options)
        with self.assertRaisesRegex(ValueError, "does not take these options: --json --blockers --unknown"):
            self.census(dict(M=functions(2)), options=["--unknown"]).run()
        self.assertFalse((self.out / "M.failed").exists())

    def test_missing_after_an_interruption(self):
        """What is missing comes from the reports, also when a run stops right after it wrote one."""
        crash = dict(crash=1)
        modules = dict(M=functions(6, f02=crash), N=functions(4, f00=crash, f01=crash, f02=crash, f03=crash))
        for name, end in (("M", "json"), ("N", "failed")):
            with self.subTest(name=name):
                self.out = self.temp / name
                census = self.census({name: modules[name]})
                with mock.patch.object(census, "write_missing", side_effect=KeyboardInterrupt), \
                        self.assertRaises(KeyboardInterrupt):
                    census.run()
                self.assertTrue((self.out / f"{name}.{end}").exists())
                self.assertEqual((self.out / "missing.tsv").read_text(), "")
                census = self.census({name: modules[name]})
                self.assertFalse(census.open)
                self.assertRegex((self.out / "missing.tsv").read_text(), f"^{name}\t(3/6|all)\t.*Stack overflow")
                self.assertTrue(census.run())
                (self.out / f"{name}.{end}").unlink()
                self.assertTrue(self.census({name: functions(6)}).open)

    @staticmethod
    def faster(factor):
        """A clock that runs faster, so that the first message of the driver comes soon."""
        clock, start = time.monotonic, time.monotonic()
        return lambda: start + factor * (clock() - start)

    def test_no_process_is_left(self):
        """The processes of a driver that is killed end with it."""
        modules = dict(M=functions(1, f00=dict(seconds=60)))
        (self.temp / "modules.json").write_text(json.dumps(modules))
        code = (f"import sys; sys.path.insert(0, {str(SCRIPTS)!r}); import os, run_census, signal; "
                "signal.signal(signal.SIGINT, signal.default_int_handler); "  # a shell's background job ignores it
                f"run_census.Census({str(self.out)!r}, ['M'], {{}}, {self.program()!r}, (), "
                f"{str(self.temp)!r}, dict(os.environ), tick=0.01).run()")
        for how, linux in ((signal.SIGINT, False), (signal.SIGKILL, True)):
            if linux and not sys.platform.startswith("linux"):
                continue
            (self.temp / "calls").write_text("")
            driver = subprocess.Popen([sys.executable, "-c", code], env=self.env, stderr=subprocess.DEVNULL)
            deadline = time.monotonic() + 20
            while not self.calls() and time.monotonic() < deadline:
                time.sleep(0.02)
            driver.send_signal(how)
            driver.wait(20)
            time.sleep(0.2)
            left = subprocess.run(["ps", "-eo", "args"], stdout=subprocess.PIPE, universal_newlines=True).stdout
            self.assertNotIn(str(self.temp / "certify.py") + " --json", left)


if __name__ == "__main__":
    unittest.main()
