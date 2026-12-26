#!/usr/bin/env python3
"""Run one goal of the benchmark once, for a diagnosis, with extra options (not a measurement).

    python3 diag.py GOAL_ID [--method M] [--unlimited] [--option NAME=VALUE ...] [--cap S] [--slot]

The goal is set up as `run.py measure` does (the measured checkout is that of AUDIT_ROOT), with
`set_option NAME VALUE` for each `--option` after the imports. Lean runs at nice 19 with a
quarter of the default CPU weight, so that it takes little from measurements running at the same
time. With `--slot`, it waits for one of the measurement slots and runs as a measurement does (the
default weight), for a time to compare with the measured ones.
Its output goes to CORPUS_DIR/diag/<goal>__<method>.log, the JSON lines of the wrapper next to it.
"""

import argparse
import contextlib
import pathlib
import re
import tempfile

import run


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("goal")
    parser.add_argument("--method", default="verbose")
    parser.add_argument("--unlimited", action="store_true")
    parser.add_argument("--option", action="append", default=[])
    parser.add_argument("--cap", type=int, default=run.CAP)
    parser.add_argument("--slot", action="store_true")
    args = parser.parse_args()
    goal = next(g for g in run.load(run.CORPUS, {})["goals"] + run.control_goals() if g["id"] == args.goal)
    out = run.CORPUS_DIR / "diag"
    out.mkdir(parents=True, exist_ok=True)
    stem = re.sub(r"[^\w.-]", "_", f"{goal['id']}__{args.method}{'__u' if args.unlimited else ''}")
    events = out / f"{stem}.jsonl"
    events.unlink(missing_ok=True)
    options = "".join(f"set_option {o.replace('=', ' ', 1)}\n" for o in args.option)
    slot = run.measure_slot() if args.slot else contextlib.nullcontext()
    with slot, tempfile.TemporaryDirectory(prefix="nb-diag-") as tmp:
        f = run.goal_file(goal, pathlib.Path(tmp), args.method)
        text = f.read_text()
        _, body, _ = run.split_header(text)
        f.write_text(text[:body] + "\n" + options + text[body:])
        env = {"AUDIT_TARGET": f"{goal['occ']}:{goal['k']}", "AUDIT_METHOD": args.method}
        if args.unlimited:
            env["AUDIT_UNLIMITED"] = "1"
        rc, _, seconds, rss, stopped, cpu = run.lean_run(
            f, env, run.project_of(goal), run.MEMORY, events, cap=args.cap, log=str(out / f"{stem}.log"),
            background=not args.slot)
    print(f"rc {rc}, {seconds:.0f} s wall, {cpu or 0:.0f} s CPU after the start, peak {rss} MB"
          + (f", stopped ({stopped})" if stopped else "") + f"; log {out / stem}.log")


if __name__ == "__main__":
    main()
