#!/usr/bin/env python3
"""Compile the vertex library sequentially, with resumable source-aware records.

This is optional build orchestration, not a mathematical checker or a premise
of any theorem. All verification is performed by the repository's pinned Lean
compiler. Ordinary `lake build Ununfoldability.Vertex` checks the same sources.

Run with `lake env python3 scripts/vertex/minima/check_lean.py`. The script also
enters Lake's environment automatically when run directly. Compilation records
and logs stay under .lake; no generated verdict is imported by Lean.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[3]
PREFIX = "Ununfoldability.Vertex"
BUILD = ROOT / ".lake/build/lib/lean"
RECORD = ROOT / ".lake/vertex-checks.json"
LOGS = ROOT / ".lake/vertex-check-logs"
IMPORT = re.compile(r"^(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def local_dependencies(module: str) -> list[str]:
    return [name for name in IMPORT.findall(source_path(module).read_text())
            if source_path(name).is_file()]


def sources() -> list[str]:
    paths = [ROOT / "Ununfoldability/Vertex.lean"]
    paths.extend((ROOT / "Ununfoldability/Vertex").rglob("*.lean"))
    return sorted(str(p.relative_to(ROOT).with_suffix("")).replace("/", ".")
                  for p in paths)


def select_modules(modules: list[str], phase: str, pattern: str | None) -> list[str]:
    def selected(name: str) -> bool:
        short = name.removeprefix(PREFIX + ".")
        if phase == "support":
            keep = short == "Minima.Data" or short.startswith("Minima.Data.")
        elif phase == "incidence":
            keep = short == "Minima.IncidenceData" or short.startswith("Minima.IncidenceData.")
        elif phase == "residual":
            keep = short in {"Minima.Residuals", "Minima.ResidualData"}
        elif phase == "geometry":
            keep = name != PREFIX and not (
                short == "Minima.Data" or short.startswith("Minima.Data.") or
                short == "Minima.IncidenceData" or short.startswith("Minima.IncidenceData.") or
                short in {"Minima.ResidualData", "Minima.Residuals"})
        else:
            keep = True
        return keep and (pattern is None or re.search(pattern, name) is not None)

    return [name for name in modules if selected(name)]


def dependency_order(roots: list[str]) -> list[str]:
    result: list[str] = []
    complete: set[str] = set()
    visiting: set[str] = set()

    def visit(name: str) -> None:
        if name in complete:
            return
        if name in visiting:
            raise RuntimeError(f"Cyclic local imports at {name}")
        visiting.add(name)
        for dep in sorted(local_dependencies(name)):
            visit(dep)
        visiting.remove(name)
        complete.add(name)
        result.append(name)

    for name in roots:
        visit(name)
    return result


def artifacts(module: str) -> list[Path]:
    stem = BUILD / module.replace(".", "/")
    return [Path(str(stem) + suffix)
            for suffix in (".olean", ".olean.private", ".olean.server", ".ilean")]


def artifact_hashes(module: str) -> dict[str, str]:
    return {str(path.relative_to(ROOT)): digest(path.read_bytes())
            for path in artifacts(module) if path.is_file()}


def save_record(record: dict) -> None:
    RECORD.parent.mkdir(parents=True, exist_ok=True)
    temporary = RECORD.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    temporary.replace(RECORD)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=["all", "geometry", "support", "incidence", "residual"],
                        default="all")
    parser.add_argument("--only", help="Regular expression selecting root module names; dependencies are included")
    parser.add_argument("--list", action="store_true", help="Print the dependency order without compiling")
    parser.add_argument("--fresh", action="store_true", help="Recheck matching records instead of resuming")
    parser.add_argument("--timeout-seconds", type=int, default=0,
                        help="Optional timeout for each compiler process; 0 means no limit")
    parser.add_argument("--memory-mb", type=int, default=0,
                        help="Optional Lean -M memory limit; 0 leaves Lean's default")
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    roots = select_modules(sources(), args.phase, args.only)
    if not roots:
        parser.error("No modules match the selection")
    order = dependency_order(roots)
    if args.list:
        print("\n".join(order))
        return 0
    if not os.environ.get("LEAN_PATH") and not args.inside_lake:
        return subprocess.call(["lake", "env", sys.executable, str(Path(__file__).resolve()),
                                *sys.argv[1:], "--inside-lake"], cwd=ROOT)
    compiler = shutil.which("lean")
    if compiler is None:
        parser.error("Lean is unavailable; run this command in the repository's Lake environment")
    version = subprocess.check_output([compiler, "--version"], text=True).strip()
    expected = (ROOT / "lean-toolchain").read_text().strip().rsplit(":", 1)[-1].removeprefix("v")
    if not re.search(r"\b" + re.escape(expected) + r"\b", version):
        parser.error(f"Wrong Lean version: expected {expected}; found {version}")
    RECORD.parent.mkdir(parents=True, exist_ok=True)
    lock = (RECORD.parent / "vertex-checks.lock").open("w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        parser.error("Another sequential vertex verification is running")
    context = digest((version + "\n" + (ROOT / "lean-toolchain").read_text() + "\n" +
                      (ROOT / "lake-manifest.json").read_text()).encode())
    record = json.loads(RECORD.read_text()) if RECORD.is_file() else {"format": 1, "modules": {}}
    LOGS.mkdir(parents=True, exist_ok=True)
    fingerprints: dict[str, str] = {}
    checked = reused = 0
    start = time.monotonic()
    for index, module in enumerate(order, 1):
        source_sha = digest(source_path(module).read_bytes())
        deps = {dep: fingerprints[dep] for dep in local_dependencies(module)}
        fingerprint = digest(json.dumps([context, source_sha, deps], sort_keys=True).encode())
        fingerprints[module] = fingerprint
        old = record["modules"].get(module, {})
        current_artifacts = artifact_hashes(module)
        if (not args.fresh and old.get("status") == "checked" and
                old.get("fingerprint") == fingerprint and current_artifacts and
                old.get("artifacts") == current_artifacts):
            reused += 1
            print(f"[{index}/{len(order)}] unchanged {module}", flush=True)
            continue
        output = artifacts(module)[0]
        output.parent.mkdir(parents=True, exist_ok=True)
        for path in artifacts(module):
            path.unlink(missing_ok=True)
        log = LOGS / (module + ".log")
        # A single compiler process can otherwise elaborate many proof
        # commands asynchronously and exceed the intended memory bound.
        # IDE information files are unnecessary for proof verification and
        # retain large elaboration trees for generated certificate literals.
        command = [compiler, "-j", "1", "-D", "Elab.async=false",
                   "-o", str(output)]
        if args.memory_mb:
            command.extend(["-M", str(args.memory_mb)])
        command.append(str(source_path(module).relative_to(ROOT)))
        print(f"[{index}/{len(order)}] checking {module}", flush=True)
        began = time.monotonic()
        try:
            with log.open("w") as stream:
                proc = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                                      timeout=args.timeout_seconds or None)
            code = proc.returncode
        except subprocess.TimeoutExpired:
            code = -1
            with log.open("a") as stream:
                stream.write("\nCompiler timeout.\n")
        elapsed = round(time.monotonic() - began, 3)
        record["modules"][module] = {
            "status": "checked" if code == 0 else "failed", "exit_code": code,
            "source_sha256": source_sha, "fingerprint": fingerprint, "dependencies": deps,
            "lean_version": version, "elapsed_seconds": elapsed,
            "compiler_scheduling": {"threads": 1, "async_elaboration": False},
            "artifacts": artifact_hashes(module) if code == 0 else {},
        }
        save_record(record)
        if code:
            for path in artifacts(module):
                path.unlink(missing_ok=True)
            print(log.read_text()[-12000:], file=sys.stderr)
            print(f"FAILED {module}; log: {log.relative_to(ROOT)}", file=sys.stderr)
            return 1
        checked += 1
        print(f"[{index}/{len(order)}] checked {module} ({elapsed:.2f}s)", flush=True)
    print(f"Lean verification passed: {len(order)} current modules, {checked} compiled, "
          f"{reused} unchanged; elapsed {time.monotonic() - start:.2f}s.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
