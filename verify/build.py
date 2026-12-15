"""Cold build of all project modules against the pinned Lean and Mathlib, then audit and replay."""

import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from replay import EXPORT, ROOT, TARGETS, digest


ENV = ROOT.parent.parent / "env"
BIN = ENV / "tools/lean-4.36.0-windows/bin"
PACKAGES = ENV / "h2-4.36/lean/.lake/packages"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
FLAGS = ["-j1", "-M8192", "--tstack=65536", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def sources():
    paths = {p.stem: p for p in sorted((ROOT / "src").glob("*.lean"))}
    paths["Audit"] = ROOT / "verify/Audit.lean"
    graph = {}
    for name, path in paths.items():
        code = path.read_text("utf8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", code):
            raise ValueError(f"Review source {name}")
        imports = re.findall(r"^import\s+(\S+)", code, flags=re.M)
        graph[name] = [m for m in imports if not m.startswith("Mathlib.")]
    return {m: paths[m] for m in TopologicalSorter(graph).static_order()}


def check_audit(text, modules):
    audited = set(re.findall(r"^Audited (\S+) ", text, flags=re.M))
    if audited != set(modules) - {"Audit"}:
        raise ValueError(f"Unexpected module inventory {audited ^ (set(modules) - {'Audit'})}")
    for name in TARGETS:
        if f"Native type {name} " not in text or f"'{name}' depends on axioms" not in text:
            raise ValueError(f"Missing type or axiom audit for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("--packages", type=Path, default=PACKAGES)
    args = parser.parse_args()
    binaries = args.bin.resolve()
    packages = args.packages.resolve()
    spec = json.loads((packages.parent.parent / "lake-manifest.json").read_text("utf8"))
    if not any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in spec["packages"]):
        raise ValueError("Unexpected Mathlib pin")
    version = subprocess.check_output([binaries / "lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version or LEAN not in version:
        raise ValueError(version)
    args.out.mkdir(parents=True, exist_ok=True)
    fresh = Path(tempfile.mkdtemp(prefix="clean-", dir=args.out.resolve()))
    print(fresh, flush=True)
    objects = fresh / "objects"
    objects.mkdir()
    roots = [objects] + [packages / p["name"] / ".lake/build/lib/lean" for p in spec["packages"]]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN"))}
    env["LEAN_PATH"] = os.pathsep.join(map(str, roots))
    env["LEAN_NUM_THREADS"] = "1"
    plan = sources()
    inventory = {m: digest(path) for m, path in plan.items()}
    (fresh / "sources.json").write_text(json.dumps(inventory, indent=2) + "\n", "utf8")
    with (fresh / "build.log").open("w", encoding="utf8") as log:
        print(version, f"Mathlib {MATHLIB}", " ".join(FLAGS), sep="\n", file=log)
        for index, (name, path) in enumerate(plan.items(), 1):
            print(f"{index}/{len(plan)} {name}", flush=True)
            start = time.monotonic()
            result = subprocess.run(
                [binaries / "lean", *FLAGS, "-o", objects / (name + ".olean"), path.name],
                cwd=path.parent, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (fresh / (name + ".log")).write_bytes(result.stdout)
            if result.returncode or (result.stdout and name != "Audit"):
                sys.stdout.buffer.write(result.stdout)
                raise RuntimeError(f"Unexpected compiler output or failure for {name}")
            if name == "Audit":
                audit = result.stdout.decode("utf8")
                check_audit(audit, plan)
                for line in audit.splitlines():
                    if "modules," in line or "Axiom union" in line:
                        print(line, flush=True)
            print(f"PASS {name} {time.monotonic() - start:.1f}s", file=log, flush=True)
    if sources() != plan or any(digest(plan[m]) != inventory[m] for m in plan):
        raise RuntimeError("Sources changed during compilation")
    export = fresh / EXPORT
    with export.open("xb") as out:
        subprocess.run([binaries / "leanexport", "CodedBoolean", "--", *TARGETS],
                       cwd=fresh, env=env, stdout=out, check=True)
    sha = digest(export)
    export.with_suffix(".sha256").write_text(f"{sha}  {EXPORT}\n", "ascii")
    print("Exported", export.stat().st_size, "bytes", sha, flush=True)
    replay(fresh, export, binaries)


def replay(fresh, export, binaries=None):
    script = ROOT / "verify/replay.py" if binaries else export.parent / "verify/replay.py"
    cmd = [sys.executable, "-I", "-B", script, export]
    if binaries:
        cmd += ["--bin", binaries]
    with (fresh / "replay.log").open("wb") as log:
        result = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, cwd=fresh)
    output = (fresh / "replay.log").read_text("utf8", errors="replace")
    print(output, flush=True)
    result.check_returncode()
    if "Lean default kernel accepts the solution" not in output:
        raise ValueError("Missing kernel acceptance message")


if __name__ == "__main__":
    main()
