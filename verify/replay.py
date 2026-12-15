"""Verify the two proof roots and replay the joint Lean export in an empty directory."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent.parent
EXPORT = "coded-boolean-fourier.jsonl"
TARGETS = ("CodedBoolean.cyclic_boolean_fourier", "CodedBoolean.cyclic_boolean_layer")
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def inspect(path):
    expected = path.with_suffix(".sha256").read_text("ascii").split()[0]
    checksum = hashlib.sha256()
    names = [""]
    axioms, targets = set(), set()
    theorems = 0
    with path.open("rb") as stream:
        header = stream.readline()
        checksum.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Unexpected Lean or export version")
        for line in stream:
            checksum.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            item = json.loads(line)
            if "in" in item:
                if item["in"] != len(names):
                    raise ValueError("Nonconsecutive name table")
                part = item.get("str", item.get("num"))
                prefix = names[part["pre"]]
                token = str(part.get("str", part.get("i")))
                names.append(f"{prefix}.{token}" if prefix else token)
            elif "axiom" in item:
                entry = item["axiom"]
                name = names[entry["name"]]
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            else:
                theorems += 1
                entry = item["thm"]
                name = names[entry["name"]]
                if name in TARGETS:
                    if "value" not in entry or name in targets:
                        raise ValueError(f"Invalid theorem {name}")
                    targets.add(name)
    if checksum.hexdigest() != expected.lower():
        raise ValueError("SHA-256 mismatch")
    if axioms != AXIOMS or targets != set(TARGETS):
        raise ValueError(f"Unexpected axioms or targets {axioms} {targets}")
    print("SHA-256", checksum.hexdigest())
    print(path.stat().st_size, "bytes,", theorems, "theorem entries")
    print("Targets", ", ".join(sorted(targets)))
    print("Axioms", ", ".join(sorted(axioms)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", nargs="?", type=Path, default=ROOT / EXPORT)
    parser.add_argument("--bin", type=Path, help="Lean 4.36.0 binary directory")
    parser.add_argument("--inspect-only", action="store_true")
    args = parser.parse_args()
    path = args.export.resolve()
    inspect(path)
    if args.inspect_only:
        return
    bundled = ROOT / "checker/bin/leanchecker.exe"
    if args.bin:
        checker = shutil.which("leanchecker", path=str(args.bin.resolve()))
    elif os.name == "nt" and bundled.is_file():
        checker = bundled
    else:
        checker = shutil.which("leanchecker")
    if not checker:
        parser.error("Provide Lean 4.36.0 with --bin")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN"))}
    env["LEAN_NUM_THREADS"] = "1"
    if checker == bundled:
        env["PATH"] = str(Path(os.environ["SystemRoot"]) / "System32")
        print("Using the bundled Windows checker", flush=True)
    with tempfile.TemporaryDirectory(prefix="cb-replay-") as empty:
        print("Empty working directory, LEAN_PATH unset, leanchecker --from-export", flush=True)
        subprocess.run([Path(checker).resolve(), "--from-export", path],
                       env=env, cwd=empty, check=True)
    print("leanchecker exit 0")


if __name__ == "__main__":
    main()
