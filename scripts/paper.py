#!/usr/bin/env python3
"""Check the Lean receipt and build the standalone LaTeX in a clean folder."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import subprocess

root = Path(__file__).resolve().parents[1]
tmp = root / "tmp" / "pdfs"
out = root / "output" / "pdf"
tmp.mkdir(parents=True, exist_ok=True)
out.mkdir(parents=True, exist_ok=True)
stem = "TLCA-19"
log = (root / "results/replay.txt").read_text()
counts = re.search(r"Clean source-only build: (\d+) modules\nExact empty axiom sets: (\d+) source declarations", log)
if not counts or not log.endswith("PASS\n"):
    raise SystemExit("A successful replay log is required")
inputs = [root / "Easy19.lean", *sorted((root / "Easy19").rglob("*.lean"))]
inputs += [root / f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
digest = hashlib.sha256()
for source in inputs:
    digest.update(str(source.relative_to(root)).encode() + b"\x00" + source.read_bytes() + b"\x00")
if f"Build input SHA-256 {digest.hexdigest()}\n" not in log:
    raise SystemExit("Replay receipt does not match Lean sources. Run scripts/check.py first.")
modules, declarations = counts.groups()
path = root / "paper" / (stem + ".tex")
if f"{declarations} source declarations in {modules} modules" not in path.read_text():
    raise SystemExit("Update the verification record in the LaTeX source")
env = dict(os.environ, TMPDIR=str(tmp), SOURCE_DATE_EPOCH="1797120000")
# Compile only the standalone source in an empty directory.
with TemporaryDirectory(dir=tmp) as directory:
    clean = Path(directory)
    source = clean / path.name
    source.write_bytes(path.read_bytes())
    subprocess.run(["tectonic", "--untrusted", "--keep-logs", source.name],
                   cwd=clean, check=True, env=env, timeout=300)
    (tmp / (stem + ".log")).write_bytes(source.with_suffix(".log").read_bytes())
    (out / (stem + ".pdf")).write_bytes(source.with_suffix(".pdf").read_bytes())
