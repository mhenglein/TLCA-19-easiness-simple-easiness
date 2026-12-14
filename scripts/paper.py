#!/usr/bin/env python3
"""Check the Lean receipt and build the standalone LaTeX in a clean folder."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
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
contract = hashlib.sha256((root / "scripts/Contracts.lean").read_bytes()).hexdigest()
if f"Contract SHA-256 {contract}\n" not in log:
    raise SystemExit("Replay receipt does not match scripts/Contracts.lean")
modules, declarations = counts.groups()
sources = [root / "paper" / (stem + ext) for ext in (".tex", ".bib")]
tex = sources[0].read_text()
words = " ".join(tex.split())
if f"{declarations} source declarations in {modules} modules" not in words:
    raise SystemExit("Update the verification record in the LaTeX source")

# Link to the Lean files in the project archive. Check the recorded revision
# against the tree when the Git history is available, including the client tests.
pin = re.search(r"\\newcommand\{\\proofrevision\}\{([0-9a-f]{40})\}", tex)
if not pin:
    raise SystemExit("Missing proof revision")
if (root / ".git").exists() and subprocess.run(
        ["git", "cat-file", "-e", pin[1] + "^{commit}"], cwd=root, stderr=subprocess.DEVNULL
).returncode == 0:
    paths = [str(f.relative_to(root)) for f in inputs] + ["scripts/Contracts.lean"]
    subprocess.run(["git", "diff", "--exit-code", pin[1], "--", *paths], cwd=root, check=True)

# Catch stale line numbers and qualified declarations such as CanExtend.explain.
links = re.findall(r"\\leanref\{(\w+)\}\{([0-9]+)\}\{([^}]+)\}", tex)
if not links:
    raise SystemExit("Missing Lean references")
for module, line, name in links:
    decl = name.split(".")[-1].replace(r"\_", "_")
    lines = (root / "Easy19" / (module + ".lean")).read_text().splitlines()
    if not re.match(r"^(?:theorem|def|abbrev|structure) (?:\w+\.)?" + re.escape(decl) + r"\b",
                    lines[int(line) - 1]):
        raise SystemExit(f"Stale reference to {module}.lean:{line} ({decl})")

env = dict(os.environ, TMPDIR=str(tmp), SOURCE_DATE_EPOCH="1797120000")
with TemporaryDirectory(dir=tmp) as directory:
    clean = Path(directory)
    for source in sources:
        (clean / source.name).write_bytes(source.read_bytes())
    subprocess.run(["tectonic", "--untrusted", "--keep-logs", sources[0].name],
                   cwd=clean, check=True, env=env, timeout=300)
    for ext in (".log", ".blg"):
        path = clean / (stem + ext)
        log = path.read_text(errors="replace")
        (tmp / path.name).write_text(log)
        if re.search(r"^!|Warning[:\-]|Missing character|Overfull \\[hv]box|Underfull \\[hv]box|undefined",
                     log, re.M | re.I):
            raise SystemExit(f"Review the typesetting diagnostics in {tmp / path.name}")
    (out / (stem + ".pdf")).write_bytes((clean / (stem + ".pdf")).read_bytes())

# The typesetter only received these two files. Ship exactly those inputs.
with ZipFile(out.parent / (stem + "-latex.zip"), "w") as package:
    for source in sources:
        item = ZipInfo(source.name, (2026, 12, 14, 0, 0, 0))
        item.external_attr = 0o100644 << 16
        package.writestr(item, source.read_bytes(), compress_type=ZIP_DEFLATED)
print(f"Verified {len(links)} Lean links. Built PDF and standalone LaTeX archive.")
