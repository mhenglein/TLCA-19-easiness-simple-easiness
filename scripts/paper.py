#!/usr/bin/env python3
"""Typeset the proof and its extensions with Pandoc and cached Tectonic."""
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
parts = []
for note in ["sequence", "family", "proof", "gain", "reconstruction"]:
    md = (root / "paper" / (note + ".md")).read_text()
    md = re.sub(r"\[([^\]]+)\]\((?!https?://)[^)]+\)", r"\1", md)
    if note == "family":
        md = md.replace("## 4. A graph-model", "\\clearpage\n\n## 4. A graph-model")
    if note == "gain":
        md = md.replace("## 5. A consequence", "\\clearpage\n\n## 5. A consequence")
    parts.append(md)
body = "\n\n\\clearpage\n\n".join(parts)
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
body += f"""

## Verification record

The project uses Lean 4.33.1 with no package dependencies.
The clean run checked {declarations} source declarations in {modules} modules with empty axiom lists,
then replayed the modules and their imports in Lean's kernel. An empty axiom
list for a conditional result leaves its stated hypotheses in place.

Codex agents developed the explicit construction, wrote the Lean proofs and
prepared this paper. Separate internal checks covered the mathematical argument
and the formal statements. The work has not undergone external peer review.

Run `python3 scripts/check.py` for the clean replay and `python3 scripts/table.py`
for both finite checks. The source archive contains the definitions,
the full proof scripts and the separate conditional product argument.
"""

env = dict(os.environ, TMPDIR=str(tmp), SOURCE_DATE_EPOCH="1797120000")
tex = subprocess.run(["pandoc", "-f", "markdown+tex_math_dollars+raw_tex", "-t", "latex",
                      "--wrap=none", "--top-level-division=section"],
                     input=body, text=True, capture_output=True, check=True, env=env).stdout
preamble = r"""\documentclass[11pt,a4paper]{article}
\usepackage[margin=26mm,top=24mm,bottom=25mm,headheight=15pt]{geometry}
\usepackage{amsmath,amssymb,booktabs,longtable,array,calc,xcolor,hyperref,fancyhdr}
\usepackage[no-math]{fontspec}
\IfFontExistsTF{Georgia}{\setmainfont{Georgia}}{\setmainfont{Latin Modern Roman}}
% The macOS collection also contains bold italic. Pin the faces by PostScript name.
\IfFontExistsTF{HelveticaNeue-Bold}{%
  \setsansfont[UprightFont=HelveticaNeue,BoldFont=HelveticaNeue-Bold,
    ItalicFont=HelveticaNeue-Italic,BoldItalicFont=HelveticaNeue-BoldItalic]{Helvetica Neue}%
}{\setsansfont{Latin Modern Sans}}
\IfFontExistsTF{Menlo}{\setmonofont[Scale=0.86]{Menlo}}{\setmonofont[Scale=0.86]{Latin Modern Mono}}
\definecolor{deep}{HTML}{142E47}
\definecolor{teal}{HTML}{00675F}
\hypersetup{pdftitle={TLCA 19. Simultaneous filter easiness},colorlinks=true,urlcolor=teal,linkcolor=teal}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\small\sffamily\color{deep}TLCA 19 \quad Easiness versus simple easiness}
\fancyhead[R]{\small\sffamily\color{teal}13 December 2026}
\fancyfoot[C]{\small\sffamily\thepage}
\setcounter{secnumdepth}{0}
\newcommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\setlength{\parindent}{0pt}\setlength{\parskip}{5pt plus 1pt}
\setlength{\emergencystretch}{3em}
\setlength{\LTpre}{4pt}\setlength{\LTpost}{4pt}
\renewcommand{\arraystretch}{1.14}
\makeatletter
\renewcommand\section{\@startsection{section}{1}{0pt}{-2.1ex}{1.2ex}{\LARGE\sffamily\bfseries\color{deep}}}
\renewcommand\subsection{\@startsection{subsection}{2}{0pt}{-2.1ex}{0.9ex}{\large\sffamily\bfseries\color{deep}}}
\renewcommand\subsubsection{\@startsection{subsubsection}{3}{0pt}{-1.5ex}{0.6ex}{\normalsize\sffamily\bfseries\color{teal}}}
\makeatother
\raggedbottom\clubpenalty=10000\widowpenalty=10000
\begin{document}
"""
path = root / "paper" / (stem + ".tex")
path.write_text(preamble + tex + "\n\\end{document}\n")
# Compile only the standalone source in an empty directory.
with TemporaryDirectory(dir=tmp) as directory:
    clean = Path(directory)
    source = clean / path.name
    source.write_bytes(path.read_bytes())
    subprocess.run(["tectonic", "--only-cached", "--untrusted", "--keep-logs", source.name],
                   cwd=clean, check=True, env=env, timeout=240)
    (tmp / (stem + ".log")).write_bytes(source.with_suffix(".log").read_bytes())
    (out / (stem + ".pdf")).write_bytes(source.with_suffix(".pdf").read_bytes())
