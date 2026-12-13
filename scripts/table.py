#!/usr/bin/env python3
"""Compare both printed certificates with Lean and check every interpreted type."""
from itertools import product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
original, unary = (ROOT / "Easy19/Test.lean").read_text().split("namespace Unary\n")

def require(ok, claim):
    if not ok:
        raise SystemExit("Failed: " + claim)

def check(lean, symbols, indexed):
    names = tuple(symbols)
    V = frozenset(names)
    paper = (ROOT / "paper/TLCA-19.tex").read_text()
    tables = re.findall(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", paper, re.S)
    tables = [t.replace(r"\(", "").replace(r"\)", "") for t in tables]
    header = r"\cdot & " + " & ".join(names) + r" \\"
    candidates = [t for t in tables if header in t]
    require(len(candidates) == 1, f"unique table for {symbols} in LaTeX")
    rows = [[cell.strip() for cell in line.strip()[:-2].split("&")]
            for line in candidates[0].splitlines() if "&" in line and line.strip().endswith(r"\\")]
    require(len(rows) == len(names) + 1 and tuple(rows[0][1:]) == names, "ordered table in LaTeX")
    table = {}
    for x, row in zip(names, rows[1:]):
        require(row[0] == x and len(row) == len(names) + 1 and set(row[1:]) <= V, "row " + x)
        table[x] = dict(zip(names, row[1:]))
        line = re.search(r"^  \| \.?" + x + r" => ((?:row|entry) .*|fun _ => \.?\w)$", lean, re.M)
        require(line is not None, "Lean row " + x)
        code = line[1].replace(".", "").split()
        actual = code[1:] if code[0] in ("row", "entry") else [code[-1]] * len(names)
        require(row[1:] == actual, "Lean and paper agree at " + x)

    def ap(x, y):
        return table[x][y]

    def arrow(A, B):
        return frozenset(x for x in V if all(ap(x, y) in B for y in A))

    a = frozenset("dz")
    b = arrow(V, a)
    require(b == frozenset("oz" if indexed else "vz"), "top to a")
    require(arrow(a, b if indexed else arrow(a, b)) == a, "atom equation")
    if indexed:
        require(all(ap("o", y) == "d" for y in names), "head ignores any input")
    else:
        require(arrow(a, b) == frozenset("oz"), "a to b")
    head = "d" if indexed else "o"
    for x in names:
        require(ap("d", x) == ap(x, x), "delta at " + x)
        require(ap("f", x) == ap(head, ap(x, x)), "arm at " + x)
    require(ap("d", "d") == "o" and ap("f", "f") == "m", "two self applications")

    types = {a, V}
    while True:
        nxt = types.copy()
        for p, q in product(types, repeat=2):
            nxt.update([p & q, arrow(p, q)])
        if nxt == types:
            break
        types = nxt
    for C in types:
        require("z" in C, "universal element")
        if "m" in C:
            require(C == V and not (C & a <= b), "no old explanation")
    print(f"PASS. TLCA-19.tex agrees with Lean on all {len(names)} rows.")
    print("The abstraction rows, self applications and atom equation hold.")
    print(f"Closure under all meets and arrows gives {len(types)} different interpretations.")
    print("Only the full set contains m. No such set C satisfies C ∩ a ⊆ b.")
    print("Type interpretations in table order:")
    for C in sorted(types, key=lambda s: (len(s), sorted(s))):
        print("  {" + ",".join(x for x in names if x in C) + "}")

check(original, "dofmvz", False)
check(unary, "dofmz", True)
