#!/usr/bin/env python3
"""Independently check the printed six-value table against the Lean rows and type closure."""
from itertools import product
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
paper = (root / "paper/proof.md").read_text()
lean = (root / "Easy19/Test.lean").read_text()

def require(ok, claim):
    if not ok:
        raise SystemExit("Failed: " + claim)

names = tuple("dofmvz")
V = frozenset(names)
rows = [[s.strip() for s in line.strip("|").split("|")] for line in paper.splitlines()
        if line.startswith("| ") and line.endswith(" |")]
require(len(rows) == 7 and tuple(rows[0][1:]) == names, "ordered table in paper")
table = {}
for x, row in zip(names, rows[1:]):
    require(row[0] == x and len(row) == 7 and set(row[1:]) <= V, "row " + x)
    table[x] = dict(zip(names, row[1:]))
    line = re.search(r"^  \| " + x + r" => (row .*|fun _ => .)$", lean, re.M)
    require(line is not None, "Lean row " + x)
    code = line[1].split()
    actual = code[1:] if code[0] == "row" else [code[-1]] * 6
    require(row[1:] == actual, "Lean and paper agree at " + x)

def ap(x, y):
    return table[x][y]

def arrow(A, B):
    return frozenset(x for x in V if all(ap(x, y) in B for y in A))

a = frozenset("dz")
b = arrow(V, a)
require(b == frozenset("vz"), "top to a")
require(arrow(a, b) == frozenset("oz"), "a to b")
require(arrow(a, arrow(a, b)) == a, "recursive equation")
for x in names:
    require(ap("d", x) == ap(x, x), "delta at " + x)
    require(ap("f", x) == ap("o", ap(x, x)), "D at " + x)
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
print("PASS. Six printed rows agree with Lean. Both abstraction rows and the atom equation hold.")
print(f"Closure under all meets and arrows gives {len(types)} different interpretations.")
print("Only the full set contains m. No such set C satisfies C ∩ a ⊆ b.")
print("Type interpretations in table order:")
for C in sorted(types, key=lambda s: (len(s), sorted(s))):
    print("  {" + ",".join(x for x in names if x in C) + "}")
