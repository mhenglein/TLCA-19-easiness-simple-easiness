#!/usr/bin/env python3
"""Clean Lean 4 build, exact empty axiom sets and kernel replay. No third party packages."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
VERSION = "4.33.1"
REVISION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
KEY = {
    "Has.transport", "CanExtend.explain", "Gen.into", "BetaCong.fixed_const",
    "Readout.step_zero", "Readout.step_succ", "Readout.select", "Readout.head",
    "Successor.gap", "Successor.collapse", "Successor.obstruction", "FilterEasy.fixed",
    "Simultaneous.uniform_failure", "Simultaneous.Combined", "Simultaneous.combined",
    "Simultaneous.Assignments.combined", "Prior.heads", "Prior.combined",
    "theory_iff", "consistency_test", "Par.diamond", "omega_easy", "fixed_easy",
    "M_easy", "M_unsolvable", "application_generation", "obstruction",
    "Test.valid", "Test.sound_has", "Test.old_gap", "Test.impossible",
    "separation", "problem19", "all_readings", "negative", "interpretation",
    "closed_env", "filter_iff", "semantic_separation", "under_identity_not_simple",
    "Comparison.outside_bound", "Fresh.conservative", "Fresh.give_omega",
    "Fresh.give_M", "Fresh.stronger", "Reconstruction.conditional",
    "Test.Unary.equation", "Test.Unary.impossible", "Test.block", "fixed_unsolvable",
    "OmegaHead.cancel", "OmegaHead.gain", "fixed_reflects", "Family.witness",
    "Family.separation", "Family.uniform_gain", "Family.beta_iff", "Family.run",
    "Family.common", "Family.transfer", "EasyIn.diagonal", "EasyIn.distinct",
    "Sequence.lookup_eq", "Sequence.congr", "Sequence.indexed", "Sequence.simultaneous",
    "Test.top_of_absorbing", "Test.old_types", "Test.unary_old", "Test.original_old",
    "exact_consequence", "Test.unary_request", "Test.original_request", "Test.request_example",
    "Test.request_strict", "Test.five_necessary", "Test.five_attained", "Sequence.general",
    "Sequence.selection", "Sequence.scott", "Sequence.distinct", "Sequence.separation", "Family.outside_bound",
    "Registry.exact_omega", "Registry.full", "Registry.realization", "Registry.proper",
    "FilterLaws.filter", "FilterLaws.application", "FilterLaws.abstraction", "FilterLaws.action",
    "Readout.number_tag", "Readout.read", "FilterTheory.beta_cong", "FilterTheory.stable",
    "FilterTheory.proper", "FilterTheory.eqn_iff_inEnv", "Simultaneous.exact_types",
    "Simultaneous.omega_filter", "Simultaneous.original", "Simultaneous.family",
    "Simultaneous.at_input", "Simultaneous.assignment", "Simultaneous.environment",
    "Simultaneous.separates_projections", "Simultaneous.semantic", "Simultaneous.both",
    "Simultaneous.sequence", "Simultaneous.separation", "Simultaneous.example_targets",
    "Prior.ADL22Omega", "Prior.finite_typing", "Prior.continuous", "Prior.read",
    "Prior.assignments", "Prior.consequence", "Prior.sequence",
    "Comparison.survives", "Family.uniform_outside", "Graph.orthogonal", "Graph.conditional",
}

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def run(folder, *cmd):
    result = subprocess.run(cmd, cwd=folder, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env={**os.environ, "TMPDIR": str(folder)})
    if result.returncode or re.search(r"(?:^|: )warning:", result.stdout, re.M):
        print(result.stdout, file=sys.stderr)
        raise SystemExit(f"failed or warned: {' '.join(cmd)}")
    return result.stdout

def inventory(lean_files):
    # The project uses unindented, one-line declaration headers. Kernel audit
    # checks transitive dependencies, including generated helpers.
    names = []
    for source in lean_files:
        stack = []
        data = source.read_text()
        code = re.sub(r"/-.*?-/", "", data, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx|partial)\b|^#", code, re.M),
                f"unexpected proof escape or directive in {source.name}")
        for line in code.splitlines():
            match = re.match(r"^(namespace|end|theorem|def|abbrev|inductive|structure)\s+([\w.']+)", line)
            if match:
                kind, name = match.groups()
                if kind == "namespace":
                    stack.append(name)
                elif kind == "end":
                    require(stack and stack.pop() == name, f"unbalanced namespace {line}")
                else:
                    names.append(".".join(stack + [name]))
        require(not stack, "unclosed namespace")
    require(len(names) == len(set(names)), "duplicate name")
    missing = {"Easy19." + name for name in KEY} - set(names)
    require(not missing, f"missing audited declarations: {sorted(missing)}")
    return sorted(names)

def main():
    sources = [ROOT / "Easy19.lean", *sorted((ROOT / "Easy19").rglob("*.lean"))]
    files = sources + [ROOT / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    require((ROOT / "lean-toolchain").read_text().strip() == f"leanprover/lean4:v{VERSION}", "wrong pin")
    require(json.loads((ROOT / "lake-manifest.json").read_text())["packages"] == [], "unexpected dependency")
    names = inventory(sources)
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace("/", ".") for p in sources}
    scratch = ROOT / "tmp"
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="replay-", dir=scratch) as tmp:
        stage = Path(tmp)
        digest = hashlib.sha256()
        for f in files:
            dst = stage / f.relative_to(ROOT)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, dst)
            digest.update(str(f.relative_to(ROOT)).encode() + b"\x00" + dst.read_bytes() + b"\x00")
        version = run(stage, "lake", "env", "lean", "--version").strip()
        require(f"version {VERSION}," in version and REVISION in version, f"wrong runtime: {version}")
        print(version)
        print("Build input SHA-256", digest.hexdigest())
        run(stage, "lake", "build")
        print(f"Clean source-only build: {len(modules)} modules")
        audit = stage / "Audit.lean"
        audit.write_text("import Easy19\n" + "".join(f"#print axioms {name}\n" for name in names))
        actual = run(stage, "lake", "env", "lean", audit.name).strip().splitlines()
        expected = [f"'{name}' does not depend on any axioms" for name in names]
        require(sorted(actual) == sorted(expected),
                f"exact audit failed: {sorted(set(actual) ^ set(expected))[:20]}")
        print(f"Exact empty axiom sets: {len(names)} source declarations")
        contracts = ROOT / "scripts/Contracts.lean"
        shutil.copyfile(contracts, stage / contracts.name)
        print("Contract SHA-256", hashlib.sha256((stage / contracts.name).read_bytes()).hexdigest())
        run(stage, "lake", "env", "lean", contracts.name)
        print("Checked both combined signatures, fixed points, graph and product premises")
        print("Checked Easy19 dependencies: direct via Registry, conditional via ADL22Omega")
        print("Both use Readout.select and Successor.collapse, neither uses Easy19.Test")
        for name in ("Simultaneous.combined", "Simultaneous.uniform_failure", "FilterEasy.fixed",
                     "Successor.collapse", "Readout.select", "Readout.head", "Prior.heads", "Prior.combined",
                     "Simultaneous.separation", "Simultaneous.semantic", "Simultaneous.both",
                     "Simultaneous.separates_projections", "Simultaneous.assignment", "Simultaneous.environment",
                     "Simultaneous.example_targets", "Simultaneous.original", "Simultaneous.family",
                     "Prior.continuous", "Prior.read", "Prior.assignments", "Prior.consequence", "Prior.sequence",
                     "Registry.exact_omega", "Registry.realization", "Readout.number_tag",
                     "FilterLaws.action", "FilterTheory.beta_cong", "FilterTheory.eqn_iff_inEnv",
                     "separation", "M_unsolvable", "semantic_separation", "Fresh.stronger",
                     "Test.unary_old", "Test.unary_request", "Test.request_strict",
                     "Test.five_necessary", "Sequence.general", "Family.separation", "Family.beta_iff", "Family.uniform_gain", "Family.run",
                     "Family.uniform_outside", "Sequence.separation", "Family.transfer",
                     "Graph.orthogonal", "Graph.conditional", "Comparison.outside_bound",
                     "Reconstruction.conditional"):
            print(f"  Easy19.{name} []")
        replay = run(stage, "lake", "env", "leanchecker", "--verbose", "Easy19")
        found = re.findall(r"^replaying (\S+)$", replay, re.M)
        require(sorted(found) == sorted(modules), f"kernel replay coverage mismatch: {replay}")
        print("Replayed from imports:", ", ".join(sorted(found)))
        fresh = run(stage, "lake", "env", "leanchecker", "--verbose", "--fresh", "Easy19")
        require("replaying Easy19 with --fresh" in fresh, f"fresh replay not confirmed: {fresh}")
        print("Fresh kernel replay: Easy19 and its imports")
        require(contracts.read_bytes() == (stage / contracts.name).read_bytes(),
                "contract changed during replay")
        require(all(f.read_bytes() == (stage / f.relative_to(ROOT)).read_bytes() for f in files),
                "source or manifest changed during replay")
    print("PASS")

if __name__ == "__main__":
    main()
