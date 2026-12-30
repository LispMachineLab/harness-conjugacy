"""Check the Lean axiom report as well as the imports of the two definitions."""

import json
import os
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "HarnessLisp"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BENCHMARK = {"Unmarked", "PlainTree", "Flow", "DataFlow",
             "UniversalHarness", "UniformHarness"}


def require(condition, msg):
    if not condition:
        raise SystemExit(msg)


def read_library():
    """Ask Lean for the imports and public theorems of every built module."""
    lake = os.environ.get("LAKE") or shutil.which("lake") or Path.home() / ".elan/bin/lake"
    result = subprocess.run(
        [lake, "env", "lean", "-DwarningAsError=true", "scripts/Audit.lean"],
        cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8",
    )
    require(result.returncode == 0, result.stdout or "Lean declaration audit failed")
    modules = json.loads(result.stdout)

    # Every source file must be reachable from the library entry point.
    sources = {"HarnessLisp"} | {
        ".".join(p.relative_to(ROOT).with_suffix("").parts) for p in LIB.rglob("*.lean")
    }
    require(sources == modules.keys(),
            f"Source and imported modules differ: {sorted(sources ^ modules.keys())}")
    return modules


def dependencies(start, modules):
    seen, pending = set(), [start]
    while pending:
        stem = pending.pop()
        if stem in seen:
            continue
        seen.add(stem)
        for name in modules["HarnessLisp." + stem]["imports"]:
            if name not in {"Init", "Std"}:
                require(name.startswith("HarnessLisp."), "Unexpected import " + name)
                pending.append(name.split(".", 1)[1])
    return seen


def main():
    modules = read_library()
    for start in ("UniversalHarness", "UniformHarness"):
        extra = dependencies(start, modules) - BENCHMARK
        require(not extra, f"{start} imports outside the benchmark: {extra}")
    names = {name for mod in modules.values() for name in mod["theorems"]}
    require("HarnessLisp.UniversalIso.characterization" in names, "Missing main theorem")
    checked = set()
    used = set()
    report = (ROOT / "verification.log").read_text(encoding="utf-8")
    for line in report.splitlines():
        match = re.fullmatch(
            r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",
            line,
        )
        require(match, "Unrecognized Lean output: " + line)
        name, axioms = match.groups()
        require(name not in checked, "Repeated check for " + name)
        checked.add(name)
        if axioms:
            used.update(x.strip() for x in axioms.split(","))
    require(names == checked,
            f"Axiom check list differs from declarations: {sorted(names ^ checked)}")
    require(used <= ALLOWED, f"Unexpected axioms: {used - ALLOWED}")
    print(f"Checked {len(checked)} public theorems. Axioms: {', '.join(sorted(used))}.")
    print("Both completeness definitions depend only on the benchmark and Std.")


if __name__ == "__main__":
    main()
