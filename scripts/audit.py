"""Check the Lean axiom report as well as the imports of the two definitions."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "HarnessLisp"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BENCHMARK = {"Unmarked", "PlainTree", "Flow", "DataFlow",
             "UniversalHarness", "UniformHarness"}


def require(condition, msg):
    if not condition:
        raise SystemExit(msg)


def dependencies(start):
    seen, pending = set(), [start]
    while pending:
        stem = pending.pop()
        if stem in seen:
            continue
        seen.add(stem)
        text = (LIB / (stem + ".lean")).read_text(encoding="utf-8")
        for name in re.findall(r"^import\s+(\S+)", text, re.MULTILINE):
            if name != "Std":
                require(name.startswith("HarnessLisp."), "Unexpected import " + name)
                pending.append(name.split(".", 1)[1])
    return seen


def public_theorems():
    # This repository uses line-initial theorem declarations and named namespaces.
    found = set()
    for path in LIB.glob("*.lean"):
        stack = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                stack.pop()
            hit = re.match(r"^(?:@\[simp\] )?theorem ([\w.']+)", line)
            if hit:
                found.add(".".join(stack + [hit[1]]))
    return found


def main():
    for start in ("UniversalHarness", "UniformHarness"):
        extra = dependencies(start) - BENCHMARK
        require(not extra, f"{start} imports outside the benchmark: {extra}")
    names = public_theorems()
    require("HarnessLisp.UniversalIso.characterization" in names, "Missing main theorem")
    checked = set()
    used = set()
    report = (ROOT / "verification.log").read_text(encoding="utf-8")
    for line in report.splitlines():
        match = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",
            line,
        )
        require(match, "Unrecognized Lean output: " + line)
        name, axioms = match.groups()
        require(name not in checked, "Repeated check for " + name)
        checked.add(name)
        if axioms:
            used.update(x.strip() for x in axioms.split(","))
    require(names == checked, f"Axiom check list differs from declarations: {names ^ checked}")
    require(used <= ALLOWED, f"Unexpected axioms: {used - ALLOWED}")
    print(f"Checked {len(checked)} public theorems. Axioms: {', '.join(sorted(used))}.")
    print("Both completeness definitions depend only on the benchmark and Std.")


if __name__ == "__main__":
    main()
