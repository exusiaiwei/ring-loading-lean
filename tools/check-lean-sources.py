#!/usr/bin/env python3
"""Check this source layout locally. This is not the registry's verifier."""

import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
spec = json.loads((root / "comparator.json").read_text())
assert spec["challenge_module"] == "Challenge"
assert spec["solution_module"] == "Solution"
assert spec["definition_names"] == []
assert set(spec["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
expected = [name.split(".")[-1] for name in spec["theorem_names"]]
files = sorted(root.glob("*.lean")) + sorted((root / "C95").glob("*.lean"))
for path in files:
    assert not path.is_symlink(), path
    code = path.read_text(encoding="utf-8")
    n = len(code.splitlines())
    assert n <= 10000 and re.match(r"\s*(?:/-.*?-/\s*)?module\s", code, re.S), path
    body = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
    assert not re.search(r"\b(?:admit|axiom|native_decide|unsafe|implemented_by)\b", body), path
    if path.stem in ("Challenge", "Solution"):
        assert re.findall(r"^theorem (\w+)", code, re.M) == expected
    if path.name == "Challenge.lean":
        assert n <= 1000 and path.stat().st_size <= 100 * 1024
        assert code.count("  sorry\n") == len(expected)
        assert all(m.startswith("Mathlib.") for m in re.findall(r"\bimport (\S+)", code))
    else:
        assert not re.search(r"\bsorry\b", code), path
        assert not re.search(r"\bimport Challenge\b", code), path
print(f"Checked {len(files)} source files and {len(expected)} statement names.")
