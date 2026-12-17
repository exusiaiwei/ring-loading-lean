#!/usr/bin/env bash
# Local replay only. Use the kernels supplied with the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
cfg=$(mktemp)
trap 'rm -f -- "$cfg"' EXIT
python3 - "$(lean --print-prefix)" >"$cfg" <<'PY'
import json
from pathlib import Path
import sys

binary = Path(sys.argv[1]) / "bin"
data = json.loads(Path("comparator.json").read_text())
if "external_kernels" in data:
    raise SystemExit("Unexpected external kernels in the submitted configuration")
data["external_kernels"] = {
    "con-ron": [str(binary / "con-ron"), "--jobs=2"],
    "nanoda": [str(binary / "nanoda_bin")],
}
json.dump(data, sys.stdout)
PY
lake comparator --config "$cfg"
