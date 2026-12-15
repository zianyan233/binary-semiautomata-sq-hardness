#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./locked.sh bash -ec '
  lean --version
  lake build BinarySQ
' 2>&1 | tee build.log
python3 - <<'PY' | tee -a build.log
import re
from pathlib import Path
src = Path("BinarySQ.lean").read_text()
log = Path("build.log").read_text()
if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide)\b",src):
    raise SystemExit("Unexpected proof escape")
names = re.findall(r"^#print axioms (BinarySQ\.\w+)",src,re.M)
reports = dict(re.findall(r"'(BinarySQ\.\w+)' depends on axioms:\s*\[([^\]]*)\]",log))
if not names or set(names) != set(reports):
    raise SystemExit("Missing axiom reports")
for name, report in reports.items():
    if set(map(str.strip,report.split(","))) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(f"Unexpected axioms in {name}")
if "error:" in log or "warning:" in log:
    raise SystemExit("Review compiler diagnostics")
print(f"PASS. {len(names)} axiom reports. Standard axioms only.")
PY
