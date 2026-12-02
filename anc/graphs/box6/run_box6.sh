#!/usr/bin/env bash
# Verifies the box certificates of box6/ (the nine remaining connected graphs on <= 6 vertices).
# Usage: bash run_box6.sh WORKDIR   (WORKDIR holds the decompressed *.jsonl files; run_all.sh prepares it)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
PY="${PYTHON:-python3}"
cd "$1"
for g in C5 G5 net C5pend triP3 G5pend bowtiepend K1K4epend K5pend; do
  "$PY" "$HERE/../cbar/r53_assemble.py" $g $g ${g}_F*_e*_edge.jsonl | tail -1
  R63_GRAPH=$g "$PY" "$HERE/../cbar/independent/check_independent.py" ${g}_F*_e*_edge.jsonl | tail -1
done
