#!/usr/bin/env bash
# Runs every verifier of the ancillary data for the section "Graph tensors".
# Usage: bash run_all.sh [quick]
#   quick: skip the independent re-check of the K1K3K2 certificate (the largest file set).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
PY="${PYTHON:-python3}"
WORK="${WORK:-$HERE/_work}"
mkdir -p "$WORK"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1

echo "== decompressing certificates into the scratch directory (WORK)"
for f in "$HERE"/cbar/certs/*.jsonl.xz "$HERE"/box6/certs/*.jsonl.xz; do
  [ -e "$f" ] || continue
  b="$(basename "$f" .xz)"
  [ -e "$WORK/$b" ] || xz -dc "$f" > "$WORK/$b"
done
for sums in "$HERE"/cbar/certs/SHA256SUMS_uncompressed.txt "$HERE"/box6/certs/SHA256SUMS_uncompressed.txt; do
  [ -e "$sums" ] || continue
  (cd "$WORK" && sha256sum -c "$sums")
done

echo "== census6: metric certificates (connected graphs on 4-6 vertices)"
(cd "$HERE/census6" && "$PY" verify_census6.py | tail -4)

echo "== conjK: Conjecture K fails on CAT(0) configurations"
(cd "$HERE/conjK" && "$PY" r51_counterexample.py | tail -2 && "$PY" r51_verify_integer.py | tail -2 && "$PY" ptolemy_witness_K1K3K2.py | tail -2)

echo "== cbar: odd-cycle complements and K1v(K3+K2), verifier r53_verify.py"
cd "$WORK"
"$PY" "$HERE/cbar/r53_assemble.py" C7bar C7bar C7bar_*.jsonl | tail -2
"$PY" "$HERE/cbar/r53_assemble.py" C9bar C9bar C9bar_*.jsonl | tail -2
"$PY" "$HERE/cbar/r53_assemble.py" C11bar C11bar C11bar_*.jsonl | tail -2
"$PY" "$HERE/cbar/r53_assemble.py" C13bar C13bar C13bar_*.jsonl | tail -2
"$PY" "$HERE/cbar/r53_assemble.py" C15bar C15bar C15bar_*.jsonl | tail -2
"$PY" "$HERE/cbar/r53_assemble.py" K1K3K2 K1K3K2 K1K3K2_*.jsonl | tail -2

echo "== cbar: independent checker (shares no code with r53_*.py)"
for g in C7bar C9bar C11bar C13bar C15bar; do
  R63_GRAPH=$g "$PY" "$HERE/cbar/independent/check_independent.py" ${g}_*.jsonl | tail -3
done
if [ "${1:-}" != "quick" ]; then
  R63_GRAPH=K1K3K2 "$PY" "$HERE/cbar/independent/check_independent.py" K1K3K2_*.jsonl | tail -3
fi

if ls "$HERE"/box6/run_box6.sh >/dev/null 2>&1; then
  echo "== box6: remaining connected graphs on <= 6 vertices"
  bash "$HERE/box6/run_box6.sh" "$WORK"
fi
echo "== all checks finished"
