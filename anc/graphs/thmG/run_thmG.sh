#!/usr/bin/env bash
# Runs both exact verifiers of graphs/thmG/ (Theorem 8.31) and fails unless each reports ALL CHECKS PASSED.
# Usage: bash run_thmG.sh [WORKERS]     (needs sympy; WORKERS worker processes, default 4)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
PY="${PYTHON:-python3}"
W="${1:-4}"
export OMP_NUM_THREADS=1 R43_WORKERS="$W"
cd "$HERE"
out39="$("$PY" r39_verify.py r39_certs.json "$W")"; printf '%s\n' "$out39" | tail -6
printf '%s\n' "$out39" | grep -qx "ALL CHECKS PASSED" || { echo "thmG: r39_verify.py failed"; exit 1; }
out43="$("$PY" r43_verify.py A B C M)"; printf '%s\n' "$out43" | grep -E "^PART [ABCM]" ; printf '%s\n' "$out43" | tail -1
printf '%s\n' "$out43" | grep -qx "ALL CHECKS PASSED" || { echo "thmG: r43_verify.py failed"; exit 1; }
echo "thmG: ALL CHECKS PASSED"
