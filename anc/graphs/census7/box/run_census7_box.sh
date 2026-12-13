#!/usr/bin/env bash
# Verifies the box certificates of census7/box/ (Theorem 8.34(ii)): for each graph, r53_assemble.py checks
# the false-twin quotient (if any) and L, the edge orbits of the automorphism group, and every file with r53_verify.py
# (exact arithmetic). r53_verify.py and r53_assemble.py here are copies of the versions in cbar/.
# Usage: bash run_census7_box.sh [WORKDIR]   (default: ./_work; the certificates are decompressed there)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
PY="${PYTHON:-python3}"
WORK="${1:-$HERE/_work}"
mkdir -p "$WORK"
export OMP_NUM_THREADS=1
for f in "$HERE"/certs/*.jsonl.xz; do
  b="$(basename "$f" .xz)"
  [ -e "$WORK/$b" ] || xz -dc "$f" > "$WORK/$b"
done
(cd "$WORK" && sha256sum -c --quiet "$HERE/certs/SHA256SUMS_uncompressed.txt") && echo "certificate files: SHA-256 OK"
cp "$HERE/r53_verify.py" "$HERE/r53_assemble.py" "$HERE/r42_gap_analysis.json" "$WORK/"
cd "$WORK"
n=0
while read -r g q rest; do
  case "$g" in \#*|"") continue;; esac
  out="$("$PY" r53_assemble.py "$g" "$q" ${q}_F*_e*_edge.jsonl | tail -1)"
  echo "$g ($q): $out"
  case "$out" in *PROVED*) n=$((n+1));; *) echo "FAILED: $g"; exit 1;; esac
done < "$HERE/LIST_box.txt"
echo "ALL $n GRAPHS PROVED"
