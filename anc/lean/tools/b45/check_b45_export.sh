#!/bin/bash
# Self-contained reproducibility check for B45Unsat (CapsetPaper/CompHyp/B45.lean):
#  1. removes tools/b45/export/* and re-exports the 71 Lean formulas `Cnf.toDimacs (b45Formula p)` with compiled
#     #eval (lake env lean tools/b45/export_b45.lean); that file also parses each shipped file with parseDimacs and
#     compares it with the generated formula ("parsed and equal: 71 of 71");
#  2. extracts the shipped archive anc/shannon/certificates/b45_cnfs.tar.xz into a fresh directory;
#  3. loops over the 71 ids of anc/shannon/certificates/lrat_certificates.txt and checks, for each, that
#     sha256(export) = its cnf_sha256 there, that the export is byte-identical (cmp) to the fresh extraction, and that
#     the line says "s VERIFIED UNSAT";
#  4. exits 1 unless all of this holds for exactly 71 ids, the archive has exactly 71 members, and the export printed
#     "exported 71 formulas" and "parsed and equal: 71 of 71".
# usage (from anywhere): tools/b45/check_b45_export.sh   [ANC=/path/to/anc]
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)   # the Lean project root (tools/b45/ is two levels below)
# the paper's ancillary directory (override with the environment variable ANC); default: the parent directory
# of the Lean project root, which is the ancillary directory when the package sits in anc/lean
ANC="${ANC:-$ROOT/..}/shannon/certificates"
cd "$ROOT" || exit 2
echo "archive sha256: $(sha256sum "$ANC/b45_cnfs.tar.xz" | cut -d' ' -f1)"
echo "certificates sha256: $(sha256sum "$ANC/lrat_certificates.txt" | cut -d' ' -f1)"
mkdir -p tools/b45/export && rm -f tools/b45/export/*
# the export reads the shipped files for its parse check from tools/b45/cnf_extract/b45_cnfs/: refresh that copy too
FRESH=$(mktemp -d "$ROOT/tools/b45/fresh_XXXXXX") || exit 2
tar -xJf "$ANC/b45_cnfs.tar.xz" -C "$FRESH" || { echo "FAIL: cannot extract archive"; exit 1; }
rm -rf tools/b45/cnf_extract && mkdir -p tools/b45/cnf_extract && cp -r "$FRESH/b45_cnfs" tools/b45/cnf_extract/
members=$(find "$FRESH/b45_cnfs" -type f | wc -l)
out=$(lake env lean tools/b45/export_b45.lean 2>&1 | grep -v 'local changes\|^  /')
echo "$out"
ok=0; bad=0; n=0
while read -r id case_rest; do
  n=$((n+1))
  line=$(grep "^$id " "$ANC/lrat_certificates.txt")
  want=$(echo "$line" | sed -n 's/.*cnf_sha256=\([0-9a-f]\{64\}\).*/\1/p')
  f="tools/b45/export/$id.cnf"
  if [ -f "$f" ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$want" ] && cmp -s "$f" "$FRESH/b45_cnfs/$id.cnf" \
     && echo "$line" | grep -q 's VERIFIED UNSAT'; then ok=$((ok+1)); else bad=$((bad+1)); echo "MISMATCH $id"; fi
done < <(grep -v '^#' "$ANC/lrat_certificates.txt" | grep -E '^[0-9a-f]{12} ')
exported=$(ls tools/b45/export/*.cnf 2>/dev/null | wc -l)
rm -rf "$FRESH"
echo "ids in lrat_certificates.txt: $n  archive members: $members  exported files: $exported  identical: $ok  mismatched: $bad"
if [ "$n" -eq 71 ] && [ "$ok" -eq 71 ] && [ "$bad" -eq 0 ] && [ "$members" -eq 71 ] && [ "$exported" -eq 71 ] \
   && echo "$out" | grep -q 'exported 71 formulas' && echo "$out" | grep -q 'parsed and equal: 71 of 71'; then
  echo "CHECK PASSED: 71/71"; exit 0
fi
echo "CHECK FAILED"; exit 1
