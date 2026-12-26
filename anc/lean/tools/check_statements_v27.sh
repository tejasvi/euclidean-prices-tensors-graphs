#!/bin/bash
# The statement files of versions 2.4, 2.5, 2.6 and 2.7 are unchanged: their SHA-256 sums match
# tools/STATEMENT_HASHES.txt, tools/STATEMENT_HASHES_V25.txt, tools/STATEMENT_HASHES_V26.txt and
# tools/STATEMENT_HASHES_V27.txt.
cd "$(dirname "$0")/.." || exit 2
list=$(cat tools/STATEMENT_HASHES.txt tools/STATEMENT_HASHES_V25.txt tools/STATEMENT_HASHES_V26.txt tools/STATEMENT_HASHES_V27.txt | grep -v '^#' | grep -v '^[[:space:]]*$')
if echo "$list" | sha256sum -c --quiet -; then
  echo "statement files unchanged ($(echo "$list" | grep -c .))"
else
  echo "STATEMENT FILES CHANGED"; exit 1
fi
