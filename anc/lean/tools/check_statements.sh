#!/bin/bash
# The statement files are unchanged: their SHA-256 sums match tools/STATEMENT_HASHES.txt.
cd "$(dirname "$0")/.." || exit 2
list=$(grep -v '^#' tools/STATEMENT_HASHES.txt | grep -v '^[[:space:]]*$')
if echo "$list" | sha256sum -c --quiet -; then
  echo "statement files unchanged ($(echo "$list" | grep -c .))"
else
  echo "STATEMENT FILES CHANGED"; exit 1
fi
