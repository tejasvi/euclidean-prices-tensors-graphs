#!/bin/bash
# Forbidden constructs in the Lean sources (sorry, admit, axiom declarations, native_decide,
# bv_decide, ofReduceBool, implemented_by, extern).  Exit 1 if any is found in code.
cd "$(dirname "$0")/.." || exit 2
hits=$(grep -rnE '\bsorry\b|\badmit\b|^\s*(private\s+|noncomputable\s+|protected\s+)*axiom\s|native_decide|bv_decide|ofReduceBool|implemented_by|@\[extern' \
  --include=*.lean CapsetPaper CapsetPaper.lean | grep -vE '^[^:]+:[0-9]+:\s*--')
if [ -n "$hits" ]; then echo "$hits"; echo "FORBIDDEN CONSTRUCTS FOUND"; exit 1; fi
echo "no forbidden constructs in $(find CapsetPaper -name '*.lean' | wc -l) files"
