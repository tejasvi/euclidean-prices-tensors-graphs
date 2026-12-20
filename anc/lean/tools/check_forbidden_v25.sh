#!/bin/bash
# Forbidden constructs (sorry, sorryAx, admit, axiom declarations, native_decide, bv_decide, ofReduceBool,
# implemented_by, extern, unsafe, opaque declarations, debug options, csimp, run_cmd, addDecl) in every Lean file of the package, including the check folders added in
# version 2.5.  Exit 1 if any is found in code.
cd "$(dirname "$0")/.." || exit 2
dirs="CapsetPaper CapsetPaper.lean P2Check AxiomsCheck QHCheck ZhouCheck tools"
hits=$(grep -rnE '\bsorry\b|sorryAx|\badmit\b|^\s*(private\s+|noncomputable\s+|protected\s+)*axiom\s|native_decide|bv_decide|ofReduceBool|implemented_by|@\[extern|\bunsafe\b|^\s*opaque\s|set_option\s+debug|@\[csimp|\brun_cmd\b|\baddDecl\b' \
  --include=*.lean $dirs | grep -vE '^[^:]+:[0-9]+:\s*--')
if [ -n "$hits" ]; then echo "$hits"; echo "FORBIDDEN CONSTRUCTS FOUND"; exit 1; fi
echo "no forbidden constructs in $(find $dirs -name '*.lean' | wc -l) files"
