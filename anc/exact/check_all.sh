#!/bin/bash
# Check all 46 certificates of Theorems A and B with the stand-alone checker.
# usage: bash check_all.sh [NPROC]    (default 4 processes; about 2.4 CPU-hours in total)
cd "$(dirname "$0")"
N=${1:-4}; fail=0
export OMP_NUM_THREADS=1
for f in certificates/*.cert.xz; do
  python3 check_cert.py "$f" "$N" || fail=1
done
python3 coverage.py || fail=1
if [ $fail -eq 0 ]; then echo "ALL CERTIFICATES PASS"; else echo "SOME CHECK FAILED"; exit 1; fi
