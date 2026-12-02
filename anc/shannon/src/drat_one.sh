#!/bin/bash
# usage: drat_one.sh "<s>|<fix>" outdir solve_timeout_s   -> appends one result line to outdir/results.txt
# Tools from the environment: CADICAL, CAKE_LPR, PYTHON (as in lrat_task.sh).  Used for the first 32 formulas.
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
CADICAL=${CADICAL:-cadical}; CAKE_LPR=${CAKE_LPR:-cake_lpr}; PYTHON=${PYTHON:-python3}; line="$1"; out="$2"; tl="$3"; s="${line%%|*}"; f="${line#*|}"
id=$(echo "$s|$f" | sha256sum | cut -c1-12); cnf=$out/$id.cnf; prf=$out/$id.lrat
FIX="$f" DUMP=$cnf nice -n 19 "$PYTHON" ./goodbox_mu2.py 4 5 "$s" 1 || { echo "$id ERROR-DUMP [$s] $f" >> $out/results.txt; exit 1; }
t0=$(date +%s.%N); nice -n 19 timeout $tl "$CADICAL" -q --lrat=true $cnf $prf > $out/$id.solve.txt 2>&1; rc=$?; t1=$(date +%s.%N)
if [ $rc -ne 20 ]; then echo "$id SOLVE-rc=$rc [$s] $f solve=$(echo "$t1-$t0" | bc)s" >> $out/results.txt; rm -f $prf; exit 0; fi
psz=$(stat -c %s $prf); psha=$(sha256sum $prf | cut -c1-16); csha=$(sha256sum $cnf | cut -c1-16)
t2=$(date +%s.%N); chk=$(nice -n 19 "$CAKE_LPR" $cnf $prf 2>&1 | tail -1); t3=$(date +%s.%N)
echo "$id UNSAT [$s] FIX=$f cnf=$csha proof=${psz}B/$psha solve=$(echo "$t1-$t0" | bc)s check=$(echo "$t3-$t2" | bc)s cake_lpr: $chk" >> $out/results.txt
rm -f $prf
