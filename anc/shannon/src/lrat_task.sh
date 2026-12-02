#!/bin/bash
# One LRAT certification: dump CNF (goodbox_mu2.py), CaDiCaL --lrat under a CPU cap, cake_lpr check, record, delete proof.
# usage: lrat_task.sh "<s>|<fix>" <cpu_cap_seconds>
# Tools from the environment: CADICAL (CaDiCaL 3.1.0 binary), CAKE_LPR (cake_lpr binary), PYTHON (with python-sat).
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
CADICAL=${CADICAL:-cadical}; CAKE_LPR=${CAKE_LPR:-cake_lpr}; PYTHON=${PYTHON:-python3}; line="$1"; cap="$2"; s="${line%%|*}"; f="${line#*|}"
id=$(echo "$s|$f" | sha256sum | cut -c1-12); mkdir -p lrat; cnf=lrat/$id.cnf; prf=lrat/$id.lrat
FIX="$f" DUMP=$cnf nice -n 19 "$PYTHON" ./goodbox_mu2.py 4 5 "$s" 1 || { echo "$id DUMPERR [$s] FIX=$f"; exit 0; }
t0=$(date +%s.%N)
( ulimit -c 0; ulimit -t "$cap"; exec nice -n 19 "$CADICAL" -q --lrat=true "$cnf" "$prf" ) > lrat/$id.solve.txt 2>&1; rc=$?
t1=$(date +%s.%N); st=$(echo "$t1-$t0" | bc)
if [ $rc -ne 20 ]; then rm -f "$prf"; echo "$id CAP rc=$rc [$s] FIX=$f solve=${st}s"; exit 0; fi
psz=$(stat -c %s "$prf"); psha=$(sha256sum "$prf" | cut -c1-16); csha=$(sha256sum "$cnf" | cut -c1-16)
chk=""; for hs in "16384 8192" "49152 16384"; do set -- $hs
  t2=$(date +%s.%N); chk=$(nice -n 19 "$CAKE_LPR" --CML_HEAP_SIZE=$1 --CML_STACK_SIZE=$2 "$cnf" "$prf" 2>&1 | tail -1); t3=$(date +%s.%N)
  case "$chk" in *"VERIFIED UNSAT"*) break;; esac; done
rm -f "$prf"
echo "$id UNSAT [$s] FIX=$f cnf=$csha proof=${psz}B/$psha solve=${st}s check=$(echo "$t3-$t2" | bc)s cake_lpr: $chk"
