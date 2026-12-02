#!/bin/bash
# Fixed driver (same deadline as the first start).  nice 19, <= 4 worker processes.
cd "$(dirname "$0")"
D=out18m/c9run; DL=$D/deadline.txt
echo "restart with fixed driver $(date -u)" >> $D/run.log
while [ -e /proc/177599 ] || [ -e /proc/177645 ] || [ -e /proc/180044 ] || [ -e /proc/193961 ]; do sleep 20; done
echo "in-flight chunks from first driver finished $(date -u)" >> $D/run.log
# Phase 2a: E<=59 chunks (all from the 169 pairs) lacking an END line
for c in $(grep -E "^E_5[4-9]_" $D/chunklist.txt); do grep -q "^END" $D/out/$c.out 2>/dev/null || echo $c; done > $D/redo_2a.txt
echo "phase2a: $(wc -l < $D/redo_2a.txt) E<=59 chunks to (re)run $(date -u)" >> $D/run.log
xargs -P 4 -I{} bash -c 'rem=$(( $(cat '$DL') - $(date +%s) )); [ $rem -le 0 ] && exit 0
  nice -n 19 timeout $rem ./c/subq 9 0 1 1 5 8 < '$D'/chunks/{} > '$D'/out/{}.out 2> '$D'/out/{}.log' < $D/redo_2a.txt
echo "phase2a done $(date -u)" >> $D/run.log
# Phase 1: generate the missing pairs
touch $D/gen2_done.txt
python3 gen_missing.py > $D/gen_jobs.txt
echo "phase1: $(wc -l < $D/gen_jobs.txt) pairs to generate $(date -u)" >> $D/run.log
xargs -P 4 -L 1 bash -c 'rem=$(( $(cat '$DL') - $(date +%s) )); [ $rem -le 0 ] && exit 0
  i=$0; j=$1; shift 1; f=$(printf "out18m/c9/m_%02d_%02d.txt" $i $j)
  nice -n 19 timeout $rem ./c/cntcanonq 9 68 "$@" > $f.tmp 2> $f.err && mv $f.tmp $f && echo "$i $j lines=$(wc -l < $f) $(cat $f.err)" >> '$D'/gen2_done.txt; rm -f $f.err' < $D/gen_jobs.txt
left=$(python3 gen_missing.py | wc -l)
echo "phase1 done $(date -u): pairs still missing = $left" >> $D/run.log
if [ "$left" != "0" ]; then echo "ERROR: generation incomplete, stopping" >> $D/run.log; exit 1; fi
# Phase 2b: E>=60 over all pairs, E ascending (pair order within a bucket = higher F first), chunks of 20000
nice -n 19 python3 bucket2.py >> $D/run.log 2>&1 || { echo "ERROR in bucket2" >> $D/run.log; exit 1; }
mkdir -p $D/chunks2 $D/out2
for b in $(ls $D/buckets2/E_*.txt | sort); do e=$(basename $b .txt); split -l 20000 -d -a 4 $b $D/chunks2/${e}_c; done
ls $D/chunks2 | sort > $D/chunklist2.txt
echo "phase2b: $(wc -l < $D/chunklist2.txt) chunks $(date -u)" >> $D/run.log
xargs -P 4 -I{} bash -c 'rem=$(( $(cat '$DL') - $(date +%s) )); [ $rem -le 0 ] && exit 0
  nice -n 19 timeout $rem ./c/subq 9 0 1 1 5 8 < '$D'/chunks2/{} > '$D'/out2/{}.out 2> '$D'/out2/{}.log' < $D/chunklist2.txt
echo "ALL DONE $(date -u)" >> $D/run.log
