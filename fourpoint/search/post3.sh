#!/usr/bin/env bash
# post3.sh "RUN PACKED CELL TEXT" ... : for each run in turn wait for the result; if the bound is positive export, check exactly, pack, add to the manifest, replay
S=~/thomson21-finish.uF4MuBsW/sdp/entry/search; K=~/thomson21-finish.uF4MuBsW/package; cd $S; . ../../../lean/env.sh; export OMP_NUM_THREADS=1 NTHREAD=4 PYTHONPATH="$S/ref/reduction/day/solver:$S/ref/camp/exact"
for a in "$@"; do read -r n p c t <<< "$a"; until grep -q "RESULT" "$S/$n.log" 2>/dev/null; do sleep 20; done; sleep 5; cd $S
  if ! grep RESULT "$n.log" | grep -q "bound-E0 0\."; then echo "$(date +%H:%M) $n NOT CLOSED $(grep RESULT $n.log | cut -c1-70)" >> post.done; continue; fi
  grep -q VERIFIED "$n.export.log" 2>/dev/null || nice -n 15 python3 -B -u export_split.py "$n" fam 46 > "$n.export.log" 2>&1
  nice -n 15 python3 -B packs.py "$n" "$p" 34 1e-7 28 > "$n.pack.log" 2>&1
  (cd $K; flock add.lock python3 -B addcell.py "$n" "$p" "$c" "$t: E(Y) <= U implies that Y lies in a certified ball." > "$S/$n.add.log" 2>&1; nice -n 15 python3 -B fourpoint/verify_cells.py "$c" "$c'" > "$S/$n.replay.log" 2>&1)
  echo "$(date +%H:%M) $n $(grep RESULT $n.log | cut -c8-60) | $(tail -n 1 $n.export.log | cut -c1-110) | $(head -c 330 $n.replay.log | tr '\n' ' ')" >> post.done
done
