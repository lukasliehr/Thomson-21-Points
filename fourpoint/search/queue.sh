#!/usr/bin/env bash
# queue.sh FILE : runs the pattern cells listed in FILE one after another (lines: NAME THREADS JSON). Create FILE.stop to end after the current one.
cd ~/thomson21-finish.uF4MuBsW/sdp/entry/search; . ../../../lean/env.sh; export OMP_NUM_THREADS=1 BLOCK=512
while read -r name thr json; do [ -z "$name" ] && continue; [ -e "$1.stop" ] && exit 0; [ -e "$name.log" ] && grep -q RESULT "$name.log" && continue
  export NTHREAD=$thr; bash run.sh fam.py "$name" "$json" > "$name.log" 2>&1 < /dev/null; echo "$(date +%H:%M) $name $(grep RESULT $name.log | cut -c1-70)" >> "$1.done"; done < "$1"
