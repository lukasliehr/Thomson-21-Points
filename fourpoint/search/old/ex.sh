#!/usr/bin/env bash
# ex.sh NAME [bits] : export and exactly verify a quad.py run in the background
cd ~/thomson21-finish.uF4MuBsW/sdp/entry/search; . ../../../lean/env.sh; export OMP_NUM_THREADS=1 BLOCK=512 NTHREAD=2 PYTHONPATH="$PWD/ref/reduction/day/solver:$PWD/ref/camp/exact"
nohup nice -n 15 python3 -B -u export4q.py "$1" "${2:-46}" > "$1.export.log" 2>&1 < /dev/null &
