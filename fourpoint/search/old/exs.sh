#!/usr/bin/env bash
# exs.sh NAME MODULE [bits] : export a split-model run and check it exactly, in the background with 4 processes
cd ~/thomson21-finish.uF4MuBsW/sdp/entry/search; . ../../../lean/env.sh; export OMP_NUM_THREADS=1 NTHREAD=4 PYTHONPATH="$PWD/ref/reduction/day/solver:$PWD/ref/camp/exact"
nohup nice -n 15 python3 -B -u export_split.py "$1" "$2" "${3:-46}" > "$1.export.log" 2>&1 < /dev/null &
