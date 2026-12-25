#!/usr/bin/env bash
# lc.sh NAME THREADS JSON : background run of the plain three-point cell solver
cd ~/thomson21-finish.uF4MuBsW/sdp/entry/search; . ../../../lean/env.sh; export OMP_NUM_THREADS=1 BLOCK=512 NTHREAD=$2
nohup bash run.sh ${SCRIPT:-cell.py} "$1" "$3" > "$1.log" 2>&1 < /dev/null &
