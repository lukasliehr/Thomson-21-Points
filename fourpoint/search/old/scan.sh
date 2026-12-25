#!/usr/bin/env bash
# scan.sh RUN SECONDS DEG MINNEAR THREADS : background scan of inconsistent quadruples for a run in this directory
cd ~/thomson21-finish.uF4MuBsW/qnt; . ../lean/env.sh; export OMP_NUM_THREADS=1 NTHREAD=$5 MINNEAR=$4 PYTHONPATH=$HOME/thomson21-finish.uF4MuBsW/sdp/entry/search:$HOME/thomson21-finish.uF4MuBsW/sdp/entry/search/ref/reduction/day/solver
nohup nice -n 15 python3 -B -u ../sdp/entry/search/qscan.py $1 $2 $3 > scan_$1.log 2>&1 < /dev/null &
