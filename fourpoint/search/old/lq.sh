#!/usr/bin/env bash
# lq.sh NAME THREADS JSON : background run of qnt.py
cd ~/thomson21-finish.uF4MuBsW/qnt; . ../lean/env.sh; export OMP_NUM_THREADS=1 BLOCK=512 NTHREAD=$2 PYTHONPATH=$HOME/thomson21-finish.uF4MuBsW/sdp/entry/search/ref/reduction/day/solver
nohup nice -n 15 python3 -B -u ${SCRIPT:-qnt.py} "$1" "$3" > "$1.log" 2>&1 < /dev/null &
