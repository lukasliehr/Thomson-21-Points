#!/usr/bin/env bash
# stop.sh NAME... : stop my own background runs "python3 -B -u SCRIPT NAME ..." started from this scratch directory
for n in "$@"; do ps -u "$USER" -o pid=,args= | awk -v n="$n" '$2=="python3" && $3=="-B" && $4=="-u" && $6==n {print $1}' | while read p; do d=$(readlink /proc/$p/cwd); case "$d" in $HOME/thomson21-finish.uF4MuBsW/*) kill $p && echo "stopped $n $p";; esac; done; done
