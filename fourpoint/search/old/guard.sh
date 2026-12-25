#!/usr/bin/env bash
# guard.sh NAME LIMIT_GB : stop my run NAME (started from this folder) when its resident memory exceeds the limit
while true; do p=$(ps -u "$USER" -o pid=,args= | awk -v n="$1" '$2=="python3" && $3=="-B" && $4=="-u" && $6==n {print $1}' | head -1); [ -z "$p" ] && exit 0; r=$(ps -o rss= -p "$p"); if [ "${r:-0}" -gt $(( $2 * 1048576 )) ]; then kill "$p"; echo "guard: stopped $1 at $r kB" >> "$1.log"; exit 1; fi; sleep 5; done
