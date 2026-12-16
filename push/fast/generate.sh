#!/bin/bash
set -euo pipefail
tar xf ../../census/plantri58.tar.gz
gcc -O2 -march=native -DMAXN=22 -DPLUGIN=../all.c -o tri plantri58/plantri.c
for i in 41 110 297 489 534 601 719 817 939; do
    ./tri -c4g 21 "$i/1000" > "shard$i.g6"
done
wc -l shard*.g6
