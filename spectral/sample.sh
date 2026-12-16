#!/bin/bash
set -euo pipefail
pkg=${1:-"$HOME/thomson-17-32-study/package"}
tar xf "$pkg/census/plantri58.tar.gz"
sed 's/nv<=20/nv<=21/;s/KPRIOR 8000/KPRIOR 5000/' "$pkg/census/sample.c" > sample.c
gcc -O3 -march=native -DMAXN=22 -DPLUGIN=../sample.c -o sample plantri58/plantri.c
for i in 3 4789 9711 13135 16217 19818; do ./sample -pc4 -f4 -u -e51: 21 "$i/20000" > "samp$i"; done
for i in {0..6}; do awk -v k="$i" '$1==k {print $2,$3}' samp[0-9]* | LC_ALL=C sort | sed -n '1,5000p' | cut -d' ' -f2 > "21-r$i.g6"; done
