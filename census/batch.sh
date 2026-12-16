#!/usr/bin/env bash
# Run in a scratch directory with built spectral/ as sibling.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
gcc -O3 -march=native -DMAXN=22 -DPLUGIN=tri21.c plantri.c -o tri21
jobs=${WORKERS:-5}
run_part(){
 local id=$1
 ./tri21 -c4 -g 21 "$id/12" >"t$id.g6" 2> "generate$id.log"
 cd ../spectral
 local f="../census/"
 python3 -u replay.py --hist hist44.table --rank rank44.table --out "${f}r$id.g6" "${f}t$id.g6" > "${f}rank$id.log"
 if test -s "${f}r$id.g6"; then
  python3 -u label.py gap44 "${f}r$id.g6" --it 130 175 190 --out "${f}s$id.g6" > "${f}label$id.log"
  python3 -u label.py gap44 "${f}s$id.g6" --it 245 330 430 --out "${f}z$id.g6" > "${f}second$id.log"
 else
  : > "${f}z$id.g6"
 fi
}
export -f run_part
seq 0 11 | xargs -P "$jobs" -n1 bash -eu -c 'run_part "$1"' _
cat z{0..11}.g6 > open.g6
wc -l t{0..11}.g6 open.g6
sha256sum t{0..11}.g6 r{0..11}.g6 s{0..11}.g6 z{0..11}.g6 open.g6 > checksums.txt
