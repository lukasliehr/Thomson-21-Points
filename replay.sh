#!/usr/bin/env bash
# Run on Worldstream. The caller supplies the source folder. Use a private scratch copy.
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++"; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export WORKERS=${WORKERS:-5}
work=$(mktemp -d "$PWD"/.work.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cp -r local bridge classification data geometry structure spectral hinges census cover changes "$work/"
cd "$work"
cmp data/reference.txt local/reference.txt
cmp data/reference.txt bridge/reference.txt
case "${1:-all}" in
  local|global|all|triangles|families) mode=${1:-all};;
  *) echo 'Usage: bash replay.sh [all|local|global|triangles|families]' >&2; exit 2;;
esac
if test "$mode" = local || test "$mode" = all; then
    python3 -u local/check.py
    python3 -u local/midpoint.py
    python3 -u bridge/check.py
    python3 -u bridge/exchange.py
    python3 -u classification/check.py
fi
if test "$mode" = global || test "$mode" = all; then
    bash structure/check.sh --aux
    python3 cover/check_constant.py
    (cd geometry
     g++ -O3 -std=c++20 bern.cpp -o bern
     g++ -O3 -std=c++20 ../structure/counts/ref/bern.cpp -o counts-bern
     python3 -u verify.py
     python3 -u corollaries.py ./counts-bern)
fi
if test "$mode" = triangles || test "$mode" = all; then
    (cd spectral
     bash replay_all.sh
     python3 label.py gap44 sample44-end.g6 --it 360 420 590 --out last-sample.g6
     test -f last-sample.g6 && test ! -s last-sample.g6)
    (cd census
     echo 'e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8  plantri58.tar.gz'|sha256sum -c
     tar xf plantri58.tar.gz plantri58/plantri.c
     cp plantri58/plantri.c .
     echo '3f70de5a3cacc78b2ed25b6a257588da94a518d8ae1dae74bcd0bf259cea07e8  plantri.c'|sha256sum -c
     gcc -O2 -march=native -DMAXN=22 -DPLUGIN=../spectral/tri.c -o small plantri.c
     ./small -c4 -g 21 > small.g6
     mv checksums.txt expected.txt
     bash batch.sh
     cmp expected.txt checksums.txt
     python3 -u summary.py)
    (cd hinges
     tar xf generated.tar.xz
     mv left.g6 expected.g6
     g++ -O3 -march=native -std=c++20 -shared -fPIC face.cpp -o grid.so
     python3 table3.py 144
     python3 -u check.py 144 "$WORKERS"
     cmp left.g6 expected.g6
     mv after.g6 expected-after.g6
     python3 table3.py 184
     python3 -u check.py 184 1 higher
     cmp after.g6 expected-after.g6)
    (cd census
     tar xf vec.tar.xz
     ln -s ../hinges/grid.so .
     ln -s ../hinges/tab144.npy .
     rm -f left.g6
     python3 -u ../hinges/check.py 144 "$WORKERS" open.g6
     test -f left.g6 && test ! -s left.g6)
    echo 'PASS: crossing-free triangulations leave 36 records.'
fi
if test "$mode" = families || test "$mode" = all; then
    (cd spectral; tar xf graphs.tar.xz tri7.g6)
    (cd geometry
     tar xf ../census/plantri58.tar.gz plantri58/plantri.c
     cp plantri58/plantri.c .
     echo '3f70de5a3cacc78b2ed25b6a257588da94a518d8ae1dae74bcd0bf259cea07e8  plantri.c'|sha256sum -c
     gcc -O3 -march=native -DPLUGIN=tri.c plantri.c -o tri
     ./tri -c4g 21 repeated.g6 2>repeated.log
     cmp repeated.g6 max6.g6
     diff <(grep -E '^[0-9]+ [0-9]+ [0-9]+ ' tri.log) <(grep -E '^[0-9]+ [0-9]+ [0-9]+ ' repeated.log)
     echo 'PASS 36,356,611 initial triangulations in the degree range')
    bash cover/test.sh
    bash cover/eight.sh
fi
echo "PASS $mode. The global search remains open."
