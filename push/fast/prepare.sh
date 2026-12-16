#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
if [ -x "$HOME/N16/env/py/bin/g++" ]; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
src=${1:-../../census/plantri58.tar.gz}
echo "e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8  $src" | sha256sum -c
tar xf "$src"
gcc -O2 -march=native -DMAXN=22 -DPLUGIN=../all.c -o tri plantri58/plantri.c
(cd v3 && bash build.sh)
bash build.sh
for nm in '24 192' '36 256' '66 512'; do
  set -- $nm
  python3 -B tables.py "$1" "$2"
  python3 -B boundary.py "$1"
done
