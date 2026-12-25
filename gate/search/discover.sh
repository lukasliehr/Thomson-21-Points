#!/usr/bin/env bash
# Optional proposals only. Run in a fresh Worldstream copy from the project root.
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for item in transverse affine aggregate; do python3 -B gate/search/matrices.py "$item"; done
mkdir -p gate/engine
cp push/entry/{check16.py,codec.py,saddle.txt,reference.txt} gate/engine/
cp -r push/entry/search gate/engine/
cp gate/search/floors.py gate/engine/search/
cd gate/engine/search
python3 -B setup.py "${N15_REFERENCE:-$HOME/Thomson-15-Points/Certificates/Reference}"
make -C ref/reduction/day/solver CXX=g++
bash run.sh polish.py build
g++ -O3 -march=native -ffast-math -std=c++17 -shared -fPIC jac.cpp -o jac.so
sed -i 's/pp-U<-.0006/pp-U<-.05/;s/best-U>-.0007/best-U>-.0501/;s/for i in range(90):/for i in range(52):/' central.py
bash run.sh floors.py reach8 0 8 flo559_611_624_643 11 .010 1
python3 -B pack.py reach8 ../../proposed/reach8.xz 8 .0000002 40 .0000000001
