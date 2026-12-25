#!/bin/bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"/..
mkdir -p build
cp ../push/entry/{check16.py,codec.py,reference.txt,saddle.txt} build/
cp -r ../push/entry/search build/
cd build/search
cp ../../search/{design.py,emit.py} .
python3 -B setup.py
make -C ref/reduction/day/solver CXX=g++
bash run.sh polish.py build
g++ -O3 -march=native -ffast-math -std=c++17 -shared -fPIC jac.cpp -o jac.so
src="$HOME/thomson-n20-route/Thomson20-CAP"
cp "$src"/engine/{accelerate.py,tile.py,fast.cpp,chol.cpp} .

g++ -march=native -ffast-math -O3 -std=c++20 -shared -fPIC -fopenmp fast.cpp -o fast.so
g++ -march=native -ffast-math -O3 -std=c++20 -shared -fPIC -fopenmp chol.cpp -L"$HOME/N16/env/py/lib" -lopenblas -o chol.so
