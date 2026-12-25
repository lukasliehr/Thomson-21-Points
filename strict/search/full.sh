#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 -B search/mesh.py
python3 -B search/higher.py
for file in hmesh hspread;do
 g++ -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -std=c++20 -shared -fPIC build/"$file".cpp -o build/"$file"-tmp.so
 mv build/"$file"-tmp.so build/"$file".so
done
