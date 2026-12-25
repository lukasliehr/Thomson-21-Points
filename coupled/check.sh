#!/bin/bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH"
cd "$(dirname "$0")"
mkdir -p build
g++ -O3 -march=native -std=c++20 -ffp-contract=off -fno-fast-math -fPIC -shared -I ../push/tail adapt.cpp -o build/strict-tmp.so
mv build/strict-tmp.so build/strict.so
g++ -O3 -march=native -std=c++20 -ffp-contract=off -fno-fast-math -fPIC -shared -I ../push/tail controls.cpp -o build/sample-tmp.so
mv build/sample-tmp.so build/sample.so
