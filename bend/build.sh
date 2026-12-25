#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B ../strict/layout.py
python3 -B build.py
g++ -O3 -march=native -ffp-contract=off -fno-fast-math -std=c++20 -shared -fPIC -I. -I../coupled -I../strict/build build/verify.cpp -o build/fresh.so
mv build/fresh.so build/verify.so
