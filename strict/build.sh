#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B layout.py
g++ -O3 -march=native -ffp-contract=off -fno-fast-math -std=c++20 -shared -fPIC -I../coupled sample.cpp -o build/fresh.so
mv build/fresh.so build/strict.so
