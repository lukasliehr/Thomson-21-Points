#!/bin/bash
set -euo pipefail
lib=${1:-"$(dirname "$(dirname "$(command -v python3)")")/lib"}
g++ -std=c++20 -O3 -march=native -fPIC -shared spectral.cpp -L"$lib" -Wl,-rpath,"$lib" -llapack -lblas -o rank.so
