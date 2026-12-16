set -eu
cp ../tail/graph.hpp .
python3 generate.py
g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -shared -fPIC optimize.cpp -o opt.so
g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 -shared -fPIC verify.cpp -o check.so
