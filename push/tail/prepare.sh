#!/bin/bash
# In an expendable scratch copy on Worldstream. For the production schedule use 5,6.
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
bash build.sh
# Vectorized integer test for search, same sources as scalar replay.
g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 -shared -fPIC verify.cpp -o check.so
g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -shared -fPIC optimize.cpp -o ../order/repair.so
if [[ "${1:-}" == all ]];then
    cd ../fast; python3 enhanced.py
    cd ../diagonal; python3 model.py;python3 patch.py;python3 fine.py
    bash build.sh
    g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -shared -fPIC fine.cpp -o fine.so
    cd ../order;python3 augment.py;python3 relax.py;python3 repair.py
    cmp repair.cpp ../tail/optimize.cpp
    cmp verify.cpp ../tail/verify.cpp
    cmp graph.hpp ../tail/graph.hpp
    cmp extra.py ../tail/extra.py
    bash build.sh
    g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -fno-finite-math-only -funroll-loops -shared -fPIC relax.cpp -o relax.so
fi
