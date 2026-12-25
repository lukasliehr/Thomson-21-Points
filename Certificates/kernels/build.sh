#!/usr/bin/env bash
# Compiles the kernels and writes the tables into build/ (about 0.5 GB, not tracked by git).
#     bash kernels/build.sh family      for part 2: tables with 24, 36, 60 and 96 nodes
#     bash kernels/build.sh leaves      for parts 3 and 4: tables with 96 and 156 nodes
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
here=$PWD
flags=(-std=c++20 -O3 -march=native -fPIC -shared)
tables() { # folder, nodes for the edges, nodes for the other pairs, option
    mkdir -p "$1"
    (cd "$1" && python3 -B "$here/tables.py" "${@:2}")
}
run() { # starts a command in the background, the loop at the end waits for all of them
    "$@" &
    jobs+=($!)
}
jobs=()
case "${1:-}" in
    family)
        mkdir -p build/family
        run g++ "${flags[@]}" ${SCALAR:+-DSCALAR} family.cpp -o build/family.so
        run g++ "${flags[@]}" -DSCALAR family_faces.cpp -o build/family_faces.so
        for size in '24 192' '36 288' '60 480' '96 640'; do run tables build/family $size; done ;;
    leaves)
        mkdir -p build
        for grid in 96 156; do run g++ "${flags[@]}" -DSCALAR -DFACE_GRID=$grid leaf.cpp -o build/leaf$grid.so; done
        directed=("${flags[@]}" -ffp-contract=off -fno-fast-math)
        run g++ "${directed[@]}" -DDEGREE=6 leaf_interval.cpp -o build/interval6.so
        run g++ "${directed[@]}" -DDEGREE=11 leaf_interval.cpp -o build/interval11.so
        run g++ "${directed[@]}" -DDEGREE=11 -DFORCE leaf_interval.cpp -o build/force11.so
        run tables build/96 96 640 --all-faces
        run tables build/156 156 768 --all-faces ;;
    *) echo 'Usage: bash build.sh family|leaves' >&2; exit 2 ;;
esac
for job in "${jobs[@]}"; do wait "$job"; done
echo "PASS kernels and tables for $1"
