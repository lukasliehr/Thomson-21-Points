#!/usr/bin/env bash
# Runs the programs that verify the computer-assisted steps of the proof. README.md describes them.
#
#     bash check.sh                      everything
#     bash check.sh build                checksums, kernels and tables. Needed once
#     bash check.sh part1 ... part6      some parts. After build the parts can run at the same time
#     bash check.sh extra                further tests that the proof does not use
#
# WORKERS is the number of processes of a step (default 8). LOGS is the folder for the output (default build/logs).
set -euo pipefail
cd "$(dirname "$0")"
export WORKERS=${WORKERS:-8} PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
unset PYTHONOPTIMIZE
LOGS=${LOGS:-build/logs}
mkdir -p "$LOGS"

step() { # name of the log file, command
    local name=$1 log="$LOGS/$1.log" start=$SECONDS
    shift
    if "$@" > "$log" 2>&1 && grep -q '^PASS' "$log"; then
        echo "== $name, $((SECONDS - start)) s"
        grep '^PASS' "$log"
    else
        echo "== $name FAILED: $*" >&2
        tail -n 20 "$log" >&2
        exit 1
    fi
}
many() { # program, then the arguments of its runs, WORKERS runs at a time
    local program=$1
    shift
    printf '%s\n' "$@" | xargs -d '\n' -P "$WORKERS" -n 1 python3 -u "$program"
}
checksums() {
    sha256sum --check --quiet SHA256SUMS && echo "PASS checksums of $(wc -l < SHA256SUMS) files"
}
compile() {
    local program
    mkdir -p part1_minimizers/build
    for program in bernstein gap_all; do
        g++ -std=c++20 -O3 "part1_minimizers/$program.cpp" -o "part1_minimizers/build/$program" || return 1  # set -e has no effect here
    done
    echo 'PASS programs of part 1 compiled'
}

build() {
    step checksums checksums
    step build_part1 compile
    step build_family bash kernels/build.sh family
    step build_leaves bash kernels/build.sh leaves
}
part1() {
    for name in energy_bound separation forbidden_triple crossings counts caps completion power_sum gap transfer isolated span; do
        step "1_$name" python3 "part1_minimizers/$name.py"
    done
}
part2() {
    for name in degrees enumeration vectors several weak cases; do
        step "2_$name" python3 "part2_enumeration/$name.py"
    done
}
part3() {
    for name in completions assignments exclusions crossings labels; do
        step "3_$name" python3 "part3_contact_graphs/$name.py"
    done
}
part4() {
    for name in bounds exclusions crossing_sums; do  # exclusions.py includes row_3_77.py
        step "4_$name" python3 "part4_boxes/$name.py"
    done
}
part5() {
    step 5_local python3 part5_balls/local.py
    step 5_minimizer python3 minimizer/check.py
    step 5_balls many part5_balls/ball.py Z T B1 B2 B3 B4 B5 B6 B7
}
part6() {
    step 6_rows python3 part6_cells/rows.py
    step 6_cover python3 part6_cells/cover.py --words
    step 6_cells many part6_cells/cells.py 1rN-a 1rN-b 1rS-a1 "1rS-a1'" 1rS-a2 "1rS-a2'" 1rS-b 1LL NrN NrS NLL 1rr-e \
        0NN 0NX 1rr-a 1rr-b 1rr-c 1rr-d Nrr
}
extra() { # a second program for the certificates of part 6, and two formulas in floating point
    step extra_independent many part6_cells/independent_check.py $(cd part6_cells/certificates && ls *.clusters.xz | sed 's/.clusters.xz//')
    step extra_part2 python3 part2_enumeration/evaluate.py
    step extra_part6 python3 part6_cells/evaluate.py
}

for part in "${@:-all}"; do
    case $part in
        all) build; part1; part2; part3; part4; part5; part6 ;;
        build | part[1-6] | extra) "$part" ;;
        *) sed -n '2,9p' "$0" >&2; exit 2 ;;
    esac
done
echo 'PASS all requested checks'
