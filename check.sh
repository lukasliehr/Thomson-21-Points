#!/usr/bin/env bash
# Entry point for the computer-assisted proof for 21 points. See VERIFY.md.
#     WORKERS=8 bash check.sh                          all three parts, one after the other
#     WORKERS=8 bash check.sh census|reductions|last   one part (the parts are independent and may run at the same time)
# census      Parts 1 and 2 of PROOF.md: properties of minimizers, enumeration, 25 completions. Uses the stored vectors, no optimizer
# reductions  Parts 3 to 5: from the 25 completions to the 50 boxes, and the local theorems about P and Z
# last        Steps 5.7 and 6: the nine other balls, the 19 cells, the coverage, the description of the minimizer
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x "$HOME/N16/env/py/bin/python3" ]]; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export WORKERS=${WORKERS:-8} PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
parts=("$@"); [[ $# -gt 0 ]] || parts=(census reductions last)
for part in "${parts[@]}"; do
    case "$part" in census|reductions|last) ;; *) echo 'Usage: bash check.sh [census] [reductions] [last]' >&2; exit 2 ;; esac
done
python3 -B -c 'import sys, flint, numpy; print("Python", sys.version.split()[0], "python-flint", flint.__version__, "numpy", numpy.__version__)'
g++ --version | head -n 1
for part in "${parts[@]}"; do
    echo "== $part: start $(date -u)"
    case "$part" in
        census) bash advance/stored/replay.sh ;;
        reductions) bash bend/replay.sh previous
            echo 'The line above is the wording of 17 December. The 50 remaining boxes are treated by the part "last".' ;;
        last) bash fourpoint/replay.sh "${LOGDIR:-fourpoint/replay}"
            python3 -B theorem/minimizer.py ;;
    esac
    echo "== PASS $part: end $(date -u)"
done
