#!/usr/bin/env bash
# Production interface for the first THREE family comparisons. Does not assert global optimality.
set -euo pipefail
cd "$(dirname "$0")"/fast
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
case "${1:-}" in
  prepare)
    bash prepare.sh
    bash ../speed/setup.sh
    ;;
  run|verify|audit|bulk-run|bulk-verify|bulk-audit)
    if [[ $# != 4 ]];then echo "Supply OUTPUT START STOP (half-open residue range)." >&2; exit 2;fi
    mode=${1#bulk-}
    job=day
    if [[ $1 == bulk-* ]];then job=bulk;fi
    output=$2
    lo=$3
    hi=$4
    if [[ "$mode" != audit ]];then
      extra=()
      if [[ "$mode" == verify ]];then extra+=(--verify); fi
      python3 -u "$job.py" --output "$output" --start "$lo" --stop "$hi" --workers "${WORKERS:-20}" --chunk 48 "${extra[@]}"
    fi
    python3 -B "audit_$job.py" --output "$output" --start "$lo" --stop "$hi" --chunk 48
    ;;
  *) echo "Use prepare, run, audit or verify. See push/README.md." >&2; exit 2;;
esac
