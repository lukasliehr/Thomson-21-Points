#!/bin/bash
# Extra production commands. All paths for data are relative to the calling directory.
set -euo pipefail
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
p=$(cd "$(dirname "$0")" && pwd)
case "${1:-}" in
  prepare) bash "$p/tail/prepare.sh" all; (cd "$p/force";bash build.sh);;
  run|verify)
    if [[ $# != 3 ]];then echo "Supply SOURCE.g6 OUTPUT." >&2;exit 2;fi
    opt=()
    if [[ $1 == verify ]];then opt+=(--verify); fi
    python3 -u "$p/tail/apply.py" "$2" "$3/certs" --sequence "${SEQUENCE:-5,6}" --workers "${WORKERS:-16}" "${opt[@]}"
    python3 -u "$p/force/many.py" "$3/certs/open.g6" "$3/bits" --workers "${WORKERS:-16}" "${opt[@]}"
    echo "Unresolved graph6 records"
    wc -l "$3/bits/open.g6"
    ;;
  *) echo 'Use prepare, run or verify.' >&2; exit 2;;
esac
