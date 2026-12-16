#!/bin/bash
# Standalone reduction through the frontier, conditional on plantri and the mathematical lemmas.
set -euo pipefail
cd "$(dirname "$0")"/..
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH";fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export WORKERS=${WORKERS:-16}
work=$(mktemp -d "$HOME"/thomson21-replay.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cp -r advance local structure cover geometry push spectral census hinges "$work/"
cd "$work"
unset TUNE
python3 -u advance/competitor.py
case "${1:-all}" in
  all) bash advance/prereq.sh;;
  tables) echo 'Assuming geometric and structural premises have been checked separately';;
  *) echo 'Use all (default) or tables' >&2;exit 2;;
esac
bash advance/degrees/replay.sh
bash advance/middle/prepare.sh
bash advance/middle/small.sh
(cd advance/middle
 python3 -u sweep.py
 python3 -u late.py m)
python3 -u advance/checkstreams.py
bash advance/certificates.sh
python3 -u advance/final/frontier.py
python3 -u advance/final/chart.py
python3 -u advance/final/reconstruct.py
echo 'PASS reduction. 25 entire completion families remain, including the candidate.'
