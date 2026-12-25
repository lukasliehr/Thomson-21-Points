#!/bin/bash
# The discrete reduction of ../replay.sh with the stored vectors of this folder in place of the optimizer:
# trial energy, geometric premises, enumeration, common table, stored short comparisons, stored certificates, final 25 families.
# Conditional on plantri 5.8 and the mathematical lemmas. Works in a private scratch copy, which is removed at exit.
#     WORKERS=8 bash advance/stored/replay.sh [all|tables]        (tables: the geometric premises have been checked separately)
set -euo pipefail
cd "$(dirname "$0")"/../..
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH";fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export WORKERS=${WORKERS:-8}
mode=${1:-all}
case "$mode" in all|tables);;*) echo 'Use all (default) or tables' >&2;exit 2;;esac
(cd advance/stored && sha256sum --quiet -c SHA256SUMS)
work=$(mktemp -d "${TMPDIR:-$HOME}"/thomson21-replay.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cp -r advance local structure cover geometry push spectral census hinges "$work/"
cd "$work"
python3 -u advance/competitor.py
if test "$mode" = all;then bash advance/prereq.sh;fi
bash advance/degrees/replay.sh
bash advance/stored/build.sh
(cd advance/middle
 # the two low-degree groups, as in small.sh
 cp ../../spectral/tri.c ../degrees/small.c
 gcc -O3 -march=native -DMAXN=22 -DPLUGIN=../small.c -o small ../degrees/plantri58/plantri.c
 ./small -c4g 21 > small.g6
 python3 split.py
 ../degrees/agree ../degrees/cube20.bin base.g6 low0.g6 3 35
 python3 -u ../stored/check.py)
bash advance/certificates.sh
python3 -u advance/final/frontier.py
python3 -u advance/final/chart.py
python3 -u advance/final/reconstruct.py
echo 'PASS discrete reduction with stored vectors. 25 completion families remain, including the candidate.'
