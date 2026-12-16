#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if test -x "$HOME/N16/env/py/bin/g++";then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
work=$(mktemp -d "$PWD"/.verify.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cp graph.hpp verify.cpp build.sh tables.py boundary.py extra.py "$work/"
cd "$work"
bash build.sh
python3 -u ../check.py
