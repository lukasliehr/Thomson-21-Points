#!/bin/bash
set -eu
cd "$(dirname "$0")"/..
cp search/emit.py build/search/
cd build/search
export LD_LIBRARY_PATH="$HOME/N16/env/py/lib" NTHREAD=${NTHREAD:-4}
bash run.sh emit.py "$1"
bash run.sh pack.py "$1" "../$1.xz" 8 .0000004 40 .0000000001
