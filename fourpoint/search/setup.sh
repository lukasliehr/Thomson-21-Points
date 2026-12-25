#!/bin/bash
# Prepares a working directory for the certificate search. Nothing here is part of the proof.
#     bash fourpoint/search/setup.sh WORKDIR        then see README.md
# Needs g++ with OpenMP, OpenBLAS (set LIB to its folder if it is not on the default path), Python with numpy, scipy, python-flint, gmpy2.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../.." && pwd); mkdir -p "$1"; w=$(cd "$1" && pwd)
if test -x "$HOME/N16/env/py/bin/g++"; then export PATH="$HOME/N16/env/py/bin:$PATH" LIB=${LIB:-$HOME/N16/env/py/lib}; fi
# the programs look for the earlier stages and the centres of the balls below $HOME/thomson21-finish.uF4MuBsW, solve.sh sets HOME to this folder
root=$w/home/thomson21-finish.uF4MuBsW; mkdir -p "$root/base" "$root/tball/push/stationary" "$w/run/ref/reduction/day/solver"
ln -sfn "$repo" "$root/base/Thomson21-bend"; cp "$repo/fourpoint/tball/perms.json" "$root/tball/"; cp "$repo"/fourpoint/tball/[VW]?.txt "$root/tball/push/stationary/"
cd "$w/run"; cp "$here"/*.py "$here"/*.cpp "$here"/data/* "$here/old/quad.py" "$repo/fourpoint/check4.py" "$repo"/push/entry/{check16,codec}.py .
cp -r "$here/ref/camp" ref/; cp "$here"/base/* ref/reduction/day/solver/
link=(-lopenblas); test -z "${LIB:-}" || link=(-L"$LIB" -Wl,-rpath,"$LIB" -lopenblas)
g++ -O3 -march=native -fopenmp -shared -fPIC kern.cpp -o kern.so "${link[@]}"
g++ -O3 -march=native -fopenmp -shared -fPIC csys.cpp -o csys.so "${link[@]}"
g++ -O3 -march=native -ffast-math -std=c++20 -fopenmp -shared -fPIC chol.cpp -o chol.so "${link[@]}"
make -s -C ref/reduction/day/solver
python3 - "$here/specs.json" <<'PY'
import json, sys
from pathlib import Path
for k, v in json.loads(Path(sys.argv[1]).read_text()).items():      # one file per cell with the settings of the final run
    Path("cell_" + k.replace("'", "p") + ".json").write_text(json.dumps(v["spec"]))
PY
cat > solve.sh <<'SH'
#!/bin/bash
# bash solve.sh NAME THREADS CELL.json     solves one cell, output in NAME.log
cd "$(dirname "$0")"; export HOME="$PWD/../home" PYTHONPATH="$PWD/ref/reduction/day/solver:$PWD/ref/camp/exact" NTHREAD=$2 BLOCK=512 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exec nice -n 10 python3 -B -u fam.py "$1" "$(cat "$3")"
SH
echo "ready: $w/run"
