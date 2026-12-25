#!/usr/bin/env bash
# Replay of everything in this folder:   WORKERS=8 bash fourpoint/replay.sh [LOGDIR]
# Needs Python 3 with python-flint and numpy (local balls); gmpy2 is optional but much faster (cells).  About 1.2 GB per worker.
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; out="${1:-$here/replay}"; mkdir -p "$out"; w="${WORKERS:-4}"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
( cd "$here" && sha256sum -c --quiet SHA256SUMS ) && echo "checksums ok" || { echo "FAIL checksums"; exit 1; }
jobs="$(python3 - "$here" <<'PY'
import json, sys
from pathlib import Path
h = Path(sys.argv[1]); print("rows\tverify_rows.py\nwords\tverify_words.py\ncover\tverify_cover.py\nselftest\tselftest_check4.py\nball_T\ttball/annulus_T.py R=.235 alpha=.022")
for n, r in (("W1", ".225"), ("W2", ".215"), ("V1", ".19"), ("V2", ".212"), ("V3", ".225"), ("V4", ".22"), ("V5", ".22"), ("V6", ".225")): print("ball_%s\ttball/annulus_B.py centre=%s R=%s" % (n, n, r))
for n in "T W1 W2 V1 V2 V3 V4 V5 V6".split(): print("base_%s\ttball/base_boxes.py centre=%s" % (n, n))
cells = json.loads((h / "certificates" / "cells.json").read_text())
for c in cells: print("cell_%s\tverify_cells.py %s" % (c["name"], c["name"]))
for f in sorted({c["certificate"][:-3] for c in cells}): print("indep_%s\tindependent_check.py %s" % (f, f))
PY
)"
one() { name="${1%%$'\t'*}"; cmd="${1#*$'\t'}"; if (cd "$here" && python3 -B $cmd) > "$out/$name.log" 2>&1 && grep -q "PASS" "$out/$name.log"; then echo "PASS $name"; else echo "FAIL $name (see $out/$name.log)"; fi; }
export -f one; export here out
printf '%s\n' "$jobs" | tr '\n' '\0' | xargs -0 -P "$w" -I{} bash -c 'one "$1"' _ {} | tee "$out/summary.log"
want="$(printf '%s\n' "$jobs" | wc -l)"; got="$(grep -c '^PASS ' "$out/summary.log")"
if [ "$got" -ne "$want" ] || [ "$(sort -u "$out/summary.log" | wc -l)" -ne "$want" ]; then echo "REPLAY FAILED: $got of $want checks passed"; exit 1; fi; echo "ALL PASS: $got of $want checks"
