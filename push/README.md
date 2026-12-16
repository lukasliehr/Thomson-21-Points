# Replaying the N21 extension on Worldstream

Start with [the assessment and mathematical route](../N21-DAY.md). This folder extends the earlier checksum-pinned [baseline](../BASELINE.md). A successful replay confirms the specified reductions. Global optimality remains open.

The extraction on Worldstream is under `/home/lukas/thomson-n21-20261215/Thomson21-day`. Use a scratch copy for the calculations below. They build on the server, generate tables and write output files. Python assertions must be enabled. The numerical fitting kernels use the AVX-512 capabilities of this server. A solver is free to propose different coefficients, but every exclusion must pass the checked inequality. The scalar replays of stored factors avoid dependence on an optimizer.

## Mathematical premises and complete low-degree groups

The baseline [replay](../replay.sh) includes the old structural and geometric witnesses, the low-degree census, the old exact triangulation screen and the isolated minimum. Use the existing Worldstream toolchain and a single BLAS thread per worker.

~~~bash
cd /home/lukas/thomson-n21-20261215/Thomson21-day
sha256sum --quiet -c DAY.sha256
tmp=$(mktemp -d "$HOME/thomson-n21-20261215/recheck.XXXXXXXX")
cp -a . "$tmp/"
cd "$tmp"
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export WORKERS=12
bash replay.sh
bash push/check.sh core
bash push/check.sh six
bash push/runner.sh prepare
bash push/stage.sh prepare
bash push/one/replay.sh
bash push/force/replay.sh
~~~

[check.sh](check.sh) can also run `geometry` and `local` separately. The relevant [geometry](logs/geometry.log), [local](logs/local.log) and [degree-six](logs/six.log) logs were obtained on fresh copies. The [additional graph identifications](core/final.log), [groupings](core/groups.log) and [stopping tests](core/free.log) were subsequently added to the script. The other local certificates are documented with the [stationary comparisons](stationary/README.md). The [conditional proof replay](force/replay.sh) first rebuilds its tables, then verifies [487 stored comparisons](tail/audit.log) and the [later implications](force/audit.log). The final low-degree lists are [57](force/reduced.g6) and [88](one/bits/open.g6). The [one-seven instructions](one/README.md) explain the two versions of the same filtered input.

## Reproducing the samples

The sample results support the time estimate. They are unnecessary in a future complete run if it reprocesses all of their records. These commands start after the preparations above, from the scratch root. The first command extracts the stress set and prepares the enhanced library. The [sample description](fast/README.md) also explains how to regenerate those inputs from the nine raw generator shards.

~~~bash
(cd push/fast && bash replay.sh)
bash push/batch/replay.sh
bash push/speed/replay.sh
(cd push/fast && python3 ../batch/profile_counts.py)
(cd push/fast && python3 ../batch/relabel.py)
python3 push/ledger.py
python3 push/batch/cost.py
python3 push/speed/summary.py
python3 push/speed/forecast.py
python3 push/diagonal/count.py
~~~

The [six-shard replay](batch/README.md) supplies the 181 inputs to the later comparison, with 42 further inputs from the stress sample. Use the same [stored-factor verification](force/replay.sh) to cover these and the 336 inputs from the degree-six group. The optional experiments in `general` and `ten` describe less effective schedules and are outside the proof. Only the files read by the replays matter. Discovery code in `search` folders can require historical scratch input or a separate numerical environment.

## Production stream

For a fresh run, use [runner.sh](runner.sh) and [stage.sh](stage.sh) after their two preparations. These commands illustrate the **complete intended range**. It has not been run as a whole. Paths to output below are absolute. Keep output outside the released files.

~~~bash
export WORKERS=20
out=$(mktemp -d "$HOME/thomson-n21-20261215/bulk.XXXXXXXX")
bash push/runner.sh bulk-run "$out/first" 0 1000
bash push/stage.sh run "$out/first/open-0000-1000.g6" "$out/later"
wc -l "$out/later/bits/open.g6"
~~~

The optional prefix `bulk-` selects exactly the graphs of maximum degree eight or at least two vertices of degree seven, by checking \(\sum_i(\deg(i)-6)_+\ge2\). The other graphs must be covered by the two complete groups above. The full audit checks the raw generator census of 1,174, 3,149,774 and 33,205,663, and the selected totals of 0, 3,131,437 and 33,205,663. For the unpartitioned maximum-degree-seven and eight benchmark use `run` in a separate directory. Both support half-open ranges in 0 through 1,000. For parallel jobs give separate stages nonoverlapping ranges, then run `bulk-audit` over the full first-stage output. The first three comparisons use atomic checkpoints and trust completed chunks on restart. `bulk-verify` recomputes all numerical proposals, all integer checks and all survivor bytes. An audit alone checks bookkeeping.

The later stages retain compressed integer factors and recheck all cached positive comparisons on restart. They use the direct adaptive test and longer retry, followed by conditional face comparisons on the remaining stream. To run every experimental fit in the original order, set `SEQUENCE=0,1,2,3,4,5,6` on a fresh output. `stage.sh verify` rechecks the supplied later proof without repeating the search. Use the same sequence and source. [A smoke test](logs/stage.log) included a cold run, a resumed run and forced replay on 14 inputs.

~~~bash
bash push/runner.sh bulk-verify "$out/first" 0 1000
bash push/stage.sh verify "$out/first/open-0000-1000.g6" "$out/later"
~~~

**A nonempty output always remains an obligation.** The current automatic chain does not perform the last hand-selected implications used for one shard record, the special local comparisons or the exterior proof. Explicit certificates, or a full verified recursive cover, are required there. The run-time estimate counts one pass with all acceptance checks. Repeating an entire discovery run for independent validation would add time.
