#!/bin/bash
# The recorded runs: every stage from a clean clone, with a home directory that holds nothing but a link to the environment.
#     bash verification/clean_replay.sh SOURCE COMMIT WORKDIR ENVIRONMENT [GROUP=WORKERS ...]
# SOURCE       repository, bundle or URL to clone
# WORKDIR      directory for the clones and logs, for example a new directory
# ENVIRONMENT  prefix of the environment, ENVIRONMENT/bin contains python3 and g++
# Groups (default: all, two workers each). They read only tracked files of each other and run at the same time:
#   census     discrete reduction with the stored vectors (check.sh census)
#   optimizer  the same with the vectors produced anew (advance/replay.sh, needs AVX-512)
#   local      local theorems and the reduction to 390 rows (check21.sh new)
#   rows63     from 390 to 63 rows and the refined boxes (coupled, joint, core)
#   rows56     strict, crown59, venture
#   rows50     whole, bend, flux
#   last       the balls, the cells and the coverage (check.sh last)
# optimizer, local, rows63, rows56 and rows50 together run the stages of "bend/replay.sh all".
set -u
[ $# -ge 4 ] || { sed -n 2,17p "$0"; exit 2; }
src=$1; commit=$2; work=$(mkdir -p "$3" && cd "$3" && pwd); env=$4; shift 4
[ $# -gt 0 ] || set -- census=2 optimizer=2 local=2 rows63=2 rows56=2 rows50=2 last=2
[ -d "$work/source" ] || git clone -q --no-checkout "$src" "$work/source" || exit 1
commit=$(git -C "$work/source" rev-parse -q --verify "$commit^{commit}" || git -C "$work/source" rev-parse -q --verify "origin/$commit^{commit}") || { echo "unknown commit" >&2; exit 1; }
group() { # name workers command...
    n=$1; w=$2; shift 2; d=$work/$n; mkdir -p "$d/home/N16"; ln -sfn "$(dirname "$env")" "$d/home/N16/env"
    git clone -q --shared --no-checkout "$work/source" "$d/repo" && git -C "$d/repo" checkout -q --detach "$commit" || { echo "clone failed" > "$d/result"; return; }
    cd "$d/repo" || return; { echo "commit $(git rev-parse HEAD)"; date -u; } > "$d/log"; status=0
    for c in "$@"; do
        echo "##### $c" >> "$d/log"
        env -i HOME="$d/home" PATH="$env/bin:/usr/bin:/bin" LANG=C.UTF-8 WORKERS="$w" LOGDIR="$d/checks" nice -n 10 bash $c >> "$d/log" 2>&1; e=$?
        echo "##### exit $e: $c" >> "$d/log"; [ $e -eq 0 ] || status=$e
    done
    date -u >> "$d/log"; git status --short > "$d/changed.txt"
    echo "exit $status, $(grep -c PASS "$d/log") lines with PASS, $(wc -l < "$d/changed.txt") tracked or new files changed" > "$d/result"
}
for g in "$@"; do
    n=${g%%=*}; w=${g#*=}
    case "$n" in
        census)    group census "$w" "check.sh census" & ;;
        optimizer) group optimizer "$w" "advance/replay.sh" & ;;
        local)     group local "$w" "check21.sh new" & ;;
        rows63)    group rows63 "$w" "coupled/replay.sh new" "joint/replay.sh extension" "core/replay.sh extension" & ;;
        rows56)    group rows56 "$w" "strict/replay.sh rebuild" & ;;
        rows50)    group rows50 "$w" "bend/replay.sh rebuild" "flux/replay.sh extension" & ;;
        last)      group last "$w" "check.sh last" & ;;
        *) echo "unknown group $n" >&2; exit 2 ;;
    esac
done
wait
for g in "$@"; do n=${g%%=*}; echo "$n: $(cat "$work/$n/result" 2>/dev/null)"; done
