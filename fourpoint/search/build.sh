#!/usr/bin/env bash
# build.sh : fetch the certificates from the server, write the final manifest and the checksums, copy the package into a fresh directory on the server
set -euo pipefail
R=/home/lukas_lean2/Desktop/N21/repo; F=$R/fourpoint; W=/tmp/claude-1004/s/542983661915/scratchpad/certs; S=/tmp/claude-1004/s/542983661915/scratchpad/sm
rsync -a "worldstream:thomson21-finish.uF4MuBsW/package/fourpoint/certificates/" $W/
rm -rf $F/certificates.new; python3 $S/finalize.py $W $F
mkdir -p /tmp/claude-1004/s/542983661915/scratchpad/replaced; rm -rf /tmp/claude-1004/s/542983661915/scratchpad/replaced/certificates; mv $F/certificates /tmp/claude-1004/s/542983661915/scratchpad/replaced/certificates; mv $F/certificates.new $F/certificates
find $F -name __pycache__ -prune -exec rm -rf {} +
(cd $F && find certificates tball -type f ! -name '*.log' -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS && sha256sum check4.py independent_check.py verify_cells.py verify_cover.py mkrows.py selftest_check4.py replay.sh ../push/entry/check16.py ../push/entry/codec.py ../bridge/saddle.txt ../push/stationary/second.txt >> SHA256SUMS && wc -l SHA256SUMS)
ssh -o BatchMode=yes worldstream 'rm -rf ~/thomson21-finish.uF4MuBsW/final && mkdir -p ~/thomson21-finish.uF4MuBsW/final/push/entry ~/thomson21-finish.uF4MuBsW/final/push/stationary ~/thomson21-finish.uF4MuBsW/final/bridge'
rsync -a --exclude search --exclude landscape --exclude logs $F "worldstream:thomson21-finish.uF4MuBsW/final/"
rsync -a $R/push/entry/check16.py $R/push/entry/codec.py "worldstream:thomson21-finish.uF4MuBsW/final/push/entry/"; rsync -a $R/push/stationary/second.txt "worldstream:thomson21-finish.uF4MuBsW/final/push/stationary/"; rsync -a $R/bridge/saddle.txt "worldstream:thomson21-finish.uF4MuBsW/final/bridge/"
