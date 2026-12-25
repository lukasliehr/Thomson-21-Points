#!/usr/bin/env bash
# Writes SHA256SUMS, the checksums of all programs and data in this folder, without the README and the logs.
set -euo pipefail
cd "$(dirname "$0")"
git ls-files | grep -v '^logs/' | grep -vx 'SHA256SUMS\|README.md' | LC_ALL=C sort | xargs -d '\n' sha256sum > SHA256SUMS
echo "$(wc -l < SHA256SUMS) files"
