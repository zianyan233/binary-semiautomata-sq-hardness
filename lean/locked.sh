#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lock=/tmp/math-sprint-lean-build.lock
while ! mkdir "$lock" 2>/dev/null; do
    if [[ -f "$lock" ]]; then exec flock -x "$lock" "$@"; fi
    sleep 0.2
done
trap 'rmdir "$lock"' EXIT
flock -x "$lock" "$@"
