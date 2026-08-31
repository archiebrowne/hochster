#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"
LOG_FILE="$REPO_ROOT/build.log"

cleanup() {
  rm -f "$LOG_FILE"
}
trap cleanup EXIT

cd "$REPO_ROOT"

LEAN_ARGS=(
  -Dtrace.profiler=true
  -Dtrace.profiler.useHeartbeats=true
  -Dtrace.profiler.threshold=10000
  -DElab.async=false
)

export LEAN_OPTS="${LEAN_ARGS[*]}"

echo "Running: lake clean && lake exe cache get && LEAN_OPTS='${LEAN_OPTS}' lake build"

lake clean
lake exe cache get
lake build 2>&1 | tee "$LOG_FILE"

total=$( { grep -E '^info: .*\[Elab\.command\]' "$LOG_FILE" 2>/dev/null || true; } \
  | awk -F'[][]' '{s += $4} END {printf "%.0f", s + 0}')

if [[ -z "$total" || "$total" == "0" ]]; then
  echo "No Elab.command heartbeat entries found in build.log."
  exit 0
fi

printf '%s raw heartbeats (%s in maxHeartbeats units)\n' \
  "$total" \
  "$(awk -v s="$total" 'BEGIN {printf "%.0f", s / 1000}')"
