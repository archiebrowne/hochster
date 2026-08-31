#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"
LOG_FILE="$REPO_ROOT/build.log"
PROFILE_LAKEFILE="$REPO_ROOT/.lakefile.profile.lean"

cleanup() {
  rm -f "$LOG_FILE"
  rm -f "$PROFILE_LAKEFILE"
}
trap cleanup EXIT

cd "$REPO_ROOT"

LEAN_ARGS=(
  -Dtrace.profiler=true
  -Dtrace.profiler.useHeartbeats=true
  -Dtrace.profiler.threshold=10000
  -DElab.async=false
)

args_literal=$(printf '"%s", ' "${LEAN_ARGS[@]}")
args_literal="#[${args_literal%, }]"

sed "s/^package hochster where/package hochster where\n  moreLeanArgs := $args_literal/" \
  "$REPO_ROOT/lakefile.lean" > "$PROFILE_LAKEFILE"

echo "Running: lake -f .lakefile.profile.lean clean && lake -f .lakefile.profile.lean exe cache get && lake -f .lakefile.profile.lean build"

lake -f "$PROFILE_LAKEFILE" clean
lake -f "$PROFILE_LAKEFILE" exe cache get
lake -f "$PROFILE_LAKEFILE" build 2>&1 | tee "$LOG_FILE"

total=$( { grep -E '^\[Elab\.command\] \[[0-9.]+\]' "$LOG_FILE" 2>/dev/null || true; } \
  | awk -F'[][]' '{s += $4} END {printf "%.0f", s + 0}')

if [[ -z "$total" || "$total" == "0" ]]; then
  echo "No Elab.command heartbeat entries found in build.log."
  exit 0
fi

printf '%s raw heartbeats (%s in maxHeartbeats units)\n' \
  "$total" \
  "$(awk -v s="$total" 'BEGIN {printf "%.0f", s / 1000}')"
