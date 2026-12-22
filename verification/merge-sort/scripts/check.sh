#!/usr/bin/env bash
# Verifies everything and builds out/main for the run-time tests.
set -o pipefail
. "$(dirname "$(readlink -f "$0")")/../env.sh"; cd "$P"; mkdir -p out
verus "${1:-src/main.rs}" --compile -o "${2:-out/main}" --num-threads 8 \
  -C opt-level=3 -C debug-assertions=on -C overflow-checks=on -A dead_code
