#!/usr/bin/env bash
# Verifies with N solver seeds (default 40), 8 at a time, and counts the results.
. "$(dirname "$(readlink -f "$0")")/../env.sh"; cd "$P"
seq 1 "${1:-40}" | xargs -P 8 -I{} sh -c 'verus src/main.rs --num-threads 2 --smt-option smt.random_seed={} 2>&1 | grep -E "^verification|^ +--> src"' | sort | uniq -c
