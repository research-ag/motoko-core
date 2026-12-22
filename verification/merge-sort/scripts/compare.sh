#!/usr/bin/env bash
# Runs the Rust port and the original Motoko (moc) on the same cases and
# compares the output, 8 parts at a time. Needs out/main (scripts/check.sh).
. "$(dirname "$(readlink -f "$0")")/../env.sh"; cd "$P"; mkdir -p out
part() {
  sed "s/= PART;/= $1;/" compare/Trace.mo.template > "compare/part$1.gen.mo"
  moc -wasi-system-api "compare/part$1.gen.mo" -o "out/part$1.wasm" || return 1
  wasmtime "out/part$1.wasm" > "out/motoko$1.txt" 2>&1 || { tail -3 "out/motoko$1.txt"; echo "part $1: MOTOKO FAILED"; return 1; }
  "${MAIN:-out/main}" trace "$1" > "out/rust$1.txt" 2>&1 || { tail -3 "out/rust$1.txt"; echo "part $1: RUST FAILED"; return 1; }
  sed -i 's/_//g' "out/motoko$1.txt"  # Motoko prints 1_000 for 1000
  if cmp -s "out/motoko$1.txt" "out/rust$1.txt"; then
    echo "part $1: $(wc -l < "out/rust$1.txt") cases, $(grep -o 'calls=[0-9]*' "out/rust$1.txt" | cut -d= -f2 | paste -sd+ | bc) compare calls, equal"
  else
    echo "part $1: DIFFERENT in $(diff "out/motoko$1.txt" "out/rust$1.txt" | grep -c '^<') of $(wc -l < "out/rust$1.txt") cases, first:"
    diff "out/motoko$1.txt" "out/rust$1.txt" | grep '^[<>]' | head -2; return 1
  fi
}
pids=(); fail=0
for p in 0 1 2 3 4 5 6 7; do part $p & pids+=($!); done
for p in "${pids[@]}"; do wait "$p" || fail=1; done
[ $fail = 0 ] && echo "Rust and Motoko: SAME calls and results" || { echo "Rust and Motoko: NOT the same"; exit 1; }
