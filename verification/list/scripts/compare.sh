#!/usr/bin/env bash
# Runs the Rust port and the original List.mo (moc) on the same calls and
# compares the output, 8 parts at a time. Needs out/main (scripts/check.sh).
. "$(dirname "$(readlink -f "$0")")/../env.sh"; cd "$P"; mkdir -p out
# The original, with three of its private functions made public for the test.
sed -E 's#^(import .* )"([A-Za-z0-9/]+)";#\1"../../../src/\2";#; s/^  func (locate|dataBlockSize|newIndexBlockLength)\(/  public func \1(/' ../../src/List.mo > compare/List.gen.mo
[ "$(diff ../../src/List.mo compare/List.gen.mo | grep '^>' | grep -vc '^> import')" = 3 ] || { echo "List.mo has changed"; exit 1; }
part() {
  sed "s/= PART;/= $1;/" compare/Trace.mo.template > "compare/part$1.gen.mo"
  moc -wasi-system-api "compare/part$1.gen.mo" -o "out/part$1.wasm" 2> "out/moc$1.txt" || { cat "out/moc$1.txt"; return 1; }
  wasmtime "out/part$1.wasm" > "out/motoko$1.txt" 2>&1 || { tail -3 "out/motoko$1.txt"; echo "part $1: MOTOKO FAILED"; return 1; }
  "${MAIN:-out/main}" "$1" > "out/rust$1.txt" 2>&1 || { tail -3 "out/rust$1.txt"; echo "part $1: RUST FAILED"; return 1; }
  sed -i 's/_//g' "out/motoko$1.txt"  # Motoko prints 1_000 for 1000
  if cmp -s "out/motoko$1.txt" "out/rust$1.txt"; then
    echo "part $1: $(grep -c calls= "out/rust$1.txt") Lists, $(grep -o 'calls=[0-9]*' "out/rust$1.txt" | cut -d= -f2 | paste -sd+ | bc) calls, largest $(grep -o 'most=[0-9]*' "out/rust$1.txt" | cut -d= -f2 | sort -n | tail -1), $(grep -o 'bytes=[0-9]*' "out/rust$1.txt" | cut -d= -f2 | paste -sd+ | bc) bytes allocated, equal"
  else
    echo "part $1: DIFFERENT, first:"
    diff "out/motoko$1.txt" "out/rust$1.txt" | grep '^[<>]' | head -2; return 1
  fi
}
trap_case() { # name, size, call
  sed "s/SIZE/$2/; s/CALL/$3/" compare/Trap.mo.template > "compare/trap$1.gen.mo"
  moc -wasi-system-api "compare/trap$1.gen.mo" -o "out/trap$1.wasm" 2> "out/moct$1.txt" || { cat "out/moct$1.txt"; return 1; }
  if ! wasmtime "out/trap$1.wasm" > "out/trap$1.txt" 2>&1 && grep -q "before the call" "out/trap$1.txt" && ! grep -q "NO TRAP" "out/trap$1.txt"; then
    echo "$3 traps at size $2: $(grep -m1 -i 'bounds\|losing' "out/trap$1.txt")"
  else
    echo "$3 at size $2: DID NOT TRAP"; return 1
  fi
}
pids=(); fail=0
for p in 0 1 2 3 4 5 6 7; do part $p & pids+=($!); done
for p in "${pids[@]}"; do wait "$p" || fail=1; done
i=0; pids=()
for c in "0 at(list,0)" "0 put(list,0,7)" "1 at(list,1)" "1 put(list,1,7)" "6 at(list,6)" "6 put(list,6,7)" "7 at(list,7)" "7 put(list,7,7)" \
  "8 at(list,8)" "8 put(list,8,7)" "9 at(list,1000000000000)" "9 put(list,1000000000000,7)" "9 at(list,18446744073709551616)" "9 put(list,18446744073709551616,7)"; do
  trap_case $i $c & pids+=($!); i=$((i + 1)); [ $((i % 7)) = 0 ] && { for p in "${pids[@]}"; do wait "$p" || fail=1; done; pids=(); }
done
[ $fail = 0 ] && echo "Rust and Motoko: SAME answers, layouts and allocated bytes" || { echo "Rust and Motoko: NOT the same"; exit 1; }
