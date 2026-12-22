# A machine-checked proof of the merge sort

`src/` holds a one-to-one Rust port of the code that `VarArray.sortInPlace`
runs in `src/internal/MergeSort.mo`, at commit `499ad364` (motoko-core PR 588),
with a proof checked by [Verus](https://github.com/verus-lang/verus).

The proof is about the Rust, not the Motoko source. The link between the two is
tested, not proved: see "Only tested".

## Proved

The contract is on `sort_in_place` in `src/sort.rs`. For arrays of fewer than
2^31 elements, of any type:

- For **any** `compare`, even one that is inconsistent or answers differently
  each time: the sort ends, never reads or writes outside the array or its
  buffers, no arithmetic overflows or underflows, the result has the same
  elements as the input, and elements from `size` on are not touched. The
  Motoko uses wrapping arithmetic (`+%`, `-%`); this shows it never wraps.
- If `compare` is a consistent total preorder: the result is also sorted and
  stable. Stable means that for every key, the elements that tie with it are
  the same, in the same order, before and after.

`src/example.rs` uses the contract from verified code, for pairs sorted by key.

## Trusted

- **The two insertion sorts** for up to 8 elements (`src/insertion.rs`). They
  are `external_body`: Verus believes their contract without checking the
  body. `scripts/gen_insertion.py` translates them line by line from
  `InsertionSort.mo`.
- That each call of `compare` ends, and that it does not change the array while
  it is being sorted. Rust rules the second out; Motoko does not.
- Verus and its library `vstd` (including its specifications of `Vec` and
  `leading_zeros`), the Z3 solver and the Rust compiler.

There is no `assume` and no `admit`. `verus --no-cheating` lists every trusted
item: the two insertion sorts, and the call recorder of the tests
(`src/recorder.rs`), whose contract promises nothing.

## Only tested

- **The insertion sorts against their contract**, for lengths 1 to 8: every
  permutation, every array of keys 0 to 2, every way to order and tie the
  elements, and every possible sequence of answers of `compare`, consistent or
  not. Also that nothing outside the range changes.
- **The Rust against the original Motoko** (moc 1.16.0): 288,949 cases with
  about 431 million `compare` calls. For each case both sides print the number
  of calls, a hash of which elements each call got, in order, and a hash of the
  result. Small arrays are covered in full, then every size from 7 to 299, and
  sizes around 8,192 and 16,384, with sorted, descending, tied, mixed and
  random input and with three kinds of inconsistent `compare`.

## Not covered

The bound on the number of comparisons, instruction counts, heap use, and
`sortArray` with its helpers (`sortSmallArray`, `startRun`, `copyStartRun`).

## Check it again

    scripts/setup.sh        # once: Verus, moc and Rust into ./tools (850 MB)
    scripts/check.sh        # verify, and build the tests:  90 verified, 0 errors
    out/main insertion      # test the trusted insertion sorts
    scripts/compare.sh      # compare with the original Motoko
    scripts/plant_bugs.py   # plant 13 bugs; Verus must reject each
    scripts/seeds.sh        # verify with 40 solver seeds

`plant_bugs.py` needs the output of `compare.sh`, and Verus on the `PATH`: run
`. ./env.sh` first.

Versions: Verus 0.2026.12.20.7c69201, Rust 1.100.1, moc 1.16.0. Needs Linux
x86-64, `rustup`, `python3`, `curl`, and `wasmtime` for the comparison.

## Where the Rust differs from the Motoko

- `insertionSortSmall` takes one array instead of the same array twice.
- Plain arithmetic instead of wrapping; proved equal, because nothing wraps.
- `merge_pieces` has two extra `Ghost` arguments. They exist only in the proof.
