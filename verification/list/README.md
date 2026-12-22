# A machine-checked proof of the core of List

`src/list.rs` and `src/bits.rs` hold a one-to-one Rust port of the core of
`src/List.mo` (main at `158f218a`), with a proof checked by
[Verus](https://github.com/verus-lang/verus):

- `empty`, `size`, `isEmpty`, `get`, `at`, `put`, `add`, `removeLast`, `clear`,
  `first`, `last`;
- the private functions `locate`, `dataBlockSize`, `newIndexBlockLength`,
  `growIndexBlockIfNeeded`, `shrinkIndexBlockIfNeeded`.

The proof is about the Rust, not the Motoko source. The link between the two is
tested, not proved: see "Only tested".

## Proved

For Lists of up to 2^61 elements, of any type:

- **The answers are right.** A List behaves like a plain sequence. `add` appends
  one element and changes nothing else, `put` changes one element, `removeLast`
  removes the last one and returns it, `get` returns `null` exactly when the
  index is out of range (also from 2^64 on), and `at` and `put` trap exactly
  then. `run` in `src/calls.rs` states this for any sequence of these calls on
  an empty List.
- **The layout stays valid.** This is `wf` in `src/list.rs`: the size of every
  data block, a slot holds an element exactly when its index is below the size
  (so removed elements are not kept alive), at most one spare data block after
  the current one, and an index block of a length 1, 2, 3, 4, 6, 8, 12, ... that
  is at most `2 * blockIndex + 1`.
- **The bit tricks are exact**: `locate` and its copies in `get`, `at` and `put`
  for all 64-bit indices, and the division by 3 in `size`, `dataBlockSize` and
  `newIndexBlockLength` for every block index that such a List can have.
- **Nothing else can trap**: no other array access is out of bounds, and no
  arithmetic overflows where the Motoko does not intend it.
- **The time.** A step is a function call, one round of a loop, or one slot of a
  new array; the code does a fixed amount of work between two steps.
  - `size`, `isEmpty`, `get`, `at`, `put`, `first`, `last`: 1 step, so O(1).
    `empty` and `clear`: 2 steps.
  - `add` and `removeLast`: O(1) amortized. Any `k` calls of the functions above
    on an empty List take at most `25 * k + 7` steps in total.
  - One `add` takes at most `4 * blockIndex + 3` steps, and one `removeLast` at
    most `3 * blockIndex + 2`. As `blockIndex^2 <= 4.5 * size + 1`, the worst case
    is O(sqrt(size)).

  The constants are not tight.
- **The memory.** An array of `n` slots takes `n` words and a header (3 words
  in moc 1.16.0). Below, `r` is the square root of the size, rounded up.
  - **At rest** a List of `size` elements holds at most `size + 8 * r + 5` words
    and `5 * r + 4` headers. So the waste is O(sqrt(size)). It depends on the
    size now, not on how large the List was before. More exactly, the waste is
    at most `(10 * blockIndex + 5) / 3` words and `2 * blockIndex + 2` headers.
    This counts a header for every empty data block, even where several slots of
    the index block share one. It is `waste` in `src/list.rs`.
  - **During a call**, what the List held before and all that the call allocates
    are together at most `size + 14 * r + 8` words and `5 * r + 7` headers, with
    the size before the call. So this also covers the moment when the old and
    the new index block both exist.
  - **Allocated**: nothing by `size`, `isEmpty`, `get`, `at`, `put`, `first` and
    `last`. Any `k` calls on an empty List allocate at most `25 * k + 7` words
    and `3 * k + 2` headers in total, so O(1) amortized per call.

## Trusted

- That steps and arrays are counted in the right places. The counters (`Meter`
  in `src/cost.rs`) exist only in the proof and can only count up.
  `scripts/check_meter.py` checks that every method and every loop counts and
  that new arrays are only made through the counter.
- Verus and its library `vstd` (including its specifications of `Vec`, `swap`
  and `leading_zeros`), the Z3 solver and the Rust compiler.

Nothing in the port is trusted: no `assume`, no `admit`, no `external_body`.
`verus --no-cheating` accepts all of it.

## Only tested

**The Rust against the original `List.mo`** (moc 1.16.0). About 2.07 million
calls on 478 Lists of up to 8,200 elements: every size from 0 to 399 and the
sizes around 256, 512, ..., 8,192, where data blocks double and the index block is
full, each approached from both sides, and long random runs. After every call
the answer, `blockIndex`, `elementIndex`, the sizes of the index block and of
all data blocks, and the bytes that the call allocated are compared, and after
every 64th call all slots too. The Motoko side measures the bytes with
`rts_total_allocation`; they are exactly 8 for each slot and 24 for each array.
(Calls of `get` with an index from 2^61 on are left out of the byte count: there
the index itself is an object in the heap.) The
position arithmetic is also compared on 204,800 indices up to 2^64, without
building such Lists. 14 calls of `at` and `put` out of range are checked to trap
in the Motoko.

## Not covered

The rest of `List.mo` (iterators, `map`, `sort`, `truncate`, conversions, ...),
what `add` does at 2^61 elements, instruction counts, the memory of the elements
themselves, and when the garbage collector frees arrays that are no longer used.

## Check it again

    scripts/setup.sh        # once: Verus, moc and Rust into ./tools (850 MB)
    scripts/check.sh        # verify, and build the tests:  122 verified, 0 errors
    scripts/compare.sh      # compare with the original Motoko
    scripts/plant_bugs.py   # plant 23 bugs; Verus must reject each
    scripts/seeds.sh        # verify with 40 solver seeds
    scripts/check_meter.py  # check that every loop and method is counted

`plant_bugs.py` needs the output of `compare.sh`, and Verus on the `PATH`: run
`. ./env.sh` first.

Versions: Verus 0.2026.12.20.7c69201, Rust 1.100.1, moc 1.16.0. Needs Linux
x86-64, `rustup`, `python3`, `curl`, and `wasmtime` for the comparison.

## Where the Rust differs from the Motoko

- Where the Motoko traps, `at` and `put` return `Err(Trap)`.
- `blockIndex`, `elementIndex` and the index of `at` and `put` are 64-bit
  numbers instead of `Nat`; a larger index makes the Motoko trap at once. `get`
  takes a 128-bit index, to keep its check for large ones.
- When the index block is replaced, the data blocks are swapped into the new one
  instead of copied by reference, since a Rust array has one owner. The old
  index block is dropped right after.
- Every method has an extra `meter` argument with the counters. In the compiled
  program it only holds two numbers for the comparison of allocated bytes; no
  method reads them.
