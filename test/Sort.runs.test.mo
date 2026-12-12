// @testmode wasi

// Stability around the lengths of runs the sort keeps, at every size from
// 17 to 300. A file of its own because a wasi test never frees what it
// allocates, and Sort.test.mo already takes over 3 GB.
//
// Runs, kept runs and the look for runs are the terms of the glossary at
// the top of src/internal/MergeSort.mo.

import Array "../src/Array";
import Nat "../src/Nat";
import Nat64 "../src/Nat64";
import Order "../src/Order";
import Runtime "../src/Runtime";
import VarArray "../src/VarArray";
import PRNG "../src/internal/PRNG";
import { test } "mo:test";

type E = (Nat, Nat);

/// Random numbers from the library's SFC64 generator, seeded, so that
/// failures reproduce.
class Random(seed : Nat64) {
  let generator = PRNG.sfc64a();
  generator.init(seed);
  public func below(bound : Nat) : Nat = (generator.next() % bound.toNat64()).toNat()
};

func byKey(a : E, b : E) : Order.Order = Nat.compare(a.0, b.0);

/// The same as longRunFor in src/internal/MergeSort.mo: the shortest run
/// that is kept, for n elements.
func longRunFor(n : Nat) : Nat {
  var bits = 0;
  while (2 ** bits <= n) bits += 1;
  if (n < 36) 9 else if (n < 64) n / 4 else if (n < 256) 32 else if (n < 8_192) n / 8 else n / bits
};

/// Traps unless `output` is the stable sort of `input`, whose ids are the
/// positions: sorted by key, equal keys in ascending id, every id once.
func checkStableSort(context : Text, input : [E], output : [E]) {
  func fail(why : Text) {
    Runtime.trap(context # ": " # why # "\n  input  " # debug_show input # "\n  output " # debug_show output)
  };
  if (output.size() != input.size()) fail("size " # output.size().toText());
  let seen = VarArray.repeat(false, input.size());
  var i = 0;
  while (i < output.size()) {
    let (key, id) = output[i];
    if (id >= input.size() or input[id].0 != key) fail("element " # debug_show (key, id) # " is not in the input");
    if (seen[id]) fail("element " # debug_show (key, id) # " appears twice");
    seen[id] := true;
    if (i > 0) {
      let (k0, id0) = output[i - 1];
      if (k0 > key) fail("not sorted at " # i.toText());
      if (k0 == key and id0 > id) fail("not stable at " # i.toText())
    };
    i += 1
  }
};

test(
  "runs just shorter and longer than the ones kept, at every size from 17 to 300",
  func() {
    // Runs of longRun - 1, longRun and longRun + 1 elements, on both sides
    // of the length that is kept, and of 1.5 * longRun and one less, which
    // are kept wherever the look jumps into them. Each is ascending with
    // ties, strictly descending or descending with ties, and starts the
    // array, sits in the middle, or starts longRun / 2 + 1 elements in, just
    // past where the look jumps after a short run. The other keys are random
    // and tie with the run's. Sort.test.mo checks that every sort but
    // Array.sort makes the same comparisons as VarArray.sortInPlace, so these
    // two are enough.
    let random = Random(11);
    let sizes = Array.tabulate(284, func i = i + 17).concat([511, 1_000, 4_097, 8_191]);
    for (n in sizes.values()) {
      let longRun = longRunFor(n);
      for (len in [(longRun - 1 : Nat), longRun, longRun + 1, (3 * longRun / 2 - 1 : Nat), 3 * longRun / 2].values()) {
        if (len <= n) {
          for (at in [0, (n - len : Nat) / 2, longRun / 2 + 1].values()) {
            if (at + len <= n) {
              let context = "size " # n.toText() # ", run of " # len.toText() # " at " # at.toText();
              func check(shape : Text, run : Nat -> Nat) {
                let input = Array.tabulate(n, func i = (if (i >= at and i < at + len) run(i - at) else random.below(len / 2 + 2), i));
                let inPlace = input.toVarArray<E>();
                inPlace.sortInPlace(byKey);
                checkStableSort(context # ", " # shape # ", VarArray.sortInPlace", input, inPlace.toArray());
                checkStableSort(context # ", " # shape # ", Array.sort", input, input.sort(byKey))
              };
              check("ascending with ties", func j = j / 2);
              check("strictly descending", func j = len - j);
              check("descending with ties", func j = (len - j : Nat) / 2)
            }
          }
        }
      }
    }
  }
)
