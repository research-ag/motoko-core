import Bench "mo:bench-helper";

import Array "../src/Array";
import Nat "../src/Nat";
import Nat32 "../src/Nat32";
import Nat64 "../src/Nat64";
import Runtime "../src/Runtime";
import VarArray "../src/VarArray";

module {
  public func init() : Bench.V1 {
    let description = "Small arrays are the most common input to a sort. Each cell sorts 1,000 different arrays of the column's size, with random or already sorted keys. The elements are records `{ key : Nat; id : Nat }` with `func (a, b) = Nat.compare(a.key, b.key)`. The `sortInPlace` rows first copy each input into a work array: subtract the `copy (baseline)` row to get the cost of the sort.";

    let rows = [
      "copy (baseline)",
      "sortInPlace random",
      "sortInPlace sorted",
      "Array.sort random",
      "Array.sort sorted"
    ];
    let sizes = [2, 3, 4, 6, 8, 9, 12, 16, 20, 24, 32];

    // The elements are records sorted by a field, as most callers sort:
    // moving one stores a pointer, and compare reads the field of each.
    type Record = { key : Nat; id : Nat };
    func byKey(a : Record, b : Record) : { #less; #equal; #greater } = Nat.compare(a.key, b.key);
    func record(k : Nat32, i : Nat) : Record = { key = k.toNat(); id = i };

    // inputs are built once, outside the measured runner
    let calls = 1_000;
    var state : Nat64 = 12_345;
    func next() : Nat32 {
      state := state *% 6_364_136_223_846_793_005 +% 1_442_695_040_888_963_407;
      Nat64.toNat32(state >> 32)
    };
    let random = sizes.map(func n = Array.tabulate(calls, func _ = Array.tabulate(n, func i = record(next(), i))));
    let sorted = sizes.map(func n = Array.tabulate(calls, func k = Array.tabulate(n, func i = record(Nat32.fromIntWrap(k + i), i))));
    let work = sizes.map(func n = VarArray.repeat<Record>({ key = 0; id = 0 }, n));

    Bench.V1(
      { name = "Sorting small arrays"; description; rows; cols = sizes.map(func n = n.toText()) },
      func(r, c) {
        let n = sizes[c];
        let w = work[c];
        func copy(a : [Record]) {
          var i = 0;
          while (i < n) { w[i] := a[i]; i += 1 }
        };
        // one loop per row, so that every row pays the same loop overhead
        switch r {
          case 0 {
            var k = 0;
            while (k < calls) { copy(random[c][k]); k += 1 }
          };
          case 1 {
            var k = 0;
            while (k < calls) { copy(random[c][k]); w.sortInPlace(byKey); k += 1 }
          };
          case 2 {
            var k = 0;
            while (k < calls) { copy(sorted[c][k]); w.sortInPlace(byKey); k += 1 }
          };
          case 3 {
            var k = 0;
            while (k < calls) { ignore random[c][k].sort(byKey); k += 1 }
          };
          case 4 {
            var k = 0;
            while (k < calls) { ignore sorted[c][k].sort(byKey); k += 1 }
          };
          case _ Runtime.unreachable()
        }
      }
    )
  }
}
