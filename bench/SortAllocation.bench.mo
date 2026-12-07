import Bench "mo:bench-helper";

import Array "../src/Array";
import Iter "../src/Iter";
import Nat "../src/Nat";
import Nat64 "../src/Nat64";
import VarArray "../src/VarArray";

module {
  public func init() : Bench.V1 {
    let description = "The inputs on which the sorts allocate the most, records sorted by `Nat.compare` on their `key` field. Random keys, where `VarArray.sortInPlace` allocates a buffer of half the array; and random keys with one long run, of 1.5 * `max(32, n / 8)` elements from n / 8 on (from 17 to 63 elements, a run of `max(9, n / 4)` at the start), which the sort keeps: it then records the pieces in two arrays of at most 17 slots on top of a buffer that is still half the array, since the final merge needs it. Sizes just above a power of two make `Iter.sort` double its collection array once more for one element. Up to 256 elements each cell sorts 1,000 different arrays, at 1,024 and 1,025 elements 10, above one. Each cell sorts its own arrays, built before the measurement.";

    var state : Nat64 = 0x5f5f_5f5f_5f5f_5f5f;
    func next() : Nat {
      state := state *% 6_364_136_223_846_793_005 +% 1_442_695_040_888_963_407;
      Nat64.toNat(state >> 33)
    };

    // random keys with one run that the sort keeps
    func withRun(n : Nat) : [Nat] {
      let a = VarArray.tabulate<Nat>(n, func _ = next());
      let (from, len) = if (n < 64) (0, Nat.min(Nat.max(9, n / 4), n)) else {
        let m = Nat.max(32, n / 8);
        (n / 8, m * 3 / 2)
      };
      let run = a.sliceToArray(from, from + len).sort(Nat.compare);
      var i = 0;
      while (i < len) {
        a[from + i] := run[i];
        i += 1
      };
      a.toArray()
    };

    let shapes = ["random", "one long run"];
    let sorts = ["VarArray.sortInPlace", "Array.sort", "Iter.sort"];
    let rows = sorts.flatMap(func sort = shapes.map(func shape = sort # ", " # shape).values());
    let sizes = [16, 17, 63, 64, 65, 100, 128, 256, 1_024, 1_025, 65_536, 65_537];
    let calls = [1_000, 1_000, 1_000, 1_000, 1_000, 1_000, 1_000, 1_000, 10, 10, 1, 1];
    let cols = sizes.map(func n = n.toText());

    type Record = { key : Nat; id : Nat };
    func records(k : [Nat]) : [Record] = Array.tabulate(k.size(), func i = { key = k[i]; id = i });
    func keys(shape : Nat, n : Nat) : [Nat] = if (shape == 0) Array.tabulate(n, func _ = next()) else withRun(n);

    // inputs[row][col][call]; the in-place rows get mutable copies
    let inputs = Array.tabulate(rows.size(), func r = Array.tabulate(sizes.size(), func c = Array.tabulate(calls[c], func _ = records(keys(r % shapes.size(), sizes[c])))));
    let mutable = inputs.map(func byCol = byCol.map(func byCall = byCall.map(func a = a.toVarArray<Record>())));

    func byKey(a : Record, b : Record) : { #less; #equal; #greater } = Nat.compare(a.key, b.key);

    Bench.V1(
      { name = "Allocations of the sorts"; description; rows; cols },
      func(r, c) {
        switch (r / shapes.size()) {
          case 0 for (a in mutable[r][c].values()) a.sortInPlace(byKey);
          case 1 for (a in inputs[r][c].values()) ignore a.sort(byKey);
          case _ for (a in inputs[r][c].values()) ignore a.values().sort(byKey)
        }
      }
    )
  }
}
