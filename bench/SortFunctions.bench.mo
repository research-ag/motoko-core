import Bench "mo:bench";

import Array "../src/Array";
import Iter "../src/Iter";
import List "../src/List";
import Nat "../src/Nat";
import Nat32 "../src/Nat32";
import Nat64 "../src/Nat64";
import Random "../src/Random";
import Runtime "../src/Runtime";
import VarArray "../src/VarArray";

module {
  public func init() : Bench.Bench {
    let bench = Bench.Bench();

    bench.name("Sort functions");
    bench.description("Every function that sorts, on the same random keys, and on 100,000 sorted keys. The elements are records `{ key : Nat; id : Nat }` with `func (a, b) = Nat.compare(a.key, b.key)`. `VarArray.sortInPlace` sorts in place; the others also copy, from an immutable array, an iterator or a List, and into a new array, iterator or List. `Iter.sort` includes iterating over the result. Each cell gets its own input, built before the measurement.");

    let rows = [
      "VarArray.sortInPlace",
      "VarArray.sort",
      "Array.sort",
      "Iter.sort",
      "List.sortInPlace",
      "List.sort"
    ];
    bench.rows(rows);
    bench.cols(["1_000", "100_000", "100_000 sorted"]);

    // The elements are records sorted by a field, as most callers sort:
    // moving one stores a pointer, and compare reads the field of each.
    type Record = { key : Nat; id : Nat };
    func byKey(a : Record, b : Record) : { #less; #equal; #greater } = Nat.compare(a.key, b.key);

    let rng = Random.seed(0x5f5f5f5f5f5f5f5f);
    let random = [1_000, 100_000].map(func n = Array.tabulate(n, func _ = Nat64.toNat32(rng.nat64() % (2 ** 32))));
    let keys = random.concat([Array.tabulate(100_000, func i = Nat32.fromIntWrap(i))]).map(func ks = ks.mapEntries(func(k, i) = { key = k.toNat(); id = i }));

    // inputs that a cell changes are built per cell
    let varArrays = keys.map(func k = k.toVarArray<Record>());
    let varArraysToCopy = keys.map(func k = k.toVarArray<Record>());
    let listsToSortInPlace = keys.map(func k = List.fromArray<Record>(k));
    let lists = keys.map(func k = List.fromArray<Record>(k));

    bench.runner(
      func(row, col) {
        let c = switch col {
          case "1_000" 0;
          case "100_000" 1;
          case "100_000 sorted" 2;
          case _ Runtime.unreachable()
        };
        switch row {
          case "VarArray.sortInPlace" varArrays[c].sortInPlace(byKey);
          case "VarArray.sort" ignore varArraysToCopy[c].sort(byKey);
          case "Array.sort" ignore keys[c].sort(byKey);
          case "Iter.sort" for (_ in keys[c].values().sort(byKey)) {};
          case "List.sortInPlace" listsToSortInPlace[c].sortInPlace(byKey);
          case "List.sort" ignore lists[c].sort(byKey);
          case _ Runtime.unreachable()
        }
      }
    );

    bench
  }
}
