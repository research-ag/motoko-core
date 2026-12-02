import Bench "mo:bench";

import Array "../src/Array";
import Nat32 "../src/Nat32";
import Nat64 "../src/Nat64";
import Random "../src/Random";
import Runtime "../src/Runtime";
import Text "../src/Text";
import VarArray "../src/VarArray";

module {
  public func init() : Bench.Bench {
    let bench = Bench.Bench();

    bench.name("VarArray.sortInPlace by input");
    bench.description("`VarArray.sortInPlace` with `Nat32.compare` on inputs of different shapes: random keys, already sorted, sorted with 10 random keys appended (a sorted array after a few additions), reversed, 8 distinct keys, and all keys equal. Each cell sorts its own array, built before the measurement.");

    let rows = [
      "random",
      "sorted",
      "sorted + 10 appended",
      "reversed",
      "8 distinct keys",
      "all equal"
    ];
    let sizes = [1_000, 100_000];
    bench.rows(rows);
    bench.cols(["1_000", "100_000"]);

    let rng = Random.seed(0x5f5f5f5f5f5f5f5f);
    func random(bound : Nat64) : Nat32 = Nat64.toNat32(rng.nat64() % bound);

    func input(row : Nat, n : Nat) : [var Nat32] {
      let size32 = Nat32.fromIntWrap(n);
      switch row {
        case 0 VarArray.tabulate(n, func _ = random(2 ** 32));
        case 1 VarArray.tabulate(n, func i = Nat32.fromIntWrap(i));
        case 2 VarArray.tabulate(n, func i = if (i + 10 < n) Nat32.fromIntWrap(i) else random(size32.toNat64()));
        case 3 VarArray.tabulate(n, func i = size32 -% Nat32.fromIntWrap(i));
        case 4 VarArray.tabulate(n, func _ = random(8));
        case _ VarArray.repeat<Nat32>(7, n)
      }
    };

    // one array per cell, sorted in place by that cell only
    let inputs = Array.tabulate(rows.size(), func row = sizes.map(func n = input(row, n)));

    bench.runner(
      func(row, col) {
        let ?r = rows.indexOf(row) else Runtime.unreachable();
        let c = switch col {
          case "1_000" 0;
          case "100_000" 1;
          case _ Runtime.unreachable()
        };
        inputs[r][c].sortInPlace(Nat32.compare)
      }
    );

    bench
  }
}
