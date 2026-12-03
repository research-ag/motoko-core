// lowerBound and upperBound in Array, VarArray and List, against a linear
// count: on a sorted array, lowerBound(x) is the number of elements less
// than x and upperBound(x) the number not greater than x.

import Array "../src/Array";
import List "../src/List";
import Nat "../src/Nat";
import Nat64 "../src/Nat64";
import Order "../src/Order";
import Runtime "../src/Runtime";
import VarArray "../src/VarArray";
import { test } "mo:test";

/// A deterministic linear congruential generator, so failures reproduce.
class Random(seed : Nat64) {
  var state = seed;
  public func below(bound : Nat) : Nat {
    state := state *% 6364136223846793005 +% 1442695040888963407;
    (state >> 33).toNat() % bound
  }
};

func count(keys : [Nat], counts : Nat -> Bool) : Nat {
  var n = 0;
  for (k in keys.values()) if (counts(k)) n += 1;
  n
};

/// Checks every module on `keys`, which must be sorted, for each of `probes`.
func check(keys : [Nat], probes : [Nat]) {
  let varKeys = keys.toVarArray<Nat>();
  let list = List.fromArray<Nat>(keys);
  for (x in probes.values()) {
    let lower = count(keys, func k = k < x);
    let upper = count(keys, func k = k <= x);
    let results = [
      ("Array", keys.lowerBound(Nat.compare, x), keys.upperBound(Nat.compare, x), keys.binarySearch(Nat.compare, x)),
      ("VarArray", varKeys.lowerBound(Nat.compare, x), varKeys.upperBound(Nat.compare, x), varKeys.binarySearch(Nat.compare, x)),
      ("List", list.lowerBound(Nat.compare, x), list.upperBound(Nat.compare, x), list.binarySearch(Nat.compare, x))
    ];
    for ((name, l, u, search) in results.values()) {
      let context = name # " " # debug_show keys # ", " # x.toText();
      if (l != lower) Runtime.trap(context # ": lowerBound " # l.toText() # " instead of " # lower.toText());
      if (u != upper) Runtime.trap(context # ": upperBound " # u.toText() # " instead of " # upper.toText());
      // binarySearch agrees: a found index lies in [lower, upper), and the
      // insertion index of a missing element is lowerBound
      let agrees = switch search {
        case (#found i) lower <= i and i < upper;
        case (#insertionIndex i) lower == upper and i == lower
      };
      if (not agrees) Runtime.trap(context # ": binarySearch " # debug_show search # " disagrees with [" # lower.toText() # ", " # upper.toText() # ")")
    }
  }
};

test(
  "every sorted array of up to 7 keys from 0 to 3, probed with 0 to 4",
  func() {
    // nondecreasing arrays: built from how many times each key occurs
    func go(prefix : [Nat], next : Nat, room : Nat) {
      check(prefix, [0, 1, 2, 3, 4]);
      if (room > 0) {
        for (k in Nat.range(next, 4)) go(prefix.concat([k]), k, room - 1 : Nat)
      }
    };
    go([], 0, 7)
  }
);

test(
  "sizes up to 300 and around the List block sizes, distinct keys, duplicates and all equal",
  func() {
    let random = Random(5);
    let sizes = Array.tabulate(301, func i = i).concat([511, 512, 513, 1023, 1024, 1025, 4095, 4096, 4097]);
    for (n in sizes.values()) {
      for (shape in Nat.range(0, 4)) {
        let keys = Array.tabulate(
          n,
          func i = switch shape {
            case 0 2 * i + 1; // distinct, odd
            case 1 2 * (i / 3) + 1; // each key three times
            case 2 2 * (i / 64) + 1; // long runs that cross List blocks
            case _ 5 // all equal
          }
        );
        let probes = Array.tabulate(12, func _ = random.below(2 * n + 3)).concat([0, 1, 5, 2 * n, 2 * n + 1, 2 * n + 2]);
        check(keys, probes)
      }
    }
  }
);

test(
  "a compare that orders by a key and ignores the rest finds the first and last of a run",
  func() {
    // (key, id) pairs sorted by key, ids ascending within a key
    let pairs = Array.tabulate(100, func i = (i / 10, i));
    func byKey(a : (Nat, Nat), b : (Nat, Nat)) : Order.Order = Nat.compare(a.0, b.0);
    for (key in Nat.range(0, 10)) {
      let l = pairs.lowerBound(byKey, (key, 0));
      let u = pairs.upperBound(byKey, (key, 0));
      if (pairs[l] != (key, 10 * key) or pairs[u - 1] != (key, 10 * key + 9)) {
        Runtime.trap("run of key " # key.toText() # ": [" # l.toText() # ", " # u.toText() # ")")
      }
    };
    let v = pairs.toVarArray<(Nat, Nat)>();
    let list = List.fromArray<(Nat, Nat)>(pairs);
    if (v.lowerBound(byKey, (3, 0)) != 30 or v.upperBound(byKey, (3, 0)) != 40) Runtime.trap("VarArray run of key 3");
    if (list.lowerBound(byKey, (3, 0)) != 30 or list.upperBound(byKey, (3, 0)) != 40) Runtime.trap("List run of key 3")
  }
);
