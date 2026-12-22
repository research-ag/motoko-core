// The original sort on the cases of src/trace.rs, printing the same lines.
// scripts/compare.sh replaces PART and runs both. Keep the generators in the
// two files the same.
import MergeSort "../../../src/internal/MergeSort";
import Order "../../../src/Order";
import Prim "mo:⛔";

type Elem = (Nat32, Nat32);
let nat = Prim.nat32ToNat;
let part : Nat32 = PART;

class Rng(seed : Nat32) {
  var x = seed;
  public func next() : Nat32 {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    x;
  };
  public func below(n : Nat32) : Nat32 = next() % n;
};

func seedOf(a : Nat32, b : Nat32, c : Nat32) : Nat32 = ((a *% 2654435761) ^ (b *% 40503) ^ (c *% 69069)) | 1;

func longRun(n : Nat32) : Nat32 {
  if (n < 36) 9 else if (n < 64) n / 4 else if (n < 256) 32 else if (n < 8192) n / 8 else n / (32 - Prim.clzNat32(n));
};

func keys(pattern : Nat32, n : Nat32, seed : Nat32) : [var Nat32] {
  let r = Rng(seedOf(pattern, n, seed));
  let k = Prim.Array_init<Nat32>(nat(n), 0);
  if (pattern <= 7) {
    var i : Nat32 = 0;
    while (i < n) {
      k[nat(i)] := switch pattern {
        case 0 r.below(1000000);
        case 1 r.below(4);
        case 2 i;
        case 3 (n - i);
        case 4 ((n - i) / 3);
        case 5 7;
        case 6 (if (i + 1 + seed * 3 < n) i / 2 else r.below(n));
        case _ (if (i < n / 3 or i > n - n / 4) i else r.below(n));
      };
      i += 1;
    };
    return k;
  };
  let long = longRun(n);
  var i : Nat32 = 0;
  var v : Nat32 = r.below(100) + 1000000;
  while (i < n) {
    let len : Nat32 = switch pattern {
      case 8 (1 + r.below(n / 2 + 1));
      case 9 (long / 2 + r.below(long + 4));
      case 10 (long + r.below(2 * long));
      case _ (1 + r.below(long * 2));
    };
    let shape = r.below(5);
    let step : Nat32 = if (pattern == 11) 5 else 2;
    var j : Nat32 = 0;
    while (j < len and i < n) {
      if (j > 0 or r.below(3) == 0) {
        switch shape {
          case 0 v += 1;
          case 1 v -= 1;
          case 2 if (r.below(step) == 0) v += 1;
          case 3 if (r.below(step) == 0) v -= 1;
          case _ v := 1000000 + r.below(50);
        };
      };
      k[nat(i)] := v;
      i += 1;
      j += 1;
    };
  };
  k;
};

func order(x : Nat32) : Order.Order = switch x { case 0 #less; case 1 #equal; case _ #greater };

func run(name : Text, ks : [var Nat32], extra : Nat32, mode : Nat32, seed : Nat32) {
  let n = Prim.natToNat32(ks.size());
  let a = Prim.Array_init<Elem>(nat(n + extra), (0, 0));
  var i : Nat32 = 0;
  while (i < n) { a[nat(i)] := (ks[nat(i)], i); i += 1 };
  i := 0;
  while (i < extra) { a[nat(n + i)] := (i, n + i); i += 1 };

  let rng = Rng(seedOf(mode, n, seed));
  var calls : Nat32 = 0;
  var h1 : Nat32 = 1;
  var h2 : Nat32 = 1;
  var left : Nat32 = 0;
  var answer : Nat32 = 0;
  func compare(x : Elem, y : Elem) : Order.Order {
    calls += 1;
    h1 := (h1 ^ x.1) *% 16777619;
    h1 := (h1 ^ y.1) *% 16777619;
    h2 := (h2 *% 1664525 +% ((x.1 *% 65537) ^ y.1)) <<> 7;
    switch mode {
      case 0 (if (x.0 < y.0) #less else if (x.0 == y.0) #equal else #greater);
      case 1 order(rng.below(3));
      case 2 {
        if (left == 0) { left := 1 + rng.below(60); answer := rng.below(3) };
        left -= 1;
        order(answer);
      };
      case _ order((x.0 % 3 + 4 - y.0 % 3) % 3);
    };
  };
  MergeSort.sortInPlace<Elem>(a, n, compare);

  var r1 : Nat32 = 1;
  var r2 : Nat32 = 1;
  for (x in a.values()) {
    r1 := (r1 ^ x.1) *% 16777619;
    r2 := (r2 *% 1664525 +% ((x.1 *% 65537) ^ x.0)) <<> 7;
  };
  let t = Prim.nat32ToNat;
  Prim.debugPrint(name # " calls=" # debug_show (t(calls)) # " " # debug_show (t(h1)) # " " # debug_show (t(h2)) # " result=" # debug_show (t(r1)) # " " # debug_show (t(r2)));
};

func small(n : Nat32, base : Nat32) {
  let total = base ** n;
  var code : Nat32 = 0;
  while (code < total) {
    var c = code;
    let k = Prim.Array_init<Nat32>(nat(n), 0);
    var i : Nat32 = 0;
    while (i < n) { k[nat(i)] := c % base; c /= base; i += 1 };
    run("small " # debug_show (nat(n)) # " " # debug_show (nat(base)) # " " # debug_show (nat(code)), k, 0, 0, 0);
    code += 1;
  };
};

func patterns(from : Nat32, to : Nat32, step : Nat32, seeds : Nat32) {
  var n = from;
  while (n < to) {
    var pattern : Nat32 = 0;
    while (pattern < 12) {
      var seed : Nat32 = 0;
      while (seed < seeds) {
        var mode : Nat32 = 0;
        while (mode < 4) {
          if (mode == 0 or mode == 3 or pattern < 2) {
            run("p" # debug_show (nat(pattern)) # " n=" # debug_show (nat(n)) # " seed=" # debug_show (nat(seed)) # " mode=" # debug_show (nat(mode)), keys(pattern, n, seed), n % 3, mode, seed);
          };
          mode += 1;
        };
        seed += 1;
      };
      pattern += 1;
    };
    n += step;
  };
};

switch part {
  case 0 {
    var n : Nat32 = 0;
    while (n < 7) { small(n, if (n == 0) 1 else n); n += 1 };
    while (n < 10) { small(n, 3); n += 1 };
  };
  case 1 patterns(7, 40, 1, 60);
  case 2 patterns(40, 72, 1, 60);
  case 3 patterns(72, 300, 1, 12);
  case 4 patterns(500, 2100, 97, 40);
  case 5 patterns(8180, 8200, 3, 12);
  case 6 patterns(8190, 8194, 1, 20);
  case _ patterns(16380, 16390, 4, 12);
};
