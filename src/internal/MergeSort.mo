// The stable merge sort behind every function that sorts: sortInPlace sorts
// a mutable array in place. Above noScanSize elements it is a natural merge
// sort, as Timsort and powersort are: it finds the sorted runs in the array,
// sorts the gaps between them in blocks, and merges the runs in powersort
// order. The leaves of the merge sort are the unrolled insertion sorts in
// SortHelper.mo.

import Order "../Order";
import Prim "mo:⛔";
import InsertionSort "SortHelper";

module {
  let nat = Prim.nat32ToNat;

  // Up to this size the sorts do not scan for a run at the start. On a
  // random array the scan stops after 2 or 3 comparisons that the sort then
  // makes again, and on a small array that is a large share of the cost.
  let noScanSize : Nat32 = 16;

  public func sortInPlace<T>(array : [var T], compare : (T, T) -> Order.Order) {
    let size = Prim.natToNat32(array.size());
    if (size <= 1) return;
    if (size <= 8) {
      InsertionSort.insertionSortSmall(array, array, compare, 0 : Nat32, size);
      return
    };
    if (size <= noScanSize) {
      let buffer = Prim.Array_init(nat(size / 2), array[0]);
      mergeSortRec(array, buffer, compare, 0 : Nat32, size, true, 0 : Nat32);
      return
    };

    naturalSort(array, compare, 0 : Nat32)
  };

  // Sorts an immutable array into a new one. Up to noScanSize elements, it
  // is copied and sorted with no scan: there the scan costs more than it
  // saves. A larger array that is a single run needs no
  // mutable copy: a sorted one is returned as it is, which is safe because
  // it is immutable, and a strictly descending one is reversed by
  // Array_tabulate. Any other is copied, with a descending run at the start
  // reversed on the way, and sorted by naturalSort, which knows the run and
  // does not scan it again.
  public func sortArray<T>(array : [T], compare : (T, T) -> Order.Order) : [T] {
    let size = Prim.natToNat32(array.size());
    if (size <= 1) return array;
    if (size <= noScanSize) {
      let dest = Prim.Array_init(nat(size), array[0]);
      var i : Nat32 = 0;
      while (i < size) {
        dest[nat(i)] := array[nat(i)];
        i +%= 1
      };
      if (size <= 8) {
        InsertionSort.insertionSortSmall(dest, dest, compare, 0 : Nat32, size)
      } else {
        let buffer = Prim.Array_init(nat(size / 2), array[0]);
        mergeSortRec(dest, buffer, compare, 0 : Nat32, size, true, 0 : Nat32)
      };
      return Prim.Array_tabulate(nat(size), func i = dest[i])
    };
    let last = size -% 1;
    var k : Nat32 = 0;
    let descending = isLess(compare(array[1], array[0]));
    if (descending) {
      while (k < last and isLess(compare(array[nat(k +% 1)], array[nat(k)]))) k +%= 1;
      if (k == last) return Prim.Array_tabulate(nat(size), func i = array[nat(last) - i])
    } else {
      while (k < last and not isLess(compare(array[nat(k +% 1)], array[nat(k)]))) k +%= 1;
      if (k == last) return array
    };
    let dest = Prim.Array_init(nat(size), array[0]);
    var i : Nat32 = 0;
    if (descending) {
      while (i <= k) {
        dest[nat(i)] := array[nat(k -% i)];
        i +%= 1
      }
    };
    while (i < size) {
      dest[nat(i)] := array[nat(i)];
      i +%= 1
    };
    naturalSort(dest, compare, k +% 1);
    Prim.Array_tabulate(nat(size), func i = dest[i])
  };

  // The natural merge sort of an array of more than noScanSize elements.
  // `firstRun` is the length of a non-decreasing run known at the start, or
  // 0. A run is non-decreasing, or strictly decreasing and then reversed
  // (strictly, so that no equal elements change order). Only runs of at
  // least `longRun` elements are kept: merging a shorter one into the rest
  // costs more than sorting it along. The stretches between the kept runs
  // are sorted whole by the top-down merge sort below, which writes each
  // element once per level, so random input costs what the merge sort
  // alone does. The sorted pieces wait on a stack, ordered by their
  // powersort power, which merges them in a near-optimal order (Munro and
  // Wild, 2018).
  func naturalSort<T>(array : [var T], compare : (T, T) -> Order.Order, firstRun : Nat32) {
    let size = Prim.natToNat32(array.size());

    // the scan for runs steps by minRun, between 32 and 64
    var minRun = size;
    var odd : Nat32 = 0;
    while (minRun >= 64) {
      odd |= minRun & 1;
      minRun >>= 1
    };
    minRun +%= odd;
    let longRun = if (size / 8 > minRun) size / 8 else minRun;

    // the run at the start, checked before anything is allocated
    let first = if (firstRun > 0) firstRun else runLength(array, compare, 0 : Nat32, size, longRun);
    if (first == size) return;
    if (first < longRun and longRun >= size) {
      // below 64 elements only a run of the whole array is kept
      mergeSortRec(array, Prim.Array_init(nat(size / 2), array[0]), compare, 0 : Nat32, size, true, 0 : Nat32);
      return
    };

    // First pass: the runs to keep, at most 8 since each has at least an
    // eighth of the array. A run that is too short is looked past: the
    // next run is looked for minRun further on.
    let runStarts = Prim.Array_init<Nat32>(8, 0);
    let runLengths = Prim.Array_init<Nat32>(8, 0);
    var runs = 0;
    var start : Nat32 = 0;
    var len = first; // already reversed if it is long enough to keep
    loop {
      if (len >= longRun and runs < 8) {
        runStarts[runs] := start;
        runLengths[runs] := len;
        runs += 1;
        start +%= len
      } else {
        start +%= if (len > minRun) len else minRun
      };
      if (start >= size) break;
      len := runLength(array, compare, start, size, longRun)
    };

    // The pieces are the runs and the stretches between them, which are
    // sorted whole by the top-down merge sort: it writes each element once
    // per level, so random input costs what the merge sort alone does.
    // Sorting a stretch takes half its length of buffer, and a merge the
    // shorter side, which never exceeds size - (the longest piece). So the
    // buffer is allocated once.
    var longest : Nat32 = 0;
    var gapNeed : Nat32 = 0;
    var gapStart : Nat32 = 0;
    var r = 0;
    while (r <= runs) {
      let gapEnd = if (r < runs) runStarts[r] else size;
      let gap = gapEnd -% gapStart;
      if (gap > longest) longest := gap;
      if (gap / 2 > gapNeed) gapNeed := gap / 2;
      if (r < runs) {
        if (runLengths[r] > longest) longest := runLengths[r];
        gapStart := gapEnd +% runLengths[r]
      };
      r += 1
    };
    let mergeNeed = if (size -% longest < size / 2) size -% longest else size / 2;
    let buffer = Prim.Array_init(nat(if (gapNeed > mergeNeed) gapNeed else mergeNeed), array[0]);

    // Second pass: sort the stretches and merge the pieces in powersort
    // order. The pieces wait on a stack whose powers grow upwards.
    let starts = Prim.Array_init<Nat32>(17, 0);
    let lengths = Prim.Array_init<Nat32>(17, 0);
    let powers = Prim.Array_init<Nat32>(17, 0);
    var count = 0;
    func merge() {
      let mid = starts[count - 1];
      mergeRuns(array, buffer, compare, starts[count - 2], mid, mid +% lengths[count - 1]);
      lengths[count - 2] +%= lengths[count - 1];
      count -= 1
    };
    func push(from : Nat32, to : Nat32) {
      let len = to -% from;
      if (len == 0) return;
      if (count > 0) {
        let power = powerOf(starts[count - 1], lengths[count - 1], len, size);
        while (count > 1 and powers[count - 2] > power) merge();
        powers[count - 1] := power
      };
      starts[count] := from;
      lengths[count] := len;
      count += 1
    };
    gapStart := 0;
    r := 0;
    while (r <= runs) {
      let gapEnd = if (r < runs) runStarts[r] else size;
      let gap = gapEnd -% gapStart;
      if (gap > 8) {
        mergeSortRec(array, buffer, compare, gapStart, gapEnd, true, 0 : Nat32)
      } else if (gap > 1) {
        InsertionSort.insertionSortSmall(array, array, compare, gapStart, gap)
      };
      push(gapStart, gapEnd);
      if (r < runs) {
        gapStart := gapEnd +% runLengths[r];
        push(gapEnd, gapStart)
      };
      r += 1
    };
    while (count > 1) merge()
  };

  // The length of the run at `start`: non-decreasing, or strictly
  // decreasing. A strictly decreasing run of at least `keep` elements is
  // reversed.
  func runLength<T>(array : [var T], compare : (T, T) -> Order.Order, start : Nat32, size : Nat32, keep : Nat32) : Nat32 {
    let last = size -% 1;
    if (start == last) return 1;
    var k = start +% 1;
    if (isLess(compare(array[nat(k)], array[nat(start)]))) {
      while (k < last and isLess(compare(array[nat(k +% 1)], array[nat(k)]))) k +%= 1;
      if (k +% 1 -% start >= keep) reverse(array, start, k)
    } else {
      while (k < last and not isLess(compare(array[nat(k +% 1)], array[nat(k)]))) k +%= 1
    };
    k +% 1 -% start
  };

  func reverse<T>(array : [var T], from : Nat32, last : Nat32) {
    var i = from;
    var j = last;
    while (i < j) {
      let t = array[nat(i)];
      array[nat(i)] := array[nat(j)];
      array[nat(j)] := t;
      i +%= 1;
      j -%= 1
    }
  };

  // The powersort power of the boundary between the runs [s1, s1 + n1) and
  // [s1 + n1, s1 + n1 + n2) of an array of `size` elements: the depth at
  // which the boundary falls in a balanced merge tree over the array.
  func powerOf(s1 : Nat32, n1 : Nat32, n2 : Nat32, size : Nat32) : Nat32 {
    let n = Prim.nat32ToNat64(size);
    // twice the midpoints of the two runs
    var a = 2 *% Prim.nat32ToNat64(s1) +% Prim.nat32ToNat64(n1);
    var b = a +% Prim.nat32ToNat64(n1) +% Prim.nat32ToNat64(n2);
    var power : Nat32 = 0;
    loop {
      power +%= 1;
      if (a >= n) {
        a -%= n;
        b -%= n
      } else if (b >= n) {
        return power
      };
      a <<= 1;
      b <<= 1
    }
  };

  // A switch, not `order == #less`: comparing with the literal `#less`
  // allocates it every time.
  func isLess(order : Order.Order) : Bool = switch order {
    case (#less) true;
    case _ false
  };

  // Merges the sorted runs array[from, mid) and array[mid, to) in place.
  // The shorter run moves to the buffer: the first one is merged from the
  // front by merge1, the second one from the back. On ties the element of
  // the first run goes first, so the merge is stable.
  func mergeRuns<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, from : Nat32, mid : Nat32, to : Nat32) {
    // already in order
    if (not isLess(compare(array[nat(mid)], array[nat(mid -% 1)]))) return;
    if (mid -% from <= to -% mid) {
      var i : Nat32 = 0;
      while (i < mid -% from) {
        buffer[nat(i)] := array[nat(from +% i)];
        i +%= 1
      };
      merge1(array, buffer, compare, from, mid, to);
      return
    };
    var j : Nat32 = 0;
    while (j < to -% mid) {
      buffer[nat(j)] := array[nat(mid +% j)];
      j +%= 1
    };
    var i = mid; // array[from, i) is not merged yet
    var pos = to;
    var iElem = array[nat(i -% 1)];
    var jElem = buffer[nat(j -% 1)];
    label L loop {
      pos -%= 1;
      switch (compare(jElem, iElem)) {
        case (#less) {
          array[nat(pos)] := iElem;
          i -%= 1;
          if (i == from) {
            // the rest of the buffer goes to the front
            while (j > 0) {
              j -%= 1;
              array[nat(from +% j)] := buffer[nat(j)]
            };
            break L
          };
          iElem := array[nat(i -% 1)]
        };
        case (_) {
          array[nat(pos)] := jElem;
          j -%= 1;
          if (j == 0) break L;
          jElem := buffer[nat(j -% 1)]
        }
      }
    }
  };

  // input data is always in array
  // even: write output data to array in place
  // odd: write output data to buffer at offset
  // offset is only used when odd
  func mergeSortRec<T>(
    array : [var T],
    buffer : [var T],
    compare : (T, T) -> Order.Order,
    from : Nat32,
    to : Nat32,
    even : Bool,
    offset : Nat32
  ) {
    debug assert from < to;
    let size = to -% from;
    debug assert size >= 4;

    if (size <= 8) {
      if (even) {
        InsertionSort.insertionSortSmall(array, array, compare, from, size); // sorts array in place
      } else {
        InsertionSort.insertionSortSmallMove(array, buffer, compare, from, size, offset); // sorts to buffer at offset
      };
      return
    };

    let len1 = size / 2;
    let mid = from +% len1;
    if (even) {
      // merge to array in place
      mergeSortRec(array, buffer, compare, mid, to, true, 0 : Nat32); // sort upper half to array in place
      mergeSortRec(array, buffer, compare, from, mid, false, 0 : Nat32); // sort lower half to beginning of buffer
      merge1(array, buffer, compare, from, mid, to); // merge to array in place
    } else {
      // merge to buffer at offset
      mergeSortRec(array, buffer, compare, from, mid, true, 0 : Nat32); // lower half to array in place
      mergeSortRec(array, buffer, compare, mid, to, false, offset +% len1); // sort upper half to buffer starting shifted offset
      merge2(array, buffer, compare, from, mid, size, offset); // merge to buffer at offset
    }
  };

  func merge1<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, from : Nat32, mid : Nat32, to : Nat32) {
    debug assert from < mid;
    debug assert mid < to;
    let len = mid -% from;
    var pos = from;
    var i = 0 : Nat32;
    var j = mid;

    var iElem = buffer[nat(i)];
    var jElem = array[nat(j)];

    label L loop {
      switch (compare(jElem, iElem)) {
        case (#less) {
          array[nat(pos)] := jElem;
          j +%= 1;
          pos +%= 1;
          if (j == to) {
            while (i < len) {
              array[nat(pos)] := buffer[nat(i)];
              i +%= 1;
              pos +%= 1
            };
            break L
          };
          jElem := array[nat(j)]
        };
        case (_) {
          array[nat(pos)] := iElem;
          i +%= 1;
          pos +%= 1;
          if (i == len) break L;
          iElem := buffer[nat(i)]
        }
      }
    }
  };

  func merge2<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, from : Nat32, mid : Nat32, size : Nat32, offset : Nat32) {
    debug assert from < mid;
    debug assert mid < from +% size;
    let len = mid -% from;
    var pos = offset;
    var i = from;
    var j = offset +% len;
    let j_max = offset +% size;

    var iElem = array[nat(i)];
    var jElem = buffer[nat(j)];

    label L loop {
      switch (compare(jElem, iElem)) {
        case (#less) {
          buffer[nat(pos)] := jElem;
          j +%= 1;
          pos +%= 1;
          if (j == j_max) {
            while (i < mid) {
              buffer[nat(pos)] := array[nat(i)];
              i +%= 1;
              pos +%= 1
            };
            break L
          };
          jElem := buffer[nat(j)]
        };
        case (_) {
          buffer[nat(pos)] := iElem;
          i +%= 1;
          pos +%= 1;
          if (i == mid) break L;
          iElem := array[nat(i)]
        }
      }
    }
  };
}
