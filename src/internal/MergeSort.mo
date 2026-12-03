// The stable merge sort behind every function that sorts: sortInPlace sorts
// a mutable array in place. Above noScanSize elements it is a natural merge
// sort, as Timsort and powersort are: it finds the long sorted runs in the
// array, sorts the stretches between them, and merges the pieces. The
// leaves of the merge sort are the unrolled insertion sorts in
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
    // the first pair, compared to choose the direction, is in the run
    var k : Nat32 = 1;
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
  // least `longRun` elements, an eighth of the array and at least 32, are
  // kept: merging a shorter one into the rest costs more than sorting it
  // along. Below 64 elements only the run at the start is kept, if it has
  // at least 9 elements: the rest is sorted and merged with it. The
  // stretches between the kept runs
  // are sorted whole by the top-down merge sort below, which writes each
  // element once per level, so random input costs what the merge sort
  // alone does. Then the sorted pieces are merged in pairs.
  func naturalSort<T>(array : [var T], compare : (T, T) -> Order.Order, firstRun : Nat32) {
    let size = Prim.natToNat32(array.size());
    let longRun : Nat32 = if (size < 64) 9 else if (size / 8 > 32) size / 8 else 32;

    // the run at the start, checked before anything is allocated
    var len = if (firstRun > 0) firstRun else runLength(array, compare, 0 : Nat32, size, longRun);
    if (len == size) return;
    if (size < 64) {
      if (len < longRun) {
        mergeSortRec(array, Prim.Array_init(nat(size / 2), array[0]), compare, 0 : Nat32, size, true, 0 : Nat32);
        return
      };
      // below 64 elements only the run at the start is kept: sort the rest
      // and merge the two
      let rest = size -% len;
      let buffer = Prim.Array_init(nat(if (len >= rest) rest else if (len > rest / 2) len else rest / 2), array[0]);
      if (rest > 8) {
        mergeSortRec(array, buffer, compare, len, size, true, 0 : Nat32)
      } else if (rest > 1) {
        InsertionSort.insertionSortSmall(array, array, compare, len, rest)
      };
      mergeRuns(array, buffer, compare, 0 : Nat32, len, size);
      return
    };

    // First pass: split the array into kept runs and the stretches between
    // them, at most 8 runs and 9 stretches. After a run that is too short,
    // the next one is looked for longRun / 2 elements further on, which
    // still finds every run of at least 1.5 * longRun.
    let starts = Prim.Array_init<Nat32>(17, 0);
    let lengths = Prim.Array_init<Nat32>(17, 0);
    let unsorted = Prim.Array_init(17, false);
    var count = 0;
    var longest : Nat32 = 0; // the longest piece
    var stretchNeed : Nat32 = 0; // half the longest stretch
    func add(from : Nat32, to : Nat32, isStretch : Bool) {
      let n = to -% from;
      if (n == 0) return;
      starts[count] := from;
      lengths[count] := n;
      unsorted[count] := isStretch;
      count += 1;
      if (n > longest) longest := n;
      if (isStretch and n / 2 > stretchNeed) stretchNeed := n / 2
    };
    var stretch : Nat32 = 0; // the stretch [stretch, start) is not added yet
    var start : Nat32 = 0;
    loop {
      if (len >= longRun and count < 16) {
        add(stretch, start, true);
        add(start, start +% len, false);
        start +%= len;
        stretch := start
      } else {
        start +%= if (len > longRun / 2) len else longRun / 2
      };
      if (start >= size) break;
      len := runLength(array, compare, start, size, longRun)
    };
    add(stretch, size, true);

    // The stretches are sorted whole by the top-down merge sort: it writes
    // each element once per level, so random input costs what the merge
    // sort alone does. A merge needs the shorter side, which never exceeds
    // min(size / 2, size - the longest piece), so the buffer is allocated
    // once.
    let mergeNeed = if (size -% longest < size / 2) size -% longest else size / 2;
    let buffer = Prim.Array_init(nat(if (stretchNeed > mergeNeed) stretchNeed else mergeNeed), array[0]);
    var i = 0;
    while (i < count) {
      if (unsorted[i]) {
        let from = starts[i];
        if (lengths[i] > 8) {
          mergeSortRec(array, buffer, compare, from, from +% lengths[i], true, 0 : Nat32)
        } else if (lengths[i] > 1) {
          InsertionSort.insertionSortSmall(array, array, compare, from, lengths[i])
        }
      };
      i += 1
    };

    // Second pass: merge neighbouring pieces in pairs, round by round,
    // until one is left; with at most 17 pieces that is close enough to an
    // optimal merge order.
    while (count > 1) {
      i := 0;
      var j = 0;
      while (i < count) {
        starts[j] := starts[i];
        lengths[j] := lengths[i];
        if (i + 1 < count) {
          let mid = starts[i + 1];
          mergeRuns(array, buffer, compare, starts[i], mid, mid +% lengths[i + 1]);
          lengths[j] +%= lengths[i + 1]
        };
        i += 2;
        j += 1
      };
      count := j
    }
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
