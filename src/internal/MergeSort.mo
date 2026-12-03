// The stable merge sort behind every function that sorts: sortInPlace sorts
// the first `size` elements of a mutable array in place, and sortArray an
// immutable array into a new one. From noScanSize + 1 elements on, they scan
// the run at the start first; the leaves of the merge sort are the unrolled
// insertion sorts in SortHelper.mo.

import Order "../Order";
import Prim "mo:⛔";
import InsertionSort "SortHelper";

module {
  let nat = Prim.nat32ToNat;

  // Up to this size the sorts do not scan for a run at the start. On a
  // random array the scan stops after 2 or 3 comparisons that the sort then
  // makes again, and on a small array that is a large share of the cost.
  let noScanSize : Nat32 = 16;

  // Whether a sorted run of `prefix` elements at the start of `size` is kept:
  // the rest is sorted and merged with it. A shorter run is sorted again
  // with everything else.
  func keepsPrefix(size : Nat32, prefix : Nat32) : Bool = prefix > 8 and prefix >= size / 8;

  // Sorts array[0, size) in place and leaves the rest of the array as it is.
  public func sortInPlace<T>(array : [var T], size : Nat32, compare : (T, T) -> Order.Order) {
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

    // Scan the run at the start. A non-decreasing one is kept as it is, and
    // a strictly decreasing one is reversed into a non-decreasing one
    // (strictly, so that no equal elements change order). An input that is
    // a single run is then sorted. On other input the scan usually stops
    // after a few comparisons.
    let last = size -% 1;
    // the first pair, compared to choose the direction, is in the run
    var k : Nat32 = 1;
    if (isLess(compare(array[1], array[0]))) {
      while (k < last and isLess(compare(array[nat(k +% 1)], array[nat(k)]))) k +%= 1;
      // a run that is not kept is sorted again with the rest: no reversal
      if (k == last or keepsPrefix(size, k +% 1)) {
        var i : Nat32 = 0;
        var j = k;
        while (i < j) {
          let t = array[nat(i)];
          array[nat(i)] := array[nat(j)];
          array[nat(j)] := t;
          i +%= 1;
          j -%= 1
        }
      };
      if (k == last) return
    } else {
      while (k < last and not isLess(compare(array[nat(k +% 1)], array[nat(k)]))) k +%= 1;
      if (k == last) return
    };
    sortAfterRun(array, size, compare, k +% 1)
  };

  // Sorts an immutable array into a new one. Up to noScanSize elements, it
  // is copied and sorted with no scan: there the scan costs more than it
  // saves. A larger array that is a single run needs no
  // mutable copy: a sorted one is returned as it is, which is safe because
  // it is immutable, and a strictly descending one is reversed by
  // Array_tabulate. Any other is copied and sorted by sortAfterRun, which
  // knows the run and does not scan it again. A descending run that is kept
  // (keepsPrefix) is reversed on the way; one that is not kept is copied as
  // it is, since the full sort sorts it again with the rest.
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
    if (descending and keepsPrefix(size, k +% 1)) {
      while (i <= k) {
        dest[nat(i)] := array[nat(k -% i)];
        i +%= 1
      }
    };
    while (i < size) {
      dest[nat(i)] := array[nat(i)];
      i +%= 1
    };
    sortAfterRun(dest, size, compare, k +% 1);
    Prim.Array_tabulate(nat(size), func i = dest[i])
  };

  // Sorts array[0, size), of more than noScanSize elements, whose first
  // `prefix` elements, not all of them, are a run. If keepsPrefix, the run is
  // in order; otherwise it may be strictly descending, and the full sort
  // sorts it again with the rest.
  func sortAfterRun<T>(array : [var T], size : Nat32, compare : (T, T) -> Order.Order, prefix : Nat32) {

    // A sorted prefix of at least an eighth of the array, typically a sorted
    // array after some additions: sort only the rest and merge the two. The
    // merge copies the shorter of the two into the buffer, so the buffer is
    // never larger than half the array, as for the full sort below.
    if (keepsPrefix(size, prefix)) {
      let rest = size -% prefix;
      // sorting the rest needs rest / 2, the merge the shorter run
      let buffer = Prim.Array_init(nat(if (prefix >= rest) rest else if (prefix > rest / 2) prefix else rest / 2), array[0]);
      if (rest <= 8) {
        InsertionSort.insertionSortSmall(array, array, compare, prefix, rest)
      } else {
        mergeSortRec(array, buffer, compare, prefix, size, true, 0 : Nat32)
      };
      if (prefix < rest) mergeHead(array, buffer, compare, prefix, size) else mergeTail(array, buffer, compare, prefix, size);
      return
    };

    let buffer = Prim.Array_init(nat(size / 2), array[0]);
    mergeSortRec(array, buffer, compare, 0 : Nat32, size, true, 0 : Nat32)
  };

  // A switch, not `order == #less`: comparing with the literal `#less`
  // allocates it every time.
  func isLess(order : Order.Order) : Bool = switch order {
    case (#less) true;
    case _ false
  };

  // Merges the sorted runs array[0, mid) and array[mid, to) in place, where
  // mid <= buffer.size(): moves the first run to the buffer and merges from
  // the front with merge1, which is stable.
  func mergeHead<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, mid : Nat32, to : Nat32) {
    // already in order
    if (not isLess(compare(array[nat(mid)], array[nat(mid -% 1)]))) return;
    var i : Nat32 = 0;
    while (i < mid) {
      buffer[nat(i)] := array[nat(i)];
      i +%= 1
    };
    merge1(array, buffer, compare, 0 : Nat32, mid, to)
  };

  // Merges the sorted runs array[0, mid) and array[mid, to) in place, where
  // to - mid <= buffer.size(): moves the second run to the buffer and merges
  // from the back. On ties the element of the second run goes last, so the
  // merge is stable.
  func mergeTail<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, mid : Nat32, to : Nat32) {
    let len = to -% mid;
    // already in order
    if (not isLess(compare(array[nat(mid)], array[nat(mid -% 1)]))) return;
    var j : Nat32 = 0;
    while (j < len) {
      buffer[nat(j)] := array[nat(mid +% j)];
      j +%= 1
    };
    var i = mid; // array[0, i) is not merged yet
    var pos = to;
    var iElem = array[nat(i -% 1)];
    var jElem = buffer[nat(j -% 1)];
    label L loop {
      pos -%= 1;
      switch (compare(jElem, iElem)) {
        case (#less) {
          array[nat(pos)] := iElem;
          i -%= 1;
          if (i == 0) {
            // the rest of the buffer goes to the front
            while (j > 0) {
              j -%= 1;
              array[nat(j)] := buffer[nat(j)]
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
