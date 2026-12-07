// The sort behind every sorting function of the library. VarArray.sortInPlace
// and Iter.sort call sortInPlace, and Array.sort calls sortArray;
// VarArray.sort, List.sort and List.sortInPlace go through
// VarArray.sortInPlace.
//
// The sort is stable: elements that compare as equal keep their order. It
// makes O(n log n) comparisons on any input, and n - 1 on a sorted array of
// more than 16 elements.
//
// It is a merge sort. A merge sort splits the array in two halves, sorts
// each half the same way, and then merges the two sorted halves into one:
// it compares the first elements of the two halves, takes the smaller one,
// and repeats. A merge needs room outside the array: the elements of one
// half move to a buffer first. The buffer holds at most half the array, and
// it is the only memory sortInPlace allocates that grows with the array;
// from 64 elements on, when naturalSort finds a long run, it also
// allocates three arrays of 17 slots that record the runs. sortArray also
// allocates a mutable copy and the result.
//
// What runs depends on the size n of the array:
//
// - n <= 8: an insertion sort, unrolled by hand for every length, in
//   InsertionSort.mo. An insertion sort takes the elements one by one and
//   moves each one back past the larger elements before it.
// - 8 < n <= noScanSize (16): the merge sort alone, mergeSortInPlace. It
//   splits the array down to pieces of 4 to 8 elements, sorts those by
//   insertion sort, and merges them back up.
// - n > noScanSize: naturalSort. Real inputs are often partly in order: a
//   sorted array with a few elements appended, two sorted arrays put one
//   after the other, an array sorted the other way round. naturalSort first
//   looks for runs, stretches of the array that are already in order or in
//   strictly reverse order; it reverses the long reverse ones in place. It
//   keeps the long runs as they are, sorts the stretches between them with
//   mergeSortInPlace, and then merges the sorted pieces with mergeRuns. A
//   sorted array costs n - 1 comparisons and no writes, and a random one
//   costs what mergeSortInPlace alone costs, plus the few comparisons spent
//   looking for runs. Timsort, the sort of Python and Java, uses the order
//   already present in the same way; this version is simpler and only keeps
//   long runs, of at least an eighth of the array, where it finds them.
//
// sortArray sorts an immutable array into a new one, the same way, and
// returns an array that is already sorted as it is, without copying it.

import Order "../Order";
import Prim "mo:⛔";
import InsertionSort "InsertionSort";

module {
  let nat = Prim.nat32ToNat;

  // Up to this size the sorts do not look for runs. On a random array the
  // look stops after 2 or 3 comparisons that the sort then makes again, and
  // on a small array that is a large share of the cost.
  let noScanSize : Nat32 = 16;

  // Whether `compare` returned #less. It is a switch rather than
  // `order == #less`, because `==` on a variant calls the compiler's generic
  // equality, which costs more than checking the tag. The compiler does not
  // inline it, so the loops that compare once per element switch directly.
  func isLess(order : Order.Order) : Bool = switch order {
    case (#less) true;
    case _ false
  };

  // Sorts array[0, size) in place and leaves the rest of the array as it is:
  // insertion sort up to 8 elements, the merge sort alone up to noScanSize,
  // naturalSort above. Iter.sort passes the number of elements it collected
  // into an array that can be larger.
  public func sortInPlace<T>(array : [var T], size : Nat32, compare : (T, T) -> Order.Order) {
    if (size <= 1) return;
    if (size <= 8) {
      InsertionSort.insertionSortSmall(array, array, compare, 0 : Nat32, size);
      return
    };
    if (size <= noScanSize) {
      let buffer = Prim.Array_init(nat(size / 2), array[0]);
      mergeSortInPlace(array, buffer, compare, 0 : Nat32, size);
      return
    };

    naturalSort(array, size, compare, 0 : Nat32)
  };

  // Sorts an immutable array into a new one. Up to noScanSize elements, it
  // is copied into a mutable array and sorted as sortInPlace sorts it, with
  // no look for runs. A larger array is first checked for a run at the
  // start. If that run is the whole array, no mutable copy is needed: a
  // sorted array is returned as it is, which is safe because it is
  // immutable, and a strictly descending one is returned reversed. Any other
  // array is copied, with a descending run at the start reversed on the
  // way, and sorted by naturalSort, which is told the length of the run so
  // that it does not look at it again. The sorted copy is turned into an
  // immutable array at the end.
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
        mergeSortInPlace(dest, buffer, compare, 0 : Nat32, size)
      };
      return Prim.Array_tabulate(nat(size), func i = dest[i])
    };
    let last = size -% 1;
    // the first pair, compared to choose the direction, is in the run
    var k : Nat32 = 1;
    // array[k], kept so that each step reads one element (see runLength)
    var prev = array[1];
    let descending = isLess(compare(prev, array[0]));
    if (descending) {
      label scan while (k < last) {
        let next = array[nat(k +% 1)];
        switch (compare(next, prev)) {
          case (#less) { k +%= 1; prev := next };
          case _ break scan
        }
      };
      if (k == last) return Prim.Array_tabulate(nat(size), func i = array[nat(last) - i])
    } else {
      label scan while (k < last) {
        let next = array[nat(k +% 1)];
        switch (compare(next, prev)) {
          case (#less) break scan;
          case _ { k +%= 1; prev := next }
        }
      };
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
    naturalSort(dest, size, compare, k +% 1);
    Prim.Array_tabulate(nat(size), func i = dest[i])
  };

  // Sorts array[0, size), of more than noScanSize elements, in place, using
  // the runs already in it. `firstRun` is the length of a non-decreasing run
  // known to be at the start, or 0 if none is known.
  //
  // A run is a stretch of the array that is non-decreasing, or strictly
  // decreasing; a long decreasing run is reversed in place. It must be
  // strictly decreasing, because reversing a run with equal elements would
  // change their order and the sort would not be stable.
  //
  // Only long runs are kept: at least `longRun` elements, which is an eighth
  // of the array but at least 32. Merging a short run with the rest costs
  // more than sorting it along with its neighbours. A run is kept from where
  // findPieces finds it, so the start of a run that the look for runs jumps
  // into is sorted with the stretch before it. Below 64 elements only the
  // run at the start is kept, if it has at least 9 elements; the rest of the
  // array is then sorted and merged with it.
  //
  // From 64 elements on, the sort works in three steps:
  // 1. findPieces splits the array into kept runs and the stretches between
  //    them. At most 8 runs fit, because 9 runs of longRun elements are
  //    longer than the array, so there are at most 17 pieces.
  // 2. sortStretches sorts every stretch with mergeSortInPlace (insertion
  //    sort if it has at most 8 elements). On a random array there is no
  //    long run, and the single stretch is the whole array.
  // 3. mergePieces merges neighbouring pieces in pairs, round after round,
  //    until one sorted piece is left.
  func naturalSort<T>(array : [var T], size : Nat32, compare : (T, T) -> Order.Order, firstRun : Nat32) {
    let longRun : Nat32 = if (size < 64) 9 else if (size / 8 > 32) size / 8 else 32;

    // the run at the start, checked before anything is allocated
    let len = if (firstRun > 0) firstRun else runLength(array, compare, 0 : Nat32, size, longRun);
    if (len == size) return;
    if (size < 64) {
      if (len < longRun) {
        mergeSortInPlace(array, Prim.Array_init(nat(size / 2), array[0]), compare, 0 : Nat32, size);
        return
      };
      // below 64 elements only the run at the start is kept: sort the rest
      // and merge the two
      let rest = size -% len;
      let buffer = Prim.Array_init(nat(if (len >= rest) rest else if (len > rest / 2) len else rest / 2), array[0]);
      if (rest > 8) {
        mergeSortInPlace(array, buffer, compare, len, size)
      } else if (rest > 1) {
        InsertionSort.insertionSortSmall(array, array, compare, len, rest)
      };
      mergeRuns(array, buffer, compare, 0 : Nat32, len, size);
      return
    };

    // from 64 elements on
    sortPieces(array, size, compare, len, longRun)
  };

  // naturalSort from 64 elements on: splits the array into kept runs and the
  // stretches between them, sorts the stretches and merges the pieces.
  // `firstRun` is the length of the run at the start, already measured.
  func sortPieces<T>(array : [var T], size : Nat32, compare : (T, T) -> Order.Order, firstRun : Nat32, longRun : Nat32) {
    // Look for the first long run, the way findPieces does, before anything
    // is allocated. A random array has none, and is then sorted whole, which
    // saves the arrays below, their 480 bytes and the loops over them: 2% of
    // the cost of a random array of 64 elements, 1% at 128.
    var start : Nat32 = 0;
    var len = firstRun;
    while (len < longRun) {
      start +%= if (len > longRun / 2) len else longRun / 2;
      // fewer than longRun elements left: no run there can be kept
      if (start > size -% longRun) {
        mergeSortInPlace(array, Prim.Array_init(nat(size / 2), array[0]), compare, 0 : Nat32, size);
        return
      };
      len := runLength(array, compare, start, size, longRun)
    };

    // Piece i is [starts[i], starts[i] + lengths[i]); unsorted[i] tells a
    // stretch from a kept run. There are at most 8 runs and 9 stretches:
    // 9 runs of longRun elements are longer than the array, since
    // 9 * (size / 8) > size from 64 on, and 9 * 32 > size below 256.
    let starts = Prim.Array_init<Nat32>(17, 0);
    let lengths = Prim.Array_init<Nat32>(17, 0);
    let unsorted = Prim.Array_init(17, false);
    let count = findPieces(array, size, compare, start, len, longRun, starts, lengths, unsorted);

    // One buffer serves both phases. Sorting a stretch needs half of it. A
    // merge needs the shorter side, which never exceeds
    // min(size / 2, size - the longest piece).
    var longest : Nat32 = 0;
    var stretchNeed : Nat32 = 0;
    var i = 0;
    while (i < count) {
      let n = lengths[i];
      if (n > longest) longest := n;
      if (unsorted[i] and n / 2 > stretchNeed) stretchNeed := n / 2;
      i += 1
    };
    let mergeNeed = if (size -% longest < size / 2) size -% longest else size / 2;
    let buffer = Prim.Array_init(nat(if (stretchNeed > mergeNeed) stretchNeed else mergeNeed), array[0]);

    sortStretches(array, buffer, compare, starts, lengths, unsorted, count);
    mergePieces(array, buffer, compare, starts, lengths, count)
  };

  // Splits the array into kept runs and the stretches between them, writes
  // them in order into `starts`, `lengths` and `unsorted`, and returns how
  // many there are. A run is kept if it has at least `longRun` elements.
  // After a run that is too short, the next one is looked for where it ends,
  // or longRun / 2 elements after it began if that is further. A run is
  // kept from that point on, so a run the look jumps into loses its first
  // elements to the stretch before it: fewer than longRun / 2, which still
  // keeps every run of at least 1.5 * longRun. It starts with the first
  // kept run, which sortPieces found at `firstStart` with length `firstLen`;
  // everything before it is a stretch.
  func findPieces<T>(array : [var T], size : Nat32, compare : (T, T) -> Order.Order, firstStart : Nat32, firstLen : Nat32, longRun : Nat32, starts : [var Nat32], lengths : [var Nat32], unsorted : [var Bool]) : Nat {
    var count = 0;
    var len = firstLen;
    var stretch : Nat32 = 0; // the stretch [stretch, start) is not added yet
    var start = firstStart;
    loop {
      if (len >= longRun) {
        if (start > stretch) {
          starts[count] := stretch;
          lengths[count] := start -% stretch;
          unsorted[count] := true;
          count += 1
        };
        starts[count] := start;
        lengths[count] := len;
        count += 1;
        start +%= len;
        stretch := start
      } else {
        start +%= if (len > longRun / 2) len else longRun / 2
      };
      // Fewer than longRun elements left: no run there can be kept, and
      // they are sorted as the last stretch. longRun <= size, so the
      // subtraction does not wrap.
      if (start > size -% longRun) break;
      len := runLength(array, compare, start, size, longRun)
    };
    if (size > stretch) {
      starts[count] := stretch;
      lengths[count] := size -% stretch;
      unsorted[count] := true;
      count += 1
    };
    count
  };

  // Sorts each stretch whole by the top-down merge sort: it writes each
  // element once per level, so random input costs what the merge sort
  // alone does. `buffer` must hold half of the longest stretch.
  func sortStretches<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, starts : [var Nat32], lengths : [var Nat32], unsorted : [var Bool], count : Nat) {
    var i = 0;
    while (i < count) {
      if (unsorted[i]) {
        let from = starts[i];
        let n = lengths[i];
        if (n > 8) {
          mergeSortInPlace(array, buffer, compare, from, from +% n)
        } else if (n > 1) {
          InsertionSort.insertionSortSmall(array, array, compare, from, n)
        }
      };
      i += 1
    }
  };

  // Merges neighbouring sorted pieces in pairs, round by round, until one
  // is left; with at most 17 pieces that is close enough to an optimal
  // merge order. The pieces must be adjacent and in order; `starts` and
  // `lengths` are overwritten. `buffer` must hold the shorter side of
  // every merge.
  func mergePieces<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, starts : [var Nat32], lengths : [var Nat32], pieces : Nat) {
    var count = pieces;
    while (count > 1) {
      var i = 0;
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

  // Returns the length of the run that starts at `start`: the longest
  // stretch that is non-decreasing, or strictly decreasing, whichever the
  // first two elements begin. A strictly decreasing run of at least `keep`
  // elements is reversed in place, so that it can be kept; a shorter one is
  // left as it is, because it will be sorted anyway.
  //
  // The scan is the whole cost of a sorted array, so each step reads only
  // the next element: the one before it, array[k], is kept in `prev`. The
  // result of `compare` is switched on directly rather than passed to
  // isLess, because the compiler does not inline isLess. Together the two
  // make the scan about a sixth cheaper.
  func runLength<T>(array : [var T], compare : (T, T) -> Order.Order, start : Nat32, size : Nat32, keep : Nat32) : Nat32 {
    let last = size -% 1;
    if (start == last) return 1;
    var k = start +% 1;
    var prev = array[nat(k)];
    if (isLess(compare(prev, array[nat(start)]))) {
      label scan while (k < last) {
        let next = array[nat(k +% 1)];
        switch (compare(next, prev)) {
          case (#less) { k +%= 1; prev := next };
          case _ break scan
        }
      };
      if (k +% 1 -% start >= keep) reverse(array, start, k)
    } else {
      label scan while (k < last) {
        let next = array[nat(k +% 1)];
        switch (compare(next, prev)) {
          case (#less) break scan;
          case _ { k +%= 1; prev := next }
        }
      }
    };
    k +% 1 -% start
  };

  // Reverses array[from, last] in place; `last` is included.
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

  // Merges the neighbouring sorted pieces array[from, mid) and
  // array[mid, to) into one sorted piece array[from, to). It is used by
  // naturalSort, whose pieces can have any lengths.
  //
  // If the last element of the first piece is not greater than the first
  // element of the second, the two are already in order and nothing moves.
  // Otherwise the shorter piece is copied to the buffer, so the buffer needs
  // only the length of the shorter piece:
  // - the first piece is shorter: mergeFromBuffer merges from the front,
  //   writing the smallest elements first, from `from` on;
  // - the second piece is shorter: the loop below merges from the back,
  //   writing the largest elements first, from `to - 1` down.
  // Either way the writes never overtake the elements of the piece still in
  // the array that have not been read yet. On equal elements the one from
  // the first piece goes first, so the merge is stable.
  func mergeRuns<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, from : Nat32, mid : Nat32, to : Nat32) {
    // already in order
    if (not isLess(compare(array[nat(mid)], array[nat(mid -% 1)]))) return;
    if (mid -% from <= to -% mid) {
      var i : Nat32 = 0;
      while (i < mid -% from) {
        buffer[nat(i)] := array[nat(from +% i)];
        i +%= 1
      };
      mergeFromBuffer(array, buffer, compare, from, mid, to);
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

  // The merge sort. It sorts array[from, to), of at least 4 elements, back
  // into the same place. Up to 8 elements it is an insertion sort. A longer
  // piece is split into a lower half array[from, mid) and an upper half
  // array[mid, to): the upper half is sorted in place, the lower half is
  // sorted into the start of the buffer by mergeSortToBuffer, and
  // mergeFromBuffer merges the two back into array[from, to). The lower
  // half has moved out, so array[from, mid) is free to write to.
  //
  // mergeSortToBuffer does the same with the roles swapped, so the halves
  // are sorted into the array and into the buffer in turn, level by level,
  // and no level copies its result back: each level writes each element
  // once. The buffer needs half the size of the top-level piece, because the
  // part of the buffer a call writes to is never used by another call at
  // the same time.
  func mergeSortInPlace<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, from : Nat32, to : Nat32) {
    let size = to -% from;
    debug assert size >= 4;
    if (size <= 8) {
      InsertionSort.insertionSortSmall(array, array, compare, from, size);
      return
    };
    let mid = from +% size / 2;
    mergeSortInPlace(array, buffer, compare, mid, to);
    mergeSortToBuffer(array, buffer, compare, from, mid, 0 : Nat32);
    mergeFromBuffer(array, buffer, compare, from, mid, to)
  };

  // Sorts array[from, to), of at least 4 elements, into
  // buffer[offset, offset + (to - from)), leaving array[from, to) free to be
  // overwritten. The lower half is sorted in place in the array, the upper
  // half into the buffer just after where the lower half will go, and
  // mergeIntoBuffer merges the two into buffer[offset, ...).
  func mergeSortToBuffer<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, from : Nat32, to : Nat32, offset : Nat32) {
    let size = to -% from;
    debug assert size >= 4;
    if (size <= 8) {
      InsertionSort.insertionSortSmallMove(array, buffer, compare, from, size, offset);
      return
    };
    let half = size / 2;
    let mid = from +% half;
    mergeSortInPlace(array, buffer, compare, from, mid);
    mergeSortToBuffer(array, buffer, compare, mid, to, offset +% half);
    mergeIntoBuffer(array, buffer, compare, from, mid, size, offset)
  };

  // Merges two sorted pieces into array[from, to). The first piece is in
  // buffer[0, mid - from), where mergeSortInPlace or mergeRuns moved it, and
  // the second is in place in array[mid, to). The smaller of the two front
  // elements is written at `pos`, from `from` on; `pos` stays below the next
  // unread element of the second piece, so nothing is overwritten before it
  // is read. On equal elements the one from the buffer goes first, because
  // it came first in the array, so the merge is stable. When the second
  // piece runs out, the rest of the buffer is copied; when the buffer runs
  // out, the rest of the second piece is already where it belongs.
  func mergeFromBuffer<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, from : Nat32, mid : Nat32, to : Nat32) {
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

  // The same merge as mergeFromBuffer, with the roles of the array and the
  // buffer swapped, for mergeSortToBuffer. The first piece is in
  // array[from, mid), the second in buffer[offset + (mid - from),
  // offset + size), and the result is written to
  // buffer[offset, offset + size). When the second piece runs out, the rest
  // of the first is copied; when the first runs out, the rest of the second
  // is already in place.
  //
  // One merge function taking the source and destination arrays as
  // parameters could replace both, but it costs 0.2-0.3% on random input,
  // so the two are kept.
  func mergeIntoBuffer<T>(array : [var T], buffer : [var T], compare : (T, T) -> Order.Order, from : Nat32, mid : Nat32, size : Nat32, offset : Nat32) {
    debug assert from < mid;
    debug assert mid < from +% size;
    let len = mid -% from;
    var pos = offset;
    var i = from;
    var j = offset +% len;
    let jEnd = offset +% size;

    var iElem = array[nat(i)];
    var jElem = buffer[nat(j)];

    label L loop {
      switch (compare(jElem, iElem)) {
        case (#less) {
          buffer[nat(pos)] := jElem;
          j +%= 1;
          pos +%= 1;
          if (j == jEnd) {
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
