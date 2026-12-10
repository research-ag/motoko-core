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
// from 64 elements on, when naturalSort keeps a run, it also allocates an
// array of at most 17 slots that records the pieces. sortArray also
// allocates a mutable copy and the result.
//
// What runs depends on the size n of the array:
//
// - n <= 8: an insertion sort, unrolled by hand for every length, in
//   InsertionSort.mo. An insertion sort takes the elements one by one and
//   moves each one back past the larger elements before it.
// - 8 < n <= noScanSize (16): the merge sort alone, Merge.mergeSortInPlace. It
//   splits the array down to pieces of 4 to 8 elements, sorts those by
//   insertion sort, and merges them back up.
// - n > noScanSize: naturalSort. Real inputs are often partly in order: a
//   sorted array with a few elements appended, two sorted arrays put one
//   after the other, an array sorted the other way round. naturalSort first
//   looks for runs, stretches of the array that are already in order or in
//   reverse order; it reverses the long reverse ones in place, keeping equal
//   elements in their order. It keeps the long runs as they are, sorts the
//   stretches between them with Merge.mergeSortInPlace, and then merges the
//   sorted pieces with Merge.mergeRuns. A sorted array costs n - 1
//   comparisons and no writes, and a random one costs what the merge sort
//   alone costs, plus the few comparisons spent looking for runs. Timsort,
//   the sort of Python and Java, uses the order already present in the same
//   way; this version is simpler and only keeps long runs, of at least an
//   eighth of the array, where it finds them.
//
// sortArray sorts an immutable array into a new one, the same way, and
// returns an array that is already sorted as it is, without copying it.
//
// The file reads from the bottom up: helpers come before the functions that
// use them. Three child modules come first, each showing only what the rest
// of the file uses, with its own helpers private:
//
// - Merge: the top-down merge sort and the merges.
// - Runs: finding runs, and putting a descending one in order.
// - Pieces: naturalSort from 64 elements on, around the runs it keeps.
//
// Then come sortSmallArray and naturalSort, and last the two functions the
// library calls, sortInPlace and sortArray.

import Order "../Order";
import Prim "mo:⛔";
import InsertionSort "InsertionSort";

module {
  let nat = Prim.nat32ToNat;

  // Up to this size the sorts do not look for runs. On a random array the
  // look stops after 2 or 3 comparisons that the sort then makes again, and
  // on a small array that is a large share of the cost.
  let noScanSize : Nat32 = 16;

  // sortPieces marks a stretch with the top bit of its length.
  let stretchBit : Nat32 = 0x8000_0000;
  let lengthMask : Nat32 = 0x7fff_ffff;

  // The direction of a run: non-decreasing, strictly decreasing, or
  // non-increasing with equal neighbours somewhere.
  type Direction = { #nonDecreasing; #decreasing; #nonIncreasingTies };

  // The merge sort and its merges. mergeSortWhole and mergeSortInPlace sort
  // a range with the top-down merge sort, and mergeRuns merges two sorted
  // neighbouring ranges.
  module Merge {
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
    func mergeIntoBuffer<T>(
      array : [var T],
      buffer : [var T],
      compare : (T, T) -> Order.Order,
      from : Nat32,
      mid : Nat32,
      size : Nat32,
      offset : Nat32,
    ) {
      debug assert from < mid;
      debug assert mid < from +% size;

      let len : Nat32 = mid -% from;
      let iEnd : Nat32 = mid; // A local: a Nat32 parameter is masked at every use.
      var pos : Nat32 = offset;
      var i : Nat32 = from;
      var j : Nat32 = offset +% len;
      let jEnd : Nat32 = offset +% size;
      var iElem = array[nat(i)];
      var jElem = buffer[nat(j)];

      label L loop {
        switch (compare(jElem, iElem)) {
          case (#less) {
            buffer[nat(pos)] := jElem;
            j +%= 1;
            pos +%= 1;

            if (j == jEnd) {
              while (i < iEnd) {
                buffer[nat(pos)] := array[nat(i)];
                i +%= 1;
                pos +%= 1;
              };

              break L;
            };

            jElem := buffer[nat(j)];
          };
          case _ {
            buffer[nat(pos)] := iElem;
            i +%= 1;
            pos +%= 1;

            if (i == iEnd) break L;

            iElem := array[nat(i)];
          };
        };
      };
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
    func mergeFromBuffer<T>(
      array : [var T],
      buffer : [var T],
      compare : (T, T) -> Order.Order,
      from : Nat32,
      mid : Nat32,
      to : Nat32,
    ) {
      debug assert from < mid;
      debug assert mid < to;

      let len : Nat32 = mid -% from;
      let jEnd : Nat32 = to; // A local: a Nat32 parameter is masked at every use.
      var pos : Nat32 = from;
      var i : Nat32 = 0;
      var j : Nat32 = mid;
      var iElem = buffer[nat(i)];
      var jElem = array[nat(j)];

      label L loop {
        switch (compare(jElem, iElem)) {
          case (#less) {
            array[nat(pos)] := jElem;
            j +%= 1;
            pos +%= 1;

            if (j == jEnd) {
              while (i < len) {
                array[nat(pos)] := buffer[nat(i)];
                i +%= 1;
                pos +%= 1;
              };

              break L;
            };

            jElem := array[nat(j)];
          };
          case _ {
            array[nat(pos)] := iElem;
            i +%= 1;
            pos +%= 1;

            if (i == len) break L;

            iElem := buffer[nat(i)];
          };
        };
      };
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
    public func mergeRuns<T>(
      array : [var T],
      buffer : [var T],
      compare : (T, T) -> Order.Order,
      from : Nat32,
      mid : Nat32,
      to : Nat32,
    ) {
      debug assert from < mid;
      debug assert mid < to;

      switch (compare(array[nat(mid)], array[nat(mid -% 1)])) {
        case (#less) {};
        case _ return; // Already in order.
      };

      // Locals: a Nat32 parameter is masked at every use.
      let lo : Nat32 = from;
      let lowLen : Nat32 = mid -% from;
      let highLen : Nat32 = to -% mid;

      if (lowLen <= highLen) {
        var i : Nat32 = 0;

        while (i < lowLen) {
          buffer[nat(i)] := array[nat(lo +% i)];
          i +%= 1;
        };

        mergeFromBuffer(array, buffer, compare, from, mid, to);
        return;
      };

      let high : Nat32 = mid;
      var j : Nat32 = 0;

      while (j < highLen) {
        buffer[nat(j)] := array[nat(high +% j)];
        j +%= 1;
      };

      // array[lo, i] and buffer[0, j] are not merged yet.
      var i : Nat32 = high -% 1;
      j -%= 1;
      var pos : Nat32 = to;
      var iElem = array[nat(i)];
      var jElem = buffer[nat(j)];

      label L loop {
        pos -%= 1;

        switch (compare(jElem, iElem)) {
          case (#less) {
            array[nat(pos)] := iElem;

            if (i == lo) {
              // The rest of the buffer goes to the front.
              loop {
                array[nat(lo +% j)] := buffer[nat(j)];

                if (j == 0) break L;

                j -%= 1;
              };
            };

            i -%= 1;
            iElem := array[nat(i)];
          };
          case _ {
            array[nat(pos)] := jElem;

            if (j == 0) break L;

            j -%= 1;
            jElem := buffer[nat(j)];
          };
        };
      };
    };

    // Sorts array[from, to), of at least 4 elements, into
    // buffer[offset, offset + (to - from)), leaving array[from, to) free to be
    // overwritten. The lower half is sorted in place in the array, the upper
    // half into the buffer just after where the lower half will go, and
    // mergeIntoBuffer merges the two into buffer[offset, ...).
    func mergeSortToBuffer<T>(
      array : [var T],
      buffer : [var T],
      compare : (T, T) -> Order.Order,
      from : Nat32,
      to : Nat32,
      offset : Nat32,
    ) {
      let size : Nat32 = to -% from;
      debug assert size >= 4;

      if (size <= 8) {
        InsertionSort.insertionSortSmallMove(array, buffer, compare, from, size, offset);
        return;
      };

      let half : Nat32 = size / 2;
      let mid : Nat32 = from +% half;
      mergeSortInPlace(array, buffer, compare, from, mid);
      mergeSortToBuffer(array, buffer, compare, mid, to, offset +% half);
      mergeIntoBuffer(array, buffer, compare, from, mid, size, offset);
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
    public func mergeSortInPlace<T>(
      array : [var T],
      buffer : [var T],
      compare : (T, T) -> Order.Order,
      from : Nat32,
      to : Nat32,
    ) {
      let size : Nat32 = to -% from;
      debug assert size >= 4;

      if (size <= 8) {
        InsertionSort.insertionSortSmall(array, array, compare, from, size);
        return;
      };

      let mid : Nat32 = from +% size / 2;
      mergeSortInPlace(array, buffer, compare, mid, to);
      mergeSortToBuffer(array, buffer, compare, from, mid, 0 : Nat32);
      mergeFromBuffer(array, buffer, compare, from, mid, to);
    };

    // Sorts array[0, size), of at least 4 elements, with the merge sort alone.
    public func mergeSortWhole<T>(
      array : [var T],
      size : Nat32,
      compare : (T, T) -> Order.Order,
    ) {
      debug assert size >= 4;

      mergeSortInPlace(array, Prim.Array_init(nat(size / 2), array[0]), compare, 0 : Nat32, size);
    };
  };

  // Runs: finding them, and putting a descending one in non-decreasing
  // order.
  module Runs {
    // Reverses array[from, to) in place.
    func reverse<T>(array : [var T], from : Nat32, to : Nat32) {
      // Every caller reverses at least 2 elements, so `to - 1` cannot wrap.
      debug assert to -% from >= 2;

      var i : Nat32 = from;
      var j : Nat32 = to -% 1;

      while (i < j) {
        let t = array[nat(i)];
        array[nat(i)] := array[nat(j)];
        array[nat(j)] := t;
        i +%= 1;
        j -%= 1;
      };
    };

    // array[from, to) is non-decreasing, and each group of equal elements in
    // it is in reverse order: a non-increasing run that was reversed. Reverses
    // every group back, so that equal elements are in their original order and
    // the sort stays stable. It costs one more comparison per element, paid
    // only by runs with equal neighbours.
    func restoreTies<T>(
      array : [var T],
      compare : (T, T) -> Order.Order,
      from : Nat32,
      to : Nat32,
    ) {
      debug assert from < to;

      var group : Nat32 = from; // the first element of the current group
      var k : Nat32 = from +% 1;
      let kEnd : Nat32 = to; // A local: a Nat32 parameter is masked at every use.
      var prev = array[nat(from)];

      while (k < kEnd) {
        let next = array[nat(k)];

        switch (compare(prev, next)) {
          case (#less) {
            if (k -% group > 1) reverse(array, group, k);

            group := k;
          };
          case _ {};
        };

        prev := next;
        k +%= 1;
      };

      if (to -% group > 1) reverse(array, group, to);
    };

    // Puts the run array[from, to), found by runLength with direction
    // `direction`, in non-decreasing order, keeping equal elements in their
    // order.
    public func straighten<T>(
      array : [var T],
      compare : (T, T) -> Order.Order,
      from : Nat32,
      to : Nat32,
      direction : Direction,
    ) {
      debug assert from < to;

      switch direction {
        case (#nonDecreasing) {};
        case (#decreasing) reverse(array, from, to);
        case (#nonIncreasingTies) {
          reverse(array, from, to);
          restoreTies(array, compare, from, to);
        };
      };
    };

    // The run at the start of an immutable array of more than noScanSize
    // elements: its length and direction. It is runLength from 0, for `[T]`
    // instead of `[var T]`; keep the two the same. They are not one function,
    // because reading the elements through a function passed in would cost a
    // call per element, the whole cost of sorting a sorted array.
    public func startRun<T>(array : [T], compare : (T, T) -> Order.Order, size : Nat32) : (Nat32, Direction) {
      debug assert size > noScanSize;

      let n : Nat32 = size; // A local: a Nat32 parameter is masked at every use.
      // k is the next element to read; the run so far is array[0, k).
      var k : Nat32 = 2;
      var prev = array[1];
      var order = compare(prev, array[0]);

      // Equal elements at the start, until the direction shows.
      label equal while (k < n) {
        switch order {
          case (#equal) {};
          case _ break equal;
        };

        let next = array[nat(k)];
        order := compare(next, prev);
        k +%= 1;
        prev := next;
      };

      switch order {
        case (#less) {
          var ties = k > 2;

          label scan while (k < n) {
            let next = array[nat(k)];

            switch (compare(next, prev)) {
              case (#less) { k +%= 1; prev := next };
              case (#equal) { k +%= 1; prev := next; ties := true };
              case (#greater) break scan;
            };
          };

          (k, if ties #nonIncreasingTies else #decreasing);
        };
        case _ {
          label scan while (k < n) {
            let next = array[nat(k)];

            switch (compare(next, prev)) {
              case (#less) break scan;
              case _ { k +%= 1; prev := next };
            };
          };

          (k, #nonDecreasing);
        };
      };
    };

    // Returns the length of the run that starts at `start` and its direction.
    // The run is the longest stretch that is non-decreasing or non-increasing,
    // whichever the first two unequal elements begin; equal elements before
    // them belong to it either way. An array whose elements are all equal is
    // one non-decreasing run. startRun does the same for an immutable array;
    // keep the two the same.
    //
    // The look for runs is the whole cost of a sorted array, so each step
    // reads only the next element: the one before it, array[k], is kept in
    // `prev`.
    //
    // Here and elsewhere the result of `compare` is switched on rather than
    // compared with `==`: `==` on a variant calls the compiler's generic
    // equality, which costs more than checking the tag, and the compiler does
    // not inline a helper function that would hide the switch.
    public func runLength<T>(
      array : [var T],
      compare : (T, T) -> Order.Order,
      start : Nat32,
      size : Nat32,
    ) : (Nat32, Direction) {
      debug assert start < size;

      let n : Nat32 = size; // A local: a Nat32 parameter is masked at every use.
      // k is the next element to read; the run so far is array[start, k).
      var k : Nat32 = start +% 1;

      if (k == n) return (1, #nonDecreasing);

      var prev = array[nat(k)];
      var order = compare(prev, array[nat(start)]);
      k +%= 1;

      // Equal elements at the start, until the direction shows.
      label equal while (k < n) {
        switch order {
          case (#equal) {};
          case _ break equal;
        };

        let next = array[nat(k)];
        order := compare(next, prev);
        k +%= 1;
        prev := next;
      };

      switch order {
        case (#less) {
          var ties = k -% start > 2;

          label scan while (k < n) {
            let next = array[nat(k)];

            switch (compare(next, prev)) {
              case (#less) { k +%= 1; prev := next };
              case (#equal) { k +%= 1; prev := next; ties := true };
              case (#greater) break scan;
            };
          };

          (k -% start, if ties #nonIncreasingTies else #decreasing);
        };
        case _ {
          label scan while (k < n) {
            let next = array[nat(k)];

            switch (compare(next, prev)) {
              case (#less) break scan;
              case _ { k +%= 1; prev := next };
            };
          };

          (k -% start, #nonDecreasing);
        };
      };
    };

    // Copies an immutable array of `size` elements into a new mutable one,
    // putting the run array[0, len) found by startRun in non-decreasing order
    // on the way: a descending run is copied reversed, and then its equal
    // elements are put back in their order (restoreTies). That happens even if
    // naturalSort does not keep the run, so that the sort stays stable.
    public func copyStartRun<T>(
      array : [T],
      compare : (T, T) -> Order.Order,
      size : Nat32,
      len : Nat32,
      direction : Direction,
    ) : [var T] {
      debug assert len > 0 and len <= size;

      let dest = Prim.Array_init(nat(size), array[0]);
      // Locals: a Nat32 parameter is masked at every use.
      let n : Nat32 = size;
      let runEnd : Nat32 = len;
      var i : Nat32 = 0;

      switch direction {
        case (#nonDecreasing) {};
        case _ {
          let lastOfRun : Nat32 = runEnd -% 1;

          while (i < runEnd) {
            dest[nat(i)] := array[nat(lastOfRun -% i)];
            i +%= 1;
          };
        };
      };

      switch direction {
        case (#nonIncreasingTies) restoreTies(dest, compare, 0 : Nat32, runEnd);
        case _ {};
      };

      while (i < n) {
        dest[nat(i)] := array[nat(i)];
        i +%= 1;
      };

      dest;
    };

    // Returns the start and the length of the first run of at least longRun
    // elements from `from` on, put in non-decreasing order, or length 0 if
    // there is none. `firstLen`, if not 0, is the length of the run at `from`,
    // already measured, and `firstDirection` its direction.
    //
    // After a run that is too short, the next one is looked for where it ends,
    // or longRun / 2 elements after it began if that is further. A run is kept
    // from that point on, so a run the look jumps into loses its first elements
    // to the stretch before it: fewer than longRun / 2, which keeps every run
    // of at least 1.5 * longRun. A descending run with ties ends with a group
    // of equal elements that can also begin the next run; after a short one,
    // the look starts at that group, so the next run keeps it. A kept
    // descending run keeps its group, and the run after it starts after it.
    //
    // The look stops when fewer than longRun elements are left, since no run
    // there can be kept. longRun <= size, so size - longRun does not wrap.
    public func nextRun<T>(
      array : [var T],
      compare : (T, T) -> Order.Order,
      size : Nat32,
      longRun : Nat32,
      from : Nat32,
      firstLen : Nat32,
      firstDirection : Direction,
    ) : (Nat32, Nat32) {
      debug assert longRun <= size;

      var start : Nat32 = from;
      var len : Nat32 = firstLen;
      var direction : Direction = firstDirection;

      loop {
        if (len >= longRun) {
          straighten(array, compare, start, start +% len, direction);
          return (start, len);
        };

        if (len > longRun / 2) {
          let runStart : Nat32 = start;
          start +%= len;

          switch direction {
            case (#nonIncreasingTies) {
              // The group of equal elements that ends the run can also start
              // the next one, which would otherwise lose it all: look from
              // where the group starts. A descending run with ties has a
              // larger element before its last group, so the group starts
              // after runStart.
              let last = array[nat(start -% 1)];
              start -%= 1;

              label group while (start > runStart +% 1) {
                switch (compare(array[nat(start -% 1)], last)) {
                  case (#equal) start -%= 1;
                  case _ break group;
                };
              };
            };
            case _ {};
          };
        } else if (len > 0) start +%= longRun / 2;

        if (start > size -% longRun) return (size, 0);

        let (l, d) = runLength(array, compare, start, size);
        len := l;
        direction := d;
      };
    };
  };

  // naturalSort from 64 elements on, where the array is split into kept
  // runs and the stretches between them.
  module Pieces {
    // Writes the lengths of the pieces into `lengths`, in order, stretches
    // marked with stretchBit, and returns how many there are: the kept runs,
    // the first of which starts at `firstStart` and has `firstLen` elements,
    // and the stretches between them.
    func findPieces<T>(
      array : [var T],
      compare : (T, T) -> Order.Order,
      size : Nat32,
      longRun : Nat32,
      firstStart : Nat32,
      firstLen : Nat32,
      lengths : [var Nat32],
    ) : Nat32 {
      debug assert firstLen >= longRun;

      var start : Nat32 = firstStart;
      var len : Nat32 = firstLen;
      var count : Nat32 = 0;
      var end : Nat32 = 0; // the pieces so far cover array[0, end)

      while (len > 0) {
        if (start > end) {
          lengths[nat(count)] := (start -% end) | stretchBit;
          count +%= 1;
        };

        lengths[nat(count)] := len;
        count +%= 1;
        end := start +% len;
        let (s, l) = Runs.nextRun(array, compare, size, longRun, end, 0 : Nat32, #nonDecreasing);
        start := s;
        len := l;
      };

      if (size > end) {
        lengths[nat(count)] := (size -% end) | stretchBit;
        count +%= 1;
      };

      count;
    };

    // Sorts each stretch whole by the top-down merge sort, insertion sort up
    // to 8 elements, and clears its stretchBit, so that `lengths` holds plain
    // lengths for mergePieces. `buffer` must hold half of the longest stretch.
    func sortStretches<T>(
      array : [var T],
      buffer : [var T],
      compare : (T, T) -> Order.Order,
      lengths : [var Nat32],
      count : Nat32,
    ) {
      let pieces : Nat32 = count; // A local: a Nat32 parameter is masked at every use.
      var from : Nat32 = 0;
      var i : Nat32 = 0;

      while (i < pieces) {
        let l : Nat32 = lengths[nat(i)];
        let n : Nat32 = l & lengthMask;

        if (l > lengthMask) {
          if (n > 8) {
            Merge.mergeSortInPlace(array, buffer, compare, from, from +% n);
          } else if (n > 1) {
            InsertionSort.insertionSortSmall(array, array, compare, from, n);
          };

          lengths[nat(i)] := n;
        };

        from +%= n;
        i +%= 1;
      };
    };

    // Merges neighbouring sorted pieces in pairs, round by round, until one
    // is left; with at most 17 pieces that is close enough to an optimal
    // merge order. Piece i has lengths[i] elements and starts where piece
    // i - 1 ends; `lengths` is overwritten. `buffer` must hold the shorter
    // side of every merge.
    func mergePieces<T>(
      array : [var T],
      buffer : [var T],
      compare : (T, T) -> Order.Order,
      lengths : [var Nat32],
      pieces : Nat32,
    ) {
      debug assert pieces >= 1;

      var count : Nat32 = pieces;

      while (count > 1) {
        var i : Nat32 = 0;
        var j : Nat32 = 0;
        var from : Nat32 = 0;

        while (i < count) {
          var n : Nat32 = lengths[nat(i)];

          if (i +% 1 < count) {
            let mid : Nat32 = from +% n;
            let m : Nat32 = lengths[nat(i +% 1)];

            Merge.mergeRuns(array, buffer, compare, from, mid, mid +% m);

            n +%= m;
          };

          lengths[nat(j)] := n;
          from +%= n;
          i +%= 2;
          j +%= 1;
        };

        count := j;
      };
    };

    // naturalSort from 64 elements on, in three steps:
    // 1. findPieces splits the array into kept runs and the stretches between
    //    them, the pieces.
    // 2. sortStretches sorts every stretch.
    // 3. mergePieces merges neighbouring pieces in pairs, round after round,
    //    until one sorted piece is left.
    // A random array has no long run; it is then sorted whole, and nothing is
    // allocated for the pieces. `firstRun` is the length of the run at the
    // start, already measured, and already reversed if it is kept;
    // `firstDirection` is its direction as it is now.
    public func sortPieces<T>(
      array : [var T],
      size : Nat32,
      compare : (T, T) -> Order.Order,
      firstRun : Nat32,
      firstDirection : Direction,
      longRun : Nat32,
    ) {
      debug assert size >= 64;
      debug assert firstRun < size;

      let (firstStart, firstLen) = Runs.nextRun(array, compare, size, longRun, 0 : Nat32, firstRun, firstDirection);

      if (firstLen == 0) {
        Merge.mergeSortWhole(array, size, compare);
        return;
      };

      // Piece i has lengths[i] & lengthMask elements and starts where piece
      // i - 1 ends. A stretch has the top bit of its length set (stretchBit),
      // until sortStretches sorts it; a piece is shorter than 2^31, so the
      // bit is free, and one array serves where two would cost a second
      // allocation. Kept runs do not overlap and have at least longRun
      // elements each, so there are at most size / longRun of them, with a
      // stretch before each and one at the end.
      let maxPieces = nat(2 *% (size / longRun) +% 1);
      let lengths = Prim.Array_init<Nat32>(maxPieces, 0);
      let count = findPieces(array, compare, size, longRun, firstStart, firstLen, lengths);

      // One buffer serves both steps. Sorting a stretch needs half of it. A
      // merge needs the shorter side, which never exceeds
      // min(size / 2, size - the longest piece).
      var longest : Nat32 = 0;
      var stretchNeed : Nat32 = 0;
      var i : Nat32 = 0;

      while (i < count) {
        let l : Nat32 = lengths[nat(i)];
        let n : Nat32 = l & lengthMask;

        if (n > longest) longest := n;

        if (l > lengthMask and n / 2 > stretchNeed) stretchNeed := n / 2;

        i +%= 1;
      };

      let mergeNeed : Nat32 = if (size -% longest < size / 2) size -% longest else size / 2;
      let bufferSize : Nat32 = if (stretchNeed > mergeNeed) stretchNeed else mergeNeed;
      let buffer = Prim.Array_init(nat(bufferSize), array[0]);

      sortStretches(array, buffer, compare, lengths, count);
      mergePieces(array, buffer, compare, lengths, count);
    };
  };

  // Sorts an immutable array of 2 to noScanSize elements into a new one, as
  // sortInPlace sorts it, with no look for runs.
  func sortSmallArray<T>(array : [T], size : Nat32, compare : (T, T) -> Order.Order) : [T] {
    debug assert size >= 2 and size <= noScanSize;

    let dest = Prim.Array_init(nat(size), array[0]);
    let n : Nat32 = size; // A local: a Nat32 parameter is masked at every use.
    var i : Nat32 = 0;

    while (i < n) {
      dest[nat(i)] := array[nat(i)];
      i +%= 1;
    };

    if (size <= 8) {
      InsertionSort.insertionSortSmall(dest, dest, compare, 0 : Nat32, size);
    } else {
      Merge.mergeSortWhole(dest, size, compare);
    };

    Prim.Array_tabulate(nat(size), func i = dest[i]);
  };

  // Sorts array[0, size), of more than noScanSize elements, in place, using
  // the runs already in it. `firstRun` is the length of a non-decreasing run
  // known to be at the start, or 0 if none is known.
  //
  // A run is a stretch of the array that is non-decreasing, or
  // non-increasing; a kept non-increasing run is reversed in place. Equal
  // elements in it would then be in reverse order, so each group of them is
  // reversed back (restoreTies), and the sort stays stable.
  //
  // Only long runs are kept: at least `longRun` elements, which is an eighth
  // of the array but at least 32. Merging a short run with the rest costs
  // more than sorting it along with its neighbours. Below 64 elements only
  // the run at the start is kept, if it has at least a quarter of the array
  // and at least 9 elements; the rest of the array is then sorted and merged
  // with it. A shorter run there saves less than the merge costs.
  //
  // From 64 elements on, sortPieces splits the array into kept runs and the
  // stretches between them, sorts the stretches and merges the pieces.
  func naturalSort<T>(
    array : [var T],
    size : Nat32,
    compare : (T, T) -> Order.Order,
    firstRun : Nat32,
  ) {
    debug assert size > noScanSize;
    debug assert firstRun <= size;

    // max(size / 4, 9) below 64 elements and max(size / 8, 32) from 64 on.
    let longRun : Nat32 = if (size < 36) 9
    else if (size < 64) size / 4
    else if (size < 256) 32
    else size / 8;

    // The run at the start, checked before anything is allocated.
    let (len, direction) = if (firstRun > 0) {
      (firstRun, #nonDecreasing);
    } else Runs.runLength(array, compare, 0 : Nat32, size);

    if (len < longRun) {
      if (size < 64) {
        Merge.mergeSortWhole(array, size, compare);
        return;
      };
    } else switch direction {
      case (#nonDecreasing) {};
      case _ Runs.straighten(array, compare, 0 : Nat32, len, direction);
    };

    if (len == size) return;

    if (size >= 64) {
      // A kept run is in order now; a short one keeps its direction.
      Pieces.sortPieces(array, size, compare, len, if (len < longRun) direction else #nonDecreasing, longRun);
      return;
    };

    // Below 64 elements only the run at the start is kept: sort the rest and
    // merge the two.
    let rest : Nat32 = size -% len;
    // min(rest, max(len, rest / 2)).
    let bufferSize : Nat32 = if (len >= rest) rest else if (len > rest / 2) len else rest / 2;
    let buffer = Prim.Array_init(nat(bufferSize), array[0]);

    if (rest > 8) {
      Merge.mergeSortInPlace(array, buffer, compare, len, size);
    } else if (rest > 1) {
      InsertionSort.insertionSortSmall(array, array, compare, len, rest);
    };

    Merge.mergeRuns(array, buffer, compare, 0 : Nat32, len, size);
  };

  // Sorts array[0, size) in place and leaves the rest of the array as it is:
  // insertion sort up to 8 elements, the merge sort alone up to noScanSize,
  // naturalSort above. Iter.sort passes the number of elements it collected
  // into an array that can be larger.
  public func sortInPlace<T>(array : [var T], size : Nat32, compare : (T, T) -> Order.Order) {
    if (size <= 1) return;

    if (size <= 8) {
      InsertionSort.insertionSortSmall(array, array, compare, 0 : Nat32, size);
      return;
    };

    if (size <= noScanSize) {
      Merge.mergeSortWhole(array, size, compare);
      return;
    };

    naturalSort(array, size, compare, 0 : Nat32);
  };

  // Sorts an immutable array into a new one. A sorted array is returned as
  // it is, which is safe because it is immutable, and a strictly descending
  // one is returned reversed; neither needs a mutable copy. Any other array
  // is copied and sorted in place.
  public func sortArray<T>(array : [T], compare : (T, T) -> Order.Order) : [T] {
    let size : Nat32 = Prim.natToNat32(array.size());

    if (size <= 1) return array;

    if (size <= noScanSize) return sortSmallArray(array, size, compare);

    let (len, direction) = Runs.startRun(array, compare, size);

    if (len == size) {
      switch direction {
        case (#nonDecreasing) return array;
        case (#decreasing) {
          let last = nat(size -% 1);
          return Prim.Array_tabulate(nat(size), func i = array[last - i]);
        };
        case (#nonIncreasingTies) {};
      };
    };

    // A descending run with ties that is too short to keep (longRun in
    // naturalSort, from 64 elements on) is copied as it is: reversing it
    // would move its last group of equal elements away from the run that
    // follows, which the group can start. naturalSort would pass such a run
    // on to sortPieces.
    if (size >= 64) switch direction {
      case (#nonIncreasingTies) {
        let longRun : Nat32 = if (size < 256) 32 else size / 8;

        if (len < longRun) {
          let dest = Runs.copyStartRun(array, compare, size, 1 : Nat32, #nonDecreasing);
          Pieces.sortPieces(dest, size, compare, len, direction, longRun);
          return Prim.Array_tabulate(nat(size), func i = dest[i]);
        };
      };
      case _ {};
    };

    let dest = Runs.copyStartRun(array, compare, size, len, direction);
    naturalSort(dest, size, compare, len);
    Prim.Array_tabulate(nat(size), func i = dest[i]);
  };
};
