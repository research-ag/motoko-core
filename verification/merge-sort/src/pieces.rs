//! `module Pieces` of MergeSort.mo: sorting around the runs that are kept.
use crate::cost::*;
use crate::insertion::*;
use crate::merge::*;
use crate::runs::*;
use crate::spec::*;
use vstd::prelude::*;

verus! {

pub const STRETCH_BIT: u32 = 0x8000_0000;

pub const LENGTH_MASK: u32 = 0x7fff_ffff;

/// The length in an entry of `lengths`, without the stretch bit.
pub open spec fn plen(e: u32) -> int {
    if e >= 0x8000_0000 {
        e - 0x8000_0000
    } else {
        e as int
    }
}

/// Where piece `i` starts.
pub open spec fn offs(l: Seq<u32>, i: int) -> int
    decreases i,
{
    if i <= 0 {
        0
    } else {
        offs(l, i - 1) + plen(l[i - 1])
    }
}

/// Piece `i` is not empty, and it is sorted unless it is marked a stretch.
pub open spec fn good_at<T, C: Compare<T>>(c: C, a: Seq<T>, l: Seq<u32>, i: int) -> bool {
    &&& plen(l[i]) > 0
    &&& l[i] < 0x8000_0000 && consistent::<T, C>(c) ==> sorted(
        c,
        a.subrange(offs(l, i), offs(l, i) + plen(l[i])),
    )
}

pub open spec fn good<T, C: Compare<T>>(c: C, a: Seq<T>, l: Seq<u32>, lo: int, hi: int) -> bool {
    forall|i: int| lo <= i < hi ==> #[trigger] good_at(c, a, l, i)
}

/// Some piece in [lo, hi) has at least `big` elements.
pub open spec fn has_big(l: Seq<u32>, lo: int, hi: int, big: int) -> bool {
    exists|i: int| lo <= i < hi && plen(#[trigger] l[i]) >= big
}

proof fn offs_mono(l: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        0 <= offs(l, i) <= offs(l, j),
    decreases j,
{
    if i < j {
        offs_mono(l, i, j - 1);
    } else if i > 0 {
        offs_mono(l, i - 1, j - 1);
    }
}

proof fn offs_same(l: Seq<u32>, m: Seq<u32>, i: int)
    requires
        forall|j: int| 0 <= j < i ==> plen(#[trigger] l[j]) == plen(m[j]),
    ensures
        offs(l, i) == offs(m, i),
    decreases i,
{
    if i > 0 {
        offs_same(l, m, i - 1);
        assert(plen(l[i - 1]) == plen(m[i - 1]));
    }
}

/// Pieces outside a changed range stay good.
proof fn good_keep<T, C: Compare<T>>(
    c: C,
    a: Seq<T>,
    b: Seq<T>,
    l: Seq<u32>,
    m: Seq<u32>,
    lo: int,
    hi: int,
    x: int,
    y: int,
)
    requires
        0 <= lo,
        good(c, a, l, lo, hi),
        frame(a, b, x, y),
        forall|j: int| 0 <= j < hi ==> plen(#[trigger] l[j]) == plen(m[j]),
        forall|j: int| lo <= j < hi ==> #[trigger] l[j] == m[j],
        lo < hi ==> offs(l, hi) <= a.len(),
        lo < hi ==> offs(l, hi) <= x || y <= offs(l, lo),
    ensures
        good(c, b, m, lo, hi),
{
    assert forall|i: int| lo <= i < hi implies #[trigger] good_at(c, b, m, i) by {
        assert(good_at(c, a, l, i));
        assert(l[i] == m[i]);
        offs_same(l, m, i);
        offs_mono(l, lo, i);
        offs_mono(l, i + 1, hi);
        let (p, q) = (offs(l, i), offs(l, i) + plen(l[i]));
        assert(b.subrange(p, q) =~= a.subrange(p, q));
    }
}

/// Writes entry `n` after `n` good pieces.
proof fn good_push<T, C: Compare<T>>(c: C, a: Seq<T>, l: Seq<u32>, n: int, e: u32)
    requires
        0 <= n < l.len(),
        good(c, a, l, 0, n),
        offs(l, n) <= a.len(),
        plen(e) > 0,
        e < 0x8000_0000 && consistent::<T, C>(c) ==> sorted(
            c,
            a.subrange(offs(l, n), offs(l, n) + plen(e)),
        ),
    ensures
        good(c, a, l.update(n, e), 0, n + 1),
        offs(l.update(n, e), n) == offs(l, n),
        offs(l.update(n, e), n + 1) == offs(l, n) + plen(e),
{
    let m = l.update(n, e);
    offs_same(l, m, n);
    good_keep(c, a, a, l, m, 0, n, a.len() as int, a.len() as int);
    assert(good_at(c, a, m, n));
}

/// Two different pieces fit in the whole together.
proof fn two_fit(l: Seq<u32>, i: int, j: int, n: int)
    requires
        0 <= i < j < n,
    ensures
        plen(l[i]) + plen(l[j]) <= offs(l, n),
{
    offs_mono(l, 0, i);
    offs_mono(l, i + 1, j);
    offs_mono(l, j + 1, n);
}

/// `kept` runs of at least `long_run` elements fit, so there is room for them.
proof fn kept_bound(kept: int, long_run: int, size: int)
    requires
        long_run > 0,
        kept * long_run <= size,
    ensures
        kept <= size / long_run,
{
    vstd::arithmetic::div_mod::lemma_div_is_ordered(kept * long_run, size, long_run);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(kept, long_run);
    assert(kept * long_run == long_run * kept) by (nonlinear_arith);
}

fn find_pieces<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    compare: &C,
    size: u32,
    long_run: u32,
    first_start: u32,
    first_len: u32,
    lengths: &mut Vec<u32>,
    meter: &mut Meter,
) -> (r: u32)
    requires
        9 <= long_run <= size <= old(array).len(),
        size < 0x8000_0000,
        first_len >= long_run,
        first_start + first_len <= size,
        old(lengths).len() == 2 * (size as int / long_run as int) + 1,
        consistent::<T, C>(*compare) ==> sorted(
            *compare,
            old(array)@.subrange(first_start as int, first_start + first_len),
        ),
    ensures
        final(lengths).len() == old(lengths).len(),
        1 <= r <= final(lengths).len(),
        offs(final(lengths)@, r as int) == size,
        good(*compare, final(array)@, final(lengths)@, 0, r as int),
        frame(old(array)@, final(array)@, 0, size as int),
        rel(*compare, final(array)@.subrange(0, size as int), old(array)@.subrange(0, size as int)),
        old(meter).calls() <= final(meter).calls() <= old(meter).calls() + 3 * (size - (first_start + first_len)),
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 8 * size + 1,
{
    meter.tick();
    let mut start: u32 = first_start;
    let mut len: u32 = first_len;
    let mut count: u32 = 0;
    let mut end: u32 = 0;
    let ghost mut kept: int = 0;
    let ghost c = *compare;
    proof {
        rel_refl(c, array@.subrange(0, size as int));
        assert(0 <= size as int / long_run as int <= size as int) by (nonlinear_arith)
            requires
                long_run >= 1,
                size >= 0,
        ;
    }

    while len > 0
        invariant
            old(meter).calls() <= meter.calls() <= old(meter).calls() + 3 * (start + len - (first_start + first_len)),
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 7 * (start + len) + 3 * kept,
            9 * kept <= end,
            c == *compare,
            9 <= long_run <= size <= array.len(),
            size < 0x8000_0000,
            lengths.len() == old(lengths).len(),
            lengths.len() == 2 * (size as int / long_run as int) + 1,
            size as int / long_run as int <= size,
            len > 0 ==> len >= long_run,
            end <= start,
            start + len <= size,
            0 <= kept <= size as int / long_run as int,
            kept * long_run <= end,
            count <= 2 * kept,
            len == 0 ==> count >= 1,
            offs(lengths@, count as int) == end,
            good(c, array@, lengths@, 0, count as int),
            consistent::<T, C>(c) ==> sorted(c, array@.subrange(start as int, start + len)),
            frame(old(array)@, array@, 0, size as int),
            rel(c, array@.subrange(0, size as int), old(array)@.subrange(0, size as int)),
        decreases size - end,
    {
        meter.tick();
        proof {
            assert((kept + 1) * long_run == kept * long_run + long_run) by (nonlinear_arith);
            kept_bound(kept + 1, long_run as int, size as int);
        }
        if start > end {
            let gap: u32 = start - end;
            assert(gap < 0x8000_0000 ==> (gap | 0x8000_0000) == add(gap, 0x8000_0000)) by (bit_vector);
            proof { good_push(c, array@, lengths@, count as int, gap | STRETCH_BIT); }
            lengths.set(count as usize, (start - end) | STRETCH_BIT);
            count += 1;
        }
        proof { good_push(c, array@, lengths@, count as int, len); }
        lengths.set(count as usize, len);
        count += 1;
        end = start + len;
        proof { kept = kept + 1; }
        let ghost a1 = array@;
        proof {
            // An empty range is a run.
            assert(is_run(c, a1.subrange(end as int, end + 0), Direction::NonDecreasing));
        }
        let (next_start, next_len) = next_run(
            array,
            compare,
            size,
            long_run,
            end,
            0,
            Direction::NonDecreasing,
            meter,
        );
        proof {
            let (x, y) = (next_start as int, next_start + next_len);
            good_keep(c, a1, array@, lengths@, lengths@, 0, count as int, x, y);
            rel_widen(c, a1, array@, x, y, 0, size as int);
            rel_trans(
                c,
                array@.subrange(0, size as int),
                a1.subrange(0, size as int),
                old(array)@.subrange(0, size as int),
            );
        }
        start = next_start;
        len = next_len;
    }

    if size > end {
        let gap: u32 = size - end;
        assert(gap < 0x8000_0000 ==> (gap | 0x8000_0000) == add(gap, 0x8000_0000)) by (bit_vector);
        proof { good_push(c, array@, lengths@, count as int, gap | STRETCH_BIT); }
        lengths.set(count as usize, (size - end) | STRETCH_BIT);
        count += 1;
    }
    count
}

fn sort_stretches<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    buffer: &mut Vec<T>,
    compare: &C,
    lengths: &mut Vec<u32>,
    count: u32,
    meter: &mut Meter,
)
    requires
        count <= old(lengths).len(),
        offs(old(lengths)@, count as int) <= old(array).len(),
        offs(old(lengths)@, count as int) < 0x8000_0000,
        good(*compare, old(array)@, old(lengths)@, 0, count as int),
        // The buffer holds half of every stretch.
        forall|i: int|
            0 <= i < count && #[trigger] old(lengths)@[i] >= 0x8000_0000 ==> plen(old(lengths)@[i]) / 2
                <= old(buffer).len(),
    ensures
        final(buffer).len() == old(buffer).len(),
        final(lengths).len() == old(lengths).len(),
        forall|i: int| 0 <= i < count ==> #[trigger] final(lengths)@[i] == plen(old(lengths)@[i]),
        good(*compare, final(array)@, final(lengths)@, 0, count as int),
        frame(old(array)@, final(array)@, 0, offs(old(lengths)@, count as int)),
        rel(
            *compare,
            final(array)@.subrange(0, offs(old(lengths)@, count as int)),
            old(array)@.subrange(0, offs(old(lengths)@, count as int)),
        ),
        old(meter).calls() <= final(meter).calls(),
        2 * final(meter).calls() <= 2 * old(meter).calls() + sort_calls2(offs(old(lengths)@, count as int), clog(offs(old(lengths)@, count as int))),
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 1 + count + sort_steps(offs(old(lengths)@, count as int), clog(offs(old(lengths)@, count as int))),
{
    meter.tick();
    let piece_count: u32 = count;
    let mut from: u32 = 0;
    let mut piece: u32 = 0;
    let ghost c = *compare;
    let ghost l0 = lengths@;
    let ghost size = offs(l0, count as int);
    proof {
        rel_refl(c, array@.subrange(0, size));
        offs_mono(l0, 0, count as int);
        sort_cost_add(0, 0, clog(size));
    }

    while piece < piece_count
        invariant
            old(meter).calls() <= meter.calls(),
            2 * meter.calls() <= 2 * old(meter).calls() + sort_calls2(from as int, clog(size)),
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + piece + sort_steps(from as int, clog(size)),
            c == *compare,
            l0 == old(lengths)@,
            size == offs(l0, count as int),
            0 <= size <= array.len(),
            size < 0x8000_0000,
            piece <= piece_count == count <= lengths.len(),
            lengths.len() == l0.len(),
            buffer.len() == old(buffer).len(),
            from == offs(l0, piece as int),
            forall|i: int| 0 <= i < piece ==> #[trigger] lengths@[i] == plen(l0[i]),
            forall|i: int| piece <= i < l0.len() ==> #[trigger] lengths@[i] == l0[i],
            forall|i: int|
                0 <= i < count && #[trigger] l0[i] >= 0x8000_0000 ==> plen(l0[i]) / 2 <= buffer.len(),
            good(c, array@, lengths@, 0, count as int),
            frame(old(array)@, array@, 0, size),
            rel(c, array@.subrange(0, size), old(array)@.subrange(0, size)),
        decreases piece_count - piece,
    {
        meter.tick();
        let entry: u32 = lengths[piece as usize];
        let len: u32 = entry & LENGTH_MASK;
        assert(entry & 0x7fff_ffff == (if entry >= 0x8000_0000 {
            sub(entry, 0x8000_0000)
        } else {
            entry
        })) by (bit_vector);
        let ghost n = piece as int;
        proof {
            assert(entry == l0[n]);
            assert(len == plen(entry));
            assert(good_at(c, array@, lengths@, n));
            offs_mono(l0, n + 1, count as int);
            // A stretch costs what the merge sort costs on it, with the
            // logarithm of the whole array.
            clog_mono(len as int, size);
            sort_cost_mono(len as int, clog(len as int), clog(size));
            sort_cost_add(from as int, len as int, clog(size));
            if 2 <= len <= 8 {
                leaf_cost(len as int);
            }
        }

        if entry > LENGTH_MASK {
            let ghost a1 = array@;
            let ghost l1 = lengths@;
            let ghost (x, y) = (from as int, from + len);
            if len > 8 {
                merge_sort_in_place(array, buffer, compare, from, from + len, meter);
            } else if len > 1 {
                insertion_sort_small(array, compare, from, len, meter);
            } else {
                proof { rel_refl(c, a1.subrange(x, y)); }
            }

            lengths.set(piece as usize, len);
            proof {
                let l2 = lengths@;
                assert forall|i: int| 0 <= i < l1.len() implies plen(#[trigger] l1[i]) == plen(l2[i]) by {}
                assert forall|i: int| 0 <= i < l1.len() implies plen(#[trigger] l1[i]) == plen(l0[i]) by {
                    if i < n {
                        assert(l1[i] == plen(l0[i]));
                    }
                }
                offs_same(l1, l0, n);
                offs_same(l1, l0, n + 1);
                offs_same(l1, l0, count as int);
                offs_same(l1, l2, n);
                assert(good(c, a1, l1, 0, n));
                assert(good(c, a1, l1, n + 1, count as int));
                offs_mono(l1, n, count as int);
                good_keep(c, a1, array@, l1, l2, 0, n, x, y);
                good_keep(c, a1, array@, l1, l2, n + 1, count as int, x, y);
                assert(good_at(c, array@, l2, n));
                assert forall|i: int| 0 <= i < count implies #[trigger] good_at(c, array@, l2, i) by {}
                rel_widen(c, a1, array@, x, y, 0, size);
                rel_trans(
                    c,
                    array@.subrange(0, size),
                    a1.subrange(0, size),
                    old(array)@.subrange(0, size),
                );
            }
        }
        from += len;
        piece += 1;
    }
}

fn merge_pieces<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    buffer: &mut Vec<T>,
    compare: &C,
    lengths: &mut Vec<u32>,
    pieces: u32,
    meter: &mut Meter,
    Ghost(size): Ghost<int>,
    Ghost(longest): Ghost<int>,
)
    requires
        1 <= pieces <= old(lengths).len(),
        pieces < 0x8000_0000,
        size == offs(old(lengths)@, pieces as int),
        size <= old(array).len(),
        size < 0x8000_0000,
        forall|i: int| 0 <= i < pieces ==> #[trigger] old(lengths)@[i] < 0x8000_0000,
        good(*compare, old(array)@, old(lengths)@, 0, pieces as int),
        // The buffer holds the shorter side of every merge.
        has_big(old(lengths)@, 0, pieces as int, longest),
        old(buffer).len() >= size / 2 || old(buffer).len() >= size - longest,
    ensures
        frame(old(array)@, final(array)@, 0, size),
        rel(*compare, final(array)@.subrange(0, size), old(array)@.subrange(0, size)),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(0, size)),
        // Every round moves each element at most once.
        old(meter).calls() <= final(meter).calls() <= old(meter).calls() + size * clog(pieces as int),
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 1 + 6 * (size * clog(pieces as int)),
{
    meter.tick();
    let mut count: u32 = pieces;
    let ghost c = *compare;
    let ghost mut rounds: int = 0;
    proof {
        rel_refl(c, array@.subrange(0, size));
        offs_mono(lengths@, 0, pieces as int);
        assert(size * 0 == 0);
    }

    while count > 1
        invariant
            0 <= rounds,
            rounds + clog(count as int) == clog(pieces as int),
            old(meter).calls() <= meter.calls() <= old(meter).calls() + size * rounds,
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 6 * (size * rounds),
            c == *compare,
            1 <= count <= lengths.len(),
            count < 0x8000_0000,
            size == offs(lengths@, count as int),
            size <= array.len(),
            size < 0x8000_0000,
            forall|i: int| 0 <= i < count ==> #[trigger] lengths@[i] < 0x8000_0000,
            good(c, array@, lengths@, 0, count as int),
            has_big(lengths@, 0, count as int, longest),
            buffer.len() >= size / 2 || buffer.len() >= size - longest,
            frame(old(array)@, array@, 0, size),
            rel(c, array@.subrange(0, size), old(array)@.subrange(0, size)),
        decreases count,
    {
        meter.tick();
        let ghost (calls, steps) = (meter.calls(), meter.steps());
        let mut read: u32 = 0;
        let mut written: u32 = 0;
        let mut from: u32 = 0;
        // `lengths` at the start of the round.
        let ghost src = lengths@;

        while read < count
            invariant
                calls <= meter.calls() <= calls + from,
                steps <= meter.steps() <= steps + 5 * from,
                c == *compare,
                1 < count <= lengths.len(),
                count < 0x8000_0000,
                lengths.len() == src.len(),
                read <= count + 1,
                read == 2 * written,
                read == count + 1 ==> from == size,
                read <= count ==> from == offs(src, read as int),
                from == offs(lengths@, written as int),
                size == offs(src, count as int),
                size <= array.len(),
                size < 0x8000_0000,
                forall|i: int| read <= i < count ==> #[trigger] lengths@[i] == src[i],
                forall|i: int| 0 <= i < count ==> #[trigger] src[i] < 0x8000_0000,
                forall|i: int| 0 <= i < written ==> #[trigger] lengths@[i] < 0x8000_0000,
                good(c, array@, lengths@, 0, written as int),
                good(c, array@, src, read as int, count as int),
                has_big(lengths@, 0, written as int, longest) || has_big(
                    src,
                    read as int,
                    count as int,
                    longest,
                ),
                buffer.len() >= size / 2 || buffer.len() >= size - longest,
                frame(old(array)@, array@, 0, size),
                rel(c, array@.subrange(0, size), old(array)@.subrange(0, size)),
            decreases count + 1 - read,
        {
            meter.tick();
            let mut len: u32 = lengths[read as usize];
            let ghost (r, w) = (read as int, written as int);
            let ghost l1 = lengths@;
            let ghost a1 = array@;
            let ghost next = if r + 2 <= count { r + 2 } else { r + 1 };
            proof {
                assert(l1[r] == src[r]);
                assert(good_at(c, a1, src, r));
                offs_mono(src, r + 1, count as int);
                rel_refl(c, a1.subrange(from as int, from + len));
            }

            if read + 1 < count {
                let mid: u32 = from + len;
                let next_len: u32 = lengths[(read + 1) as usize];
                proof {
                    assert(l1[r + 1] == src[r + 1]);
                    assert(good_at(c, a1, src, r + 1));
                    offs_mono(src, r + 2, count as int);
                    let (a, b) = (len as int, next_len as int);
                    assert(offs(src, r + 2) == from + a + b);
                    // The shorter side fits next to the longest piece.
                    if has_big(l1, 0, w, longest) {
                        let k = choose|k: int| 0 <= k < w && plen(#[trigger] l1[k]) >= longest;
                        offs_mono(l1, 0, k);
                        offs_mono(l1, k + 1, w);
                        assert(a + b <= size - longest);
                    } else {
                        let k = choose|k: int| r <= k < count && plen(#[trigger] src[k]) >= longest;
                        if k == r {
                            two_fit(src, r, r + 1, count as int);
                        } else {
                            two_fit(src, r, k, count as int);
                            if k != r + 1 {
                                two_fit(src, r + 1, k, count as int);
                            }
                        }
                    }
                }

                merge_runs(array, buffer, compare, from, mid, mid + next_len, meter);

                len += next_len;
            }
            proof {
                let (x, y) = (from as int, from + len);
                assert(offs(src, next) == y);
                rel_widen(c, a1, array@, x, y, 0, size);
                rel_trans(
                    c,
                    array@.subrange(0, size),
                    a1.subrange(0, size),
                    old(array)@.subrange(0, size),
                );
                good_keep(c, a1, array@, l1, l1, 0, w, x, y);
                assert(good(c, a1, src, next, count as int));
                good_keep(c, a1, array@, src, src, next, count as int, x, y);
                good_push(c, array@, l1, w, len);
                let l2 = l1.update(w, len);
                if has_big(l1, 0, w, longest) {
                    let k = choose|k: int| 0 <= k < w && plen(#[trigger] l1[k]) >= longest;
                    assert(plen(l2[k]) >= longest);
                } else {
                    let k = choose|k: int| r <= k < count && plen(#[trigger] src[k]) >= longest;
                    if k < next {
                        assert(plen(l2[w]) >= longest);
                    }
                }
            }

            lengths.set(written as usize, len);
            from += len;
            read += 2;
            written += 1;
        }

        proof {
            assert(good_at(c, array@, lengths@, 0));
            offs_mono(lengths@, 1, written as int);
            assert(offs(lengths@, 1) == offs(lengths@, 0) + plen(lengths@[0]));
            assert(from == size && size >= 1);
            assert(written == (count + 1) / 2);
            assert(size * (rounds + 1) == size * rounds + size) by (nonlinear_arith);
            rounds = rounds + 1;
        }
        count = written;
    }
    proof {
        assert(good_at(c, array@, lengths@, 0));
        clog_mono(count as int, 1);
        assert(offs(lengths@, 1) == offs(lengths@, 0) + plen(lengths@[0]));
    }
}

pub fn sort_pieces<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    size: u32,
    compare: &C,
    first_run: u32,
    first_direction: Direction,
    long_run: u32,
    meter: &mut Meter,
)
    requires
        64 <= size <= old(array).len(),
        size < 0x8000_0000,
        first_run < size,
        9 <= long_run <= size,
        size as int / long_run as int <= 31,
        first_direction is NonDecreasing || first_run >= 2,
        is_run(*compare, old(array)@.subrange(0, first_run as int), first_direction),
    ensures
        frame(old(array)@, final(array)@, 0, size as int),
        rel(*compare, final(array)@.subrange(0, size as int), old(array)@.subrange(0, size as int)),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(0, size as int)),
        old(meter).calls() <= final(meter).calls(),
        2 * (final(meter).calls() + first_run) <= 2 * old(meter).calls() + sort_calls2(size as int, clog(size as int)) + 18 * size,
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + sort_steps(size as int, clog(size as int)) + 56 * size,
{
    meter.tick();
    if size >= STRETCH_BIT {
        // Proved unreachable: `size` is below 2^31.
        panic!("MergeSort: cannot sort 2^31 or more elements");
    }
    let ghost c = *compare;
    let ghost n = size as int;
    let ghost a0 = array@;
    let (first_start, first_len) = next_run(
        array,
        compare,
        size,
        long_run,
        0,
        first_run,
        first_direction,
        meter,
    );

    if first_len == 0 {
        merge_sort_whole(array, size, compare, meter);
        return;
    }
    let ghost a1 = array@;
    proof {
        rel_widen(c, a0, a1, first_start as int, first_start + first_len, 0, n);
        assert(0 <= size as int / long_run as int <= size as int / 9) by (nonlinear_arith)
            requires
                long_run >= 9,
                size >= 0,
        ;
    }
    let max_pieces: usize = (2 * (size / long_run) + 1) as usize;
    let mut lengths: Vec<u32> = meter.new_vec(0u32, max_pieces);
    let count = find_pieces(
        array,
        compare,
        size,
        long_run,
        first_start,
        first_len,
        &mut lengths,
        meter,
    );
    let ghost steps2 = meter.steps();
    let ghost calls2 = meter.calls();
    let ghost a2 = array@;
    let ghost l = lengths@;

    let mut longest: u32 = 0;
    let mut stretch_need: u32 = 0;
    let mut piece: u32 = 0;

    while piece < count
        invariant
            meter.calls() == calls2,
            meter.steps() == steps2 + piece,
            piece <= count <= lengths.len(),
            count >= 1,
            l == lengths@,
            size == offs(l, count as int),
            piece == 0 ==> longest == 0,
            piece > 0 ==> has_big(l, 0, piece as int, longest as int),
            longest <= size,
            stretch_need <= size / 2,
            forall|i: int|
                0 <= i < piece && #[trigger] l[i] >= 0x8000_0000 ==> plen(l[i]) / 2 <= stretch_need,
        decreases count - piece,
    {
        meter.tick();
        let entry: u32 = lengths[piece as usize];
        let len: u32 = entry & LENGTH_MASK;
        assert(entry & 0x7fff_ffff == (if entry >= 0x8000_0000 {
            sub(entry, 0x8000_0000)
        } else {
            entry
        })) by (bit_vector);
        proof {
            assert(plen(l[piece as int]) == len);
            offs_mono(l, 0, piece as int);
            offs_mono(l, piece + 1, count as int);
        }

        let ghost longest0 = longest;
        if len > longest {
            longest = len;
        }
        proof {
            if len > longest0 || piece == 0 {
                assert(has_big(l, 0, piece + 1, longest as int)) by {
                    assert(plen(l[piece as int]) >= longest);
                }
            } else {
                let k = choose|k: int| 0 <= k < piece && plen(#[trigger] l[k]) >= longest0;
                assert(plen(l[k]) >= longest);
            }
        }
        if entry > LENGTH_MASK && len / 2 > stretch_need {
            stretch_need = len / 2;
        }
        piece += 1;
    }

    let merge_need: u32 = if size - longest < size / 2 {
        size - longest
    } else {
        size / 2
    };
    let buffer_size: u32 = if stretch_need > merge_need {
        stretch_need
    } else {
        merge_need
    };
    let mut buffer = meter.new_vec(array[0], buffer_size as usize);

    sort_stretches(array, &mut buffer, compare, &mut lengths, count, meter);
    let ghost a3 = array@;
    let ghost steps3 = meter.steps();
    proof {
        let k = choose|k: int| 0 <= k < count && plen(#[trigger] l[k]) >= longest;
        assert(plen(lengths@[k]) == plen(l[k]));
        assert forall|i: int| 0 <= i < count implies plen(#[trigger] l[i]) == plen(lengths@[i]) by {
            assert(lengths@[i] == plen(l[i]));
        }
        offs_same(l, lengths@, count as int);
    }
    proof {
        // At most 63 pieces, so at most 6 rounds.
        clog_mono(count as int, 64);
        assert(clog(64) == 6) by (compute);
        assert(0 <= n * clog(count as int) <= n * 6) by (nonlinear_arith)
            requires
                0 <= clog(count as int) <= 6,
                n >= 0,
        ;
    }
    merge_pieces(
        array,
        &mut buffer,
        compare,
        &mut lengths,
        count,
        meter,
        Ghost(size as int),
        Ghost(longest as int),
    );
    proof {
        assert(steps2 <= old(meter).steps() + 15 * n + 67);
        assert(steps3 <= steps2 + 127 + n / 2 + sort_steps(n, clog(n)));
        assert(meter.steps() <= steps3 + 1 + 36 * n);
        rel_trans(c, a2.subrange(0, n), a1.subrange(0, n), a0.subrange(0, n));
        rel_trans(c, a3.subrange(0, n), a2.subrange(0, n), a0.subrange(0, n));
        rel_trans(c, array@.subrange(0, n), a3.subrange(0, n), a0.subrange(0, n));
    }
}

} // verus!
