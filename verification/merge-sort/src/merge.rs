//! `module Merge` of MergeSort.mo: the merges and the top-down merge sort.
use crate::cost::*;
use crate::insertion::*;
use crate::spec::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

broadcast use crate::spec::answer;

/// A merge from the front, half done: `out` is written, `lo` and `hi` are the
/// unread rests of the two sides, and `base` is both sides at the start.
#[verifier::opaque]
pub open spec fn front<T, C: Compare<T>>(c: C, out: Seq<T>, lo: Seq<T>, hi: Seq<T>, base: Seq<T>) -> bool {
    &&& rel(c, out + lo + hi, base)
    &&& consistent::<T, C>(c) ==> sorted(c, out + lo) && sorted(c, out + hi)
}

/// The same for a merge from the back.
#[verifier::opaque]
pub open spec fn back<T, C: Compare<T>>(c: C, lo: Seq<T>, hi: Seq<T>, out: Seq<T>, base: Seq<T>) -> bool {
    &&& rel(c, lo + hi + out, base)
    &&& consistent::<T, C>(c) ==> sorted(c, lo + out) && sorted(c, hi + out)
}

proof fn front_init<T, C: Compare<T>>(c: C, lo: Seq<T>, hi: Seq<T>)
    requires
        consistent::<T, C>(c) ==> sorted(c, lo) && sorted(c, hi),
    ensures
        front(c, Seq::empty(), lo, hi, lo + hi),
{
    reveal(front);
    let e = Seq::<T>::empty();
    assert(e + lo =~= lo);
    assert(e + hi =~= hi);
    rel_refl(c, lo + hi);
}

/// The front of the low side goes out: it is not greater than the high front.
proof fn front_low<T, C: Compare<T>>(c: C, out: Seq<T>, lo: Seq<T>, hi: Seq<T>, base: Seq<T>)
    requires
        front(c, out, lo, hi, base),
        lo.len() > 0,
        consistent::<T, C>(c) && hi.len() > 0 ==> c.le(lo[0], hi[0]),
    ensures
        front(c, out.push(lo[0]), lo.subrange(1, lo.len() as int), hi, base),
{
    reveal(front);
    let out2 = out.push(lo[0]);
    let lo2 = lo.subrange(1, lo.len() as int);
    assert(out2 + lo2 =~= out + lo);
    if consistent::<T, C>(c) {
        let s = out2 + hi;
        assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] c.le(s[i], s[j]) by {
            let n = out.len() as int;
            if j < n {
                assert(c.le((out + lo)[i], (out + lo)[j]));
            } else if j == n {
                assert(c.le((out + lo)[i], (out + lo)[n]));
            } else if i == n {
                if j > n + 1 {
                    assert(c.le((out + hi)[n], (out + hi)[j - 1]));
                    trans(c, lo[0], hi[0], hi[j - n - 1]);
                }
            } else if i < n {
                assert(c.le((out + hi)[i], (out + hi)[j - 1]));
            } else {
                assert(c.le((out + hi)[i - 1], (out + hi)[j - 1]));
            }
        }
    }
}

/// The front of the high side goes out: it is less than the low front.
proof fn front_high<T, C: Compare<T>>(c: C, out: Seq<T>, lo: Seq<T>, hi: Seq<T>, base: Seq<T>)
    requires
        front(c, out, lo, hi, base),
        lo.len() > 0,
        hi.len() > 0,
        consistent::<T, C>(c) ==> !c.le(lo[0], hi[0]),
    ensures
        front(c, out.push(hi[0]), lo, hi.subrange(1, hi.len() as int), base),
{
    reveal(front);
    let h = hi[0];
    let one = seq![h];
    let out2 = out.push(h);
    let hi2 = hi.subrange(1, hi.len() as int);
    let n = out.len() as int;
    assert(out2 + hi2 =~= out + hi);
    if consistent::<T, C>(c) {
        assert forall|j: int| 0 <= j < lo.len() implies !c.le(#[trigger] lo[j], h) && c.le(h, lo[j]) by {
            total(c, h, lo[j]);
            if j > 0 {
                assert(c.le((out + lo)[n], (out + lo)[n + j]));
            }
            if c.le(lo[j], h) {
                if j > 0 {
                    trans(c, lo[0], lo[j], h);
                }
            }
        }
        let s = out2 + lo;
        assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] c.le(s[i], s[j]) by {
            if j <= n {
                assert(c.le((out + hi)[i], (out + hi)[j]));
            } else if i == n {
                assert(s[j] == lo[j - n - 1]);
            } else if i < n {
                assert(c.le((out + lo)[i], (out + lo)[j - 1]));
            } else {
                assert(c.le((out + lo)[i - 1], (out + lo)[j - 1]));
            }
        }
    }
    rel_swap(c, one, lo);
    rel_refl(c, out);
    rel_refl(c, hi2);
    rel_add(c, out, out, one + lo, lo + one);
    rel_add(c, out + (one + lo), out + (lo + one), hi2, hi2);
    assert(out + (one + lo) + hi2 =~= out2 + lo + hi2);
    assert(out + (lo + one) + hi2 =~= out + lo + hi);
    rel_trans(c, out2 + lo + hi2, out + lo + hi, base);
}

/// One side is used up: what is left of the other is in order after `out`.
proof fn front_done<T, C: Compare<T>>(c: C, out: Seq<T>, lo: Seq<T>, hi: Seq<T>, base: Seq<T>)
    requires
        front(c, out, lo, hi, base),
        lo.len() == 0 || hi.len() == 0,
    ensures
        rel(c, out + lo + hi, base),
        consistent::<T, C>(c) ==> sorted(c, out + lo + hi),
{
    reveal(front);
    if lo.len() == 0 {
        assert(out + lo + hi =~= out + hi);
    } else {
        assert(out + lo + hi =~= out + lo);
    }
}

proof fn back_init<T, C: Compare<T>>(c: C, lo: Seq<T>, hi: Seq<T>)
    requires
        consistent::<T, C>(c) ==> sorted(c, lo) && sorted(c, hi),
    ensures
        back(c, lo, hi, Seq::empty(), lo + hi),
{
    reveal(back);
    let e = Seq::<T>::empty();
    assert(lo + e =~= lo);
    assert(hi + e =~= hi);
    assert(lo + hi + e =~= lo + hi);
    rel_refl(c, lo + hi);
}

/// The back of the high side goes out: it is not less than the low back.
proof fn back_high<T, C: Compare<T>>(c: C, lo: Seq<T>, hi: Seq<T>, out: Seq<T>, base: Seq<T>)
    requires
        back(c, lo, hi, out, base),
        hi.len() > 0,
        consistent::<T, C>(c) && lo.len() > 0 ==> c.le(lo.last(), hi.last()),
    ensures
        back(c, lo, hi.drop_last(), seq![hi.last()] + out, base),
{
    reveal(back);
    let h = hi.last();
    let out2 = seq![h] + out;
    let hi2 = hi.drop_last();
    assert(hi2 + out2 =~= hi + out);
    assert(lo + hi2 + out2 =~= lo + hi + out);
    if consistent::<T, C>(c) {
        let s = lo + out2;
        let n = lo.len() as int;
        let m = hi.len() as int;
        assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] c.le(s[i], s[j]) by {
            if j < n {
                assert(c.le((lo + out)[i], (lo + out)[j]));
            } else if j == n {
                if i < n - 1 {
                    assert(c.le((lo + out)[i], (lo + out)[n - 1]));
                    trans(c, lo[i], lo.last(), h);
                }
            } else if i == n {
                assert(c.le((hi + out)[m - 1], (hi + out)[m + j - n - 1]));
            } else if i < n {
                assert(c.le((lo + out)[i], (lo + out)[j - 1]));
            } else {
                assert(c.le((lo + out)[i - 1], (lo + out)[j - 1]));
            }
        }
    }
}

/// The back of the low side goes out: it is greater than the high back.
proof fn back_low<T, C: Compare<T>>(c: C, lo: Seq<T>, hi: Seq<T>, out: Seq<T>, base: Seq<T>)
    requires
        back(c, lo, hi, out, base),
        lo.len() > 0,
        hi.len() > 0,
        consistent::<T, C>(c) ==> !c.le(lo.last(), hi.last()),
    ensures
        back(c, lo.drop_last(), hi, seq![lo.last()] + out, base),
{
    reveal(back);
    let l = lo.last();
    let one = seq![l];
    let out2 = one + out;
    let lo2 = lo.drop_last();
    let n = hi.len() as int;
    assert(lo2 + out2 =~= lo + out);
    if consistent::<T, C>(c) {
        assert forall|j: int| 0 <= j < hi.len() implies !c.le(l, #[trigger] hi[j]) && c.le(hi[j], l) by {
            total(c, l, hi[j]);
            if j < n - 1 {
                assert(c.le((hi + out)[j], (hi + out)[n - 1]));
                if c.le(l, hi[j]) {
                    trans(c, l, hi[j], hi.last());
                }
            }
        }
        let s = hi + out2;
        let m = lo.len() as int;
        assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] c.le(s[i], s[j]) by {
            if j < n {
                assert(c.le((hi + out)[i], (hi + out)[j]));
            } else if j == n {
                assert(s[i] == hi[i]);
            } else if i == n {
                assert(c.le((lo + out)[m - 1], (lo + out)[m + j - n - 1]));
            } else if i < n {
                assert(c.le((hi + out)[i], (hi + out)[j - 1]));
            } else {
                assert(c.le((hi + out)[i - 1], (hi + out)[j - 1]));
            }
        }
    }
    rel_swap(c, hi, one);
    rel_refl(c, lo2);
    rel_refl(c, out);
    rel_add(c, lo2, lo2, hi + one, one + hi);
    rel_add(c, lo2 + (hi + one), lo2 + (one + hi), out, out);
    assert(lo2 + (hi + one) + out =~= lo2 + hi + out2);
    assert(lo2 + (one + hi) + out =~= lo + hi + out);
    rel_trans(c, lo2 + hi + out2, lo + hi + out, base);
}

proof fn back_done<T, C: Compare<T>>(c: C, lo: Seq<T>, hi: Seq<T>, out: Seq<T>, base: Seq<T>)
    requires
        back(c, lo, hi, out, base),
        lo.len() == 0 || hi.len() == 0,
    ensures
        rel(c, lo + hi + out, base),
        consistent::<T, C>(c) ==> sorted(c, lo + hi + out),
{
    reveal(back);
    if lo.len() == 0 {
        assert(lo + hi + out =~= hi + out);
    } else {
        assert(lo + hi + out =~= lo + out);
    }
}

fn merge_into_buffer<T: Copy, C: Compare<T>>(
    array: &Vec<T>,
    buffer: &mut Vec<T>,
    compare: &C,
    from: u32,
    mid: u32,
    size: u32,
    offset: u32,
    meter: &mut Meter,
)
    requires
        from < mid < from + size,
        mid <= array.len(),
        offset + size <= old(buffer).len(),
        offset + size <= u32::MAX,
        consistent::<T, C>(*compare) ==> sorted(*compare, array@.subrange(from as int, mid as int))
            && sorted(*compare, old(buffer)@.subrange(offset + (mid - from), offset + size)),
    ensures
        frame(old(buffer)@, final(buffer)@, offset as int, offset + size),
        rel(
            *compare,
            final(buffer)@.subrange(offset as int, offset + size),
            array@.subrange(from as int, mid as int) + old(buffer)@.subrange(offset + (mid - from), offset + size),
        ),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(buffer)@.subrange(offset as int, offset + size)),
        old(meter).calls() <= final(meter).calls() <= old(meter).calls() + size - 1,
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 2 * size + 1,
{
    meter.tick();
    let low_len: u32 = mid - from;
    let low_end: u32 = mid;
    let mut pos: u32 = offset;
    let mut low: u32 = from;
    let mut high: u32 = offset + low_len;
    let high_end: u32 = offset + size;
    let mut low_elem = array[low as usize];
    let mut high_elem = buffer[high as usize];

    let ghost lo0 = array@.subrange(from as int, mid as int);
    let ghost hi0 = buffer@.subrange(high as int, high_end as int);
    let ghost base = lo0 + hi0;
    proof {
        front_init(*compare, lo0, hi0);
        assert(buffer@.subrange(offset as int, pos as int) =~= Seq::empty());
    }

    loop
        invariant_except_break
            old(meter).calls() <= meter.calls() <= old(meter).calls() + (pos - offset),
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 2 * (pos - offset),
            low < low_end,
            high < high_end,
            low_elem == array@[low as int],
            high_elem == buffer@[high as int],
            front(
                *compare,
                buffer@.subrange(offset as int, pos as int),
                array@.subrange(low as int, low_end as int),
                buffer@.subrange(high as int, high_end as int),
                base,
            ),
        invariant
            from <= low <= low_end == mid <= array.len(),
            high <= high_end == offset + size <= buffer.len(),
            pos == offset + (low - from) + (high - offset - low_len),
            low_len == mid - from,
            offset + low_len <= high,
            frame(old(buffer)@, buffer@, offset as int, offset + size),
        ensures
            old(meter).calls() <= meter.calls() <= old(meter).calls() + size - 1,
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 2 * size,
            rel(*compare, buffer@.subrange(offset as int, high_end as int), base),
            consistent::<T, C>(*compare) ==> sorted(*compare, buffer@.subrange(offset as int, high_end as int)),
        decreases (low_end - low) + (high_end - high),
    {
        meter.tick();
        let ghost b0 = buffer@;
        let ghost out = b0.subrange(offset as int, pos as int);
        let ghost lo = array@.subrange(low as int, low_end as int);
        let ghost hi = b0.subrange(high as int, high_end as int);
        match meter.compare(compare, high_elem, low_elem) {
            Ordering::Less => {
                proof { front_high(*compare, out, lo, hi, base); }
                buffer.set(pos as usize, high_elem);
                high += 1;
                pos += 1;
                proof {
                    assert(buffer@.subrange(offset as int, pos as int) =~= out.push(hi[0]));
                    assert(buffer@.subrange(high as int, high_end as int) =~= hi.subrange(1, hi.len() as int));
                }

                if high == high_end {
                    while low < low_end
                        invariant
                            old(meter).calls() <= meter.calls() <= old(meter).calls() + size - 1,
                            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 2 * (pos - offset),
                            from <= low <= low_end == mid <= array.len(),
                            high == high_end == offset + size <= buffer.len(),
                            pos == offset + (low - from) + (high - offset - low_len),
                            low_len == mid - from,
                            offset + low_len <= high,
                            frame(old(buffer)@, buffer@, offset as int, offset + size),
                            front(
                                *compare,
                                buffer@.subrange(offset as int, pos as int),
                                array@.subrange(low as int, low_end as int),
                                buffer@.subrange(high as int, high_end as int),
                                base,
                            ),
                        decreases low_end - low,
                    {
                        meter.tick();
                        let ghost out = buffer@.subrange(offset as int, pos as int);
                        let ghost lo = array@.subrange(low as int, low_end as int);
                        let ghost hi = buffer@.subrange(high as int, high_end as int);
                        proof { front_low(*compare, out, lo, hi, base); }
                        buffer.set(pos as usize, array[low as usize]);
                        low += 1;
                        pos += 1;
                        proof {
                            assert(buffer@.subrange(offset as int, pos as int) =~= out.push(lo[0]));
                            assert(array@.subrange(low as int, low_end as int) =~= lo.subrange(1, lo.len() as int));
                            assert(buffer@.subrange(high as int, high_end as int) =~= hi);
                        }
                    }
                    proof {
                        let o = buffer@.subrange(offset as int, pos as int);
                        let l = array@.subrange(low as int, low_end as int);
                        let h = buffer@.subrange(high as int, high_end as int);
                        front_done(*compare, o, l, h, base);
                        assert(o + l + h =~= buffer@.subrange(offset as int, high_end as int));
                    }
                    break;
                }
                high_elem = buffer[high as usize];
            },
            _ => {
                proof { front_low(*compare, out, lo, hi, base); }
                buffer.set(pos as usize, low_elem);
                low += 1;
                pos += 1;
                proof {
                    assert(buffer@.subrange(offset as int, pos as int) =~= out.push(lo[0]));
                    assert(array@.subrange(low as int, low_end as int) =~= lo.subrange(1, lo.len() as int));
                    assert(buffer@.subrange(high as int, high_end as int) =~= hi);
                }

                if low == low_end {
                    proof {
                        let o = buffer@.subrange(offset as int, pos as int);
                        let l = array@.subrange(low as int, low_end as int);
                        front_done(*compare, o, l, hi, base);
                        assert(o + l + hi =~= buffer@.subrange(offset as int, high_end as int));
                    }
                    break;
                }
                low_elem = array[low as usize];
            },
        }
    }
}

fn merge_from_buffer<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    buffer: &Vec<T>,
    compare: &C,
    from: u32,
    mid: u32,
    to: u32,
    meter: &mut Meter,
)
    requires
        from < mid < to <= old(array).len(),
        mid - from <= buffer.len(),
        consistent::<T, C>(*compare) ==> sorted(*compare, buffer@.subrange(0, mid - from))
            && sorted(*compare, old(array)@.subrange(mid as int, to as int)),
    ensures
        frame(old(array)@, final(array)@, from as int, to as int),
        rel(
            *compare,
            final(array)@.subrange(from as int, to as int),
            buffer@.subrange(0, mid - from) + old(array)@.subrange(mid as int, to as int),
        ),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(from as int, to as int)),
        old(meter).calls() <= final(meter).calls() <= old(meter).calls() + (to - from) - 1,
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 2 * (to - from) + 1,
{
    meter.tick();
    let low_len: u32 = mid - from;
    let high_end: u32 = to;
    let mut pos: u32 = from;
    let mut low: u32 = 0;
    let mut high: u32 = mid;
    let mut low_elem = buffer[low as usize];
    let mut high_elem = array[high as usize];

    let ghost lo0 = buffer@.subrange(0, low_len as int);
    let ghost hi0 = array@.subrange(mid as int, to as int);
    let ghost base = lo0 + hi0;
    proof {
        front_init(*compare, lo0, hi0);
        assert(array@.subrange(from as int, pos as int) =~= Seq::empty());
    }

    loop
        invariant_except_break
            old(meter).calls() <= meter.calls() <= old(meter).calls() + (pos - from),
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 2 * (pos - from),
            low < low_len,
            high < high_end,
            low_elem == buffer@[low as int],
            high_elem == array@[high as int],
            front(
                *compare,
                array@.subrange(from as int, pos as int),
                buffer@.subrange(low as int, low_len as int),
                array@.subrange(high as int, high_end as int),
                base,
            ),
        invariant
            from < mid <= high <= high_end == to <= array.len(),
            low <= low_len == mid - from <= buffer.len(),
            pos == from + low + (high - mid),
            frame(old(array)@, array@, from as int, to as int),
        ensures
            old(meter).calls() <= meter.calls() <= old(meter).calls() + (to - from) - 1,
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 2 * (to - from),
            rel(*compare, array@.subrange(from as int, to as int), base),
            consistent::<T, C>(*compare) ==> sorted(*compare, array@.subrange(from as int, to as int)),
        decreases (low_len - low) + (high_end - high),
    {
        meter.tick();
        let ghost a0 = array@;
        let ghost out = a0.subrange(from as int, pos as int);
        let ghost lo = buffer@.subrange(low as int, low_len as int);
        let ghost hi = a0.subrange(high as int, high_end as int);
        match meter.compare(compare, high_elem, low_elem) {
            Ordering::Less => {
                proof { front_high(*compare, out, lo, hi, base); }
                array.set(pos as usize, high_elem);
                high += 1;
                pos += 1;
                proof {
                    assert(array@.subrange(from as int, pos as int) =~= out.push(hi[0]));
                    assert(array@.subrange(high as int, high_end as int) =~= hi.subrange(1, hi.len() as int));
                }

                if high == high_end {
                    while low < low_len
                        invariant
                            old(meter).calls() <= meter.calls() <= old(meter).calls() + (to - from) - 1,
                            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 2 * (pos - from),
                            from < mid <= high == high_end == to <= array.len(),
                            low <= low_len == mid - from <= buffer.len(),
                            pos == from + low + (high - mid),
                            frame(old(array)@, array@, from as int, to as int),
                            front(
                                *compare,
                                array@.subrange(from as int, pos as int),
                                buffer@.subrange(low as int, low_len as int),
                                array@.subrange(high as int, high_end as int),
                                base,
                            ),
                        decreases low_len - low,
                    {
                        meter.tick();
                        let ghost out = array@.subrange(from as int, pos as int);
                        let ghost lo = buffer@.subrange(low as int, low_len as int);
                        let ghost hi = array@.subrange(high as int, high_end as int);
                        proof { front_low(*compare, out, lo, hi, base); }
                        array.set(pos as usize, buffer[low as usize]);
                        low += 1;
                        pos += 1;
                        proof {
                            assert(array@.subrange(from as int, pos as int) =~= out.push(lo[0]));
                            assert(buffer@.subrange(low as int, low_len as int) =~= lo.subrange(1, lo.len() as int));
                            assert(array@.subrange(high as int, high_end as int) =~= hi);
                        }
                    }
                    proof {
                        let o = array@.subrange(from as int, pos as int);
                        let l = buffer@.subrange(low as int, low_len as int);
                        let h = array@.subrange(high as int, high_end as int);
                        front_done(*compare, o, l, h, base);
                        assert(o + l + h =~= array@.subrange(from as int, to as int));
                    }
                    break;
                }
                high_elem = array[high as usize];
            },
            _ => {
                proof { front_low(*compare, out, lo, hi, base); }
                array.set(pos as usize, low_elem);
                low += 1;
                pos += 1;
                proof {
                    assert(array@.subrange(from as int, pos as int) =~= out.push(lo[0]));
                    assert(buffer@.subrange(low as int, low_len as int) =~= lo.subrange(1, lo.len() as int));
                    assert(array@.subrange(high as int, high_end as int) =~= hi);
                }

                if low == low_len {
                    proof {
                        let o = array@.subrange(from as int, pos as int);
                        let l = buffer@.subrange(low as int, low_len as int);
                        front_done(*compare, o, l, hi, base);
                        assert(o + l + hi =~= array@.subrange(from as int, to as int));
                    }
                    break;
                }
                low_elem = buffer[low as usize];
            },
        }
    }
}

/// The two sides are in order already.
proof fn in_order<T, C: Compare<T>>(c: C, lo: Seq<T>, hi: Seq<T>)
    requires
        consistent::<T, C>(c),
        sorted(c, lo),
        sorted(c, hi),
        lo.len() > 0,
        hi.len() > 0,
        c.le(lo.last(), hi[0]),
    ensures
        sorted(c, lo + hi),
{
    let s = lo + hi;
    let n = lo.len() as int;
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] c.le(s[i], s[j]) by {
        if j < n {
            assert(c.le(lo[i], lo[j]));
        } else if i >= n {
            assert(c.le(hi[i - n], hi[j - n]));
        } else {
            if i < n - 1 {
                assert(c.le(lo[i], lo[n - 1]));
                trans(c, lo[i], lo.last(), hi[0]);
            }
            if j > n {
                assert(c.le(hi[0], hi[j - n]));
                trans(c, lo[i], hi[0], hi[j - n]);
            }
        }
    }
}

pub fn merge_runs<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    buffer: &mut Vec<T>,
    compare: &C,
    from: u32,
    mid: u32,
    to: u32,
    meter: &mut Meter,
)
    requires
        from < mid < to <= old(array).len(),
        // The buffer holds the shorter side.
        mid - from <= old(buffer).len() || to - mid <= old(buffer).len(),
        mid - from <= to - mid ==> mid - from <= old(buffer).len(),
        mid - from > to - mid ==> to - mid <= old(buffer).len(),
        consistent::<T, C>(*compare) ==> sorted(*compare, old(array)@.subrange(from as int, mid as int))
            && sorted(*compare, old(array)@.subrange(mid as int, to as int)),
    ensures
        final(buffer).len() == old(buffer).len(),
        frame(old(array)@, final(array)@, from as int, to as int),
        rel(
            *compare,
            final(array)@.subrange(from as int, to as int),
            old(array)@.subrange(from as int, to as int),
        ),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(from as int, to as int)),
        old(meter).calls() <= final(meter).calls() <= old(meter).calls() + (to - from),
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 4 * (to - from),
{
    meter.tick();
    let ghost lo0 = array@.subrange(from as int, mid as int);
    let ghost hi0 = array@.subrange(mid as int, to as int);
    let ghost base = lo0 + hi0;
    assert(base =~= array@.subrange(from as int, to as int));

    match meter.compare(compare, array[mid as usize], array[(mid - 1) as usize]) {
        Ordering::Less => {},
        _ => {
            proof {
                rel_refl(*compare, base);
                if consistent::<T, C>(*compare) {
                    in_order(*compare, lo0, hi0);
                }
            }
            return;
        },
    }

    let low_start: u32 = from;
    let low_len: u32 = mid - from;
    let high_len: u32 = to - mid;

    if low_len <= high_len {
        let mut i: u32 = 0;

        while i < low_len
            invariant
                meter.calls() == old(meter).calls() + 1,
                meter.steps() == old(meter).steps() + 2 + i,
                i <= low_len == mid - from <= buffer.len(),
                low_start == from,
                from < mid < to <= array.len(),
                buffer.len() == old(buffer).len(),
                forall|k: int| 0 <= k < i ==> #[trigger] buffer@[k] == array@[from + k],
            decreases low_len - i,
        {
            meter.tick();
            buffer.set(i as usize, array[(low_start + i) as usize]);
            i += 1;
        }

        assert(buffer@.subrange(0, low_len as int) =~= lo0);
        merge_from_buffer(array, buffer, compare, from, mid, to, meter);
        return;
    }
    let high_start: u32 = mid;
    let mut i: u32 = 0;

    while i < high_len
        invariant
            meter.calls() == old(meter).calls() + 1,
            meter.steps() == old(meter).steps() + 2 + i,
            i <= high_len == to - mid <= buffer.len(),
            high_start == mid,
            from < mid < to <= array.len(),
            buffer.len() == old(buffer).len(),
            forall|k: int| 0 <= k < i ==> #[trigger] buffer@[k] == array@[mid + k],
        decreases high_len - i,
    {
        meter.tick();
        buffer.set(i as usize, array[(high_start + i) as usize]);
        i += 1;
    }

    let mut low: u32 = high_start - 1;
    let mut high: u32 = high_len - 1;
    let mut pos: u32 = to;
    let mut low_elem = array[low as usize];
    let mut high_elem = buffer[high as usize];

    proof {
        assert(buffer@.subrange(0, high_len as int) =~= hi0);
        assert(array@.subrange(to as int, to as int) =~= Seq::empty());
        back_init(*compare, lo0, hi0);
    }

    'l: loop
        invariant_except_break
            old(meter).calls() <= meter.calls() <= old(meter).calls() + 1 + (to - pos),
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 2 + high_len + 2 * (to - pos),
            low_elem == array@[low as int],
            high_elem == buffer@[high as int],
            pos == low + high + 2,
            back(
                *compare,
                array@.subrange(from as int, low + 1),
                buffer@.subrange(0, high + 1),
                array@.subrange(pos as int, to as int),
                base,
            ),
        invariant
            from == low_start <= low < mid < to <= array.len(),
            high < high_len == to - mid <= buffer.len(),
            buffer.len() == old(buffer).len(),
            frame(old(array)@, array@, from as int, to as int),
        ensures
            old(meter).calls() <= meter.calls() <= old(meter).calls() + (to - from),
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 2 + high_len + 2 * (to - from),
            rel(*compare, array@.subrange(from as int, to as int), base),
            consistent::<T, C>(*compare) ==> sorted(*compare, array@.subrange(from as int, to as int)),
        decreases low + high,
    {
        meter.tick();
        let ghost lo = array@.subrange(from as int, low + 1);
        let ghost hi = buffer@.subrange(0, high + 1);
        let ghost out = array@.subrange(pos as int, to as int);
        pos -= 1;

        match meter.compare(compare, high_elem, low_elem) {
            Ordering::Less => {
                proof { back_low(*compare, lo, hi, out, base); }
                array.set(pos as usize, low_elem);
                proof {
                    assert(array@.subrange(pos as int, to as int) =~= seq![lo.last()] + out);
                    assert(array@.subrange(from as int, low as int) =~= lo.drop_last());
                }

                if low == low_start {
                    assert(lo.drop_last() =~= Seq::empty());
                    loop
                        invariant
                            old(meter).calls() <= meter.calls() <= old(meter).calls() + (to - from),
                            old(meter).steps() <= meter.steps() <= old(meter).steps() + 2 + high_len + 2 * (to - (low_start + high + 1)),
                            from == low_start < mid < to <= array.len(),
                            high < high_len == to - mid <= buffer.len(),
                            buffer.len() == old(buffer).len(),
                            frame(old(array)@, array@, from as int, to as int),
                            low == low_start,
                            low_start + high + 1 < to,
                            back(
                                *compare,
                                Seq::empty(),
                                buffer@.subrange(0, high + 1),
                                array@.subrange(low_start + high + 1, to as int),
                                base,
                            ),
                        decreases high,
                    {
                        meter.tick();
                        let ghost hi = buffer@.subrange(0, high + 1);
                        let ghost out = array@.subrange(low_start + high + 1, to as int);
                        proof { back_high(*compare, Seq::empty(), hi, out, base); }
                        array.set((low_start + high) as usize, buffer[high as usize]);
                        proof {
                            assert(array@.subrange(low_start + high, to as int) =~= seq![hi.last()] + out);
                            assert(buffer@.subrange(0, high as int) =~= hi.drop_last());
                        }

                        if high == 0 {
                            proof {
                                let e = Seq::<T>::empty();
                                let o = array@.subrange(from as int, to as int);
                                back_done(*compare, e, hi.drop_last(), o, base);
                                assert(e + hi.drop_last() + o =~= o);
                            }
                            break 'l;
                        }
                        high -= 1;
                    }
                }
                low -= 1;
                low_elem = array[low as usize];
            },
            _ => {
                proof { back_high(*compare, lo, hi, out, base); }
                array.set(pos as usize, high_elem);
                proof {
                    assert(array@.subrange(pos as int, to as int) =~= seq![hi.last()] + out);
                    assert(buffer@.subrange(0, high as int) =~= hi.drop_last());
                    assert(array@.subrange(from as int, low + 1) =~= lo);
                }

                if high == 0 {
                    proof {
                        let o = array@.subrange(pos as int, to as int);
                        back_done(*compare, lo, hi.drop_last(), o, base);
                        assert(lo + hi.drop_last() + o =~= array@.subrange(from as int, to as int));
                    }
                    break;
                }
                high -= 1;
                high_elem = buffer[high as usize];
            },
        }
    }
}

fn merge_sort_to_buffer<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    buffer: &mut Vec<T>,
    compare: &C,
    from: u32,
    to: u32,
    offset: u32,
    meter: &mut Meter,
)
    requires
        from + 4 <= to <= old(array).len(),
        offset + (to - from) <= old(buffer).len(),
        offset + (to - from) <= u32::MAX,
    ensures
        final(buffer).len() == old(buffer).len(),
        frame(old(array)@, final(array)@, from as int, to as int),
        rel(
            *compare,
            final(buffer)@.subrange(offset as int, offset + (to - from)),
            old(array)@.subrange(from as int, to as int),
        ),
        consistent::<T, C>(*compare) ==> sorted(
            *compare,
            final(buffer)@.subrange(offset as int, offset + (to - from)),
        ),
        old(meter).calls() <= final(meter).calls(),
        old(meter).steps() <= final(meter).steps(),
        2 * final(meter).calls() <= 2 * old(meter).calls() + sort_calls2(to - from, clog(to - from)),
        final(meter).steps() <= old(meter).steps() + sort_steps(to - from, clog(to - from)) - 2,
    decreases to - from,
{
    meter.tick();
    let size: u32 = to - from;

    if size <= 8 {
        proof { leaf_cost(size as int); }
        insertion_sort_small_move(array, buffer, compare, from, size, offset, meter);
        return;
    }
    let half: u32 = size / 2;
    let mid: u32 = from + half;
    proof { split_cost(size as int); }
    let ghost a0 = array@;
    merge_sort_in_place(array, buffer, compare, from, mid, meter);
    let ghost a1 = array@;
    merge_sort_to_buffer(array, buffer, compare, mid, to, offset + half, meter);
    let ghost lo = array@.subrange(from as int, mid as int);
    let ghost hi = buffer@.subrange(offset + half, offset + size);
    proof {
        assert(lo =~= a1.subrange(from as int, mid as int));
        assert(a1.subrange(mid as int, to as int) =~= a0.subrange(mid as int, to as int));
        rel_add(
            *compare,
            lo,
            a0.subrange(from as int, mid as int),
            hi,
            a0.subrange(mid as int, to as int),
        );
        assert(a0.subrange(from as int, mid as int) + a0.subrange(mid as int, to as int) =~= a0.subrange(
            from as int,
            to as int,
        ));
    }
    merge_into_buffer(array, buffer, compare, from, mid, size, offset, meter);
    proof {
        rel_trans(
            *compare,
            buffer@.subrange(offset as int, offset + size),
            lo + hi,
            a0.subrange(from as int, to as int),
        );
    }
}

pub fn merge_sort_in_place<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    buffer: &mut Vec<T>,
    compare: &C,
    from: u32,
    to: u32,
    meter: &mut Meter,
)
    requires
        from + 4 <= to <= old(array).len(),
        // Up to 8 elements the buffer is not used.
        to - from > 8 ==> (to - from) / 2 <= old(buffer).len(),
    ensures
        final(buffer).len() == old(buffer).len(),
        frame(old(array)@, final(array)@, from as int, to as int),
        rel(
            *compare,
            final(array)@.subrange(from as int, to as int),
            old(array)@.subrange(from as int, to as int),
        ),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(from as int, to as int)),
        old(meter).calls() <= final(meter).calls(),
        old(meter).steps() <= final(meter).steps(),
        2 * final(meter).calls() <= 2 * old(meter).calls() + sort_calls2(to - from, clog(to - from)),
        final(meter).steps() <= old(meter).steps() + sort_steps(to - from, clog(to - from)) - 2,
    decreases to - from,
{
    meter.tick();
    let size: u32 = to - from;

    if size <= 8 {
        proof { leaf_cost(size as int); }
        insertion_sort_small(array, compare, from, size, meter);
        return;
    }
    let mid: u32 = from + size / 2;
    proof { split_cost(size as int); }
    let ghost a0 = array@;
    merge_sort_in_place(array, buffer, compare, mid, to, meter);
    let ghost a1 = array@;
    merge_sort_to_buffer(array, buffer, compare, from, mid, 0, meter);
    let ghost a2 = array@;
    let ghost lo = buffer@.subrange(0, mid - from);
    let ghost hi = a2.subrange(mid as int, to as int);
    proof {
        assert(hi =~= a1.subrange(mid as int, to as int));
        assert(a1.subrange(from as int, mid as int) =~= a0.subrange(from as int, mid as int));
        rel_add(
            *compare,
            lo,
            a0.subrange(from as int, mid as int),
            hi,
            a0.subrange(mid as int, to as int),
        );
        assert(a0.subrange(from as int, mid as int) + a0.subrange(mid as int, to as int) =~= a0.subrange(
            from as int,
            to as int,
        ));
    }
    merge_from_buffer(array, buffer, compare, from, mid, to, meter);
    proof {
        rel_trans(
            *compare,
            array@.subrange(from as int, to as int),
            lo + hi,
            a0.subrange(from as int, to as int),
        );
    }
}

pub fn merge_sort_whole<T: Copy, C: Compare<T>>(array: &mut Vec<T>, size: u32, compare: &C, meter: &mut Meter)
    requires
        4 <= size <= old(array).len(),
    ensures
        frame(old(array)@, final(array)@, 0, size as int),
        rel(*compare, final(array)@.subrange(0, size as int), old(array)@.subrange(0, size as int)),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(0, size as int)),
        old(meter).calls() <= final(meter).calls(),
        old(meter).steps() <= final(meter).steps(),
        2 * final(meter).calls() <= 2 * old(meter).calls() + sort_calls2(size as int, clog(size as int)),
        final(meter).steps() <= old(meter).steps() + sort_steps(size as int, clog(size as int)) + size,
{
    meter.tick();
    let mut buffer = meter.new_vec(array[0], (size / 2) as usize);
    merge_sort_in_place(array, &mut buffer, compare, 0, size, meter);
}

} // verus!
