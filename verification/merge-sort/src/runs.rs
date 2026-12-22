//! `module Runs` of MergeSort.mo: finding runs and straightening them.
use crate::cost::*;
use crate::spec::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

broadcast use crate::spec::answer;

#[derive(Clone, Copy)]
pub enum Direction {
    NonDecreasing,
    Decreasing,
    NonIncreasingTies,
}

pub open spec fn non_increasing<T, C: Compare<T>>(c: C, s: Seq<T>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> c.le(#[trigger] s[j], #[trigger] s[i])
}

pub open spec fn decreasing<T, C: Compare<T>>(c: C, s: Seq<T>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> !c.le(#[trigger] s[i], #[trigger] s[j])
}

/// `s` is a run of direction `d`.
pub open spec fn is_run<T, C: Compare<T>>(c: C, s: Seq<T>, d: Direction) -> bool {
    consistent::<T, C>(c) ==> match d {
        Direction::NonDecreasing => sorted(c, s),
        Direction::Decreasing => decreasing(c, s),
        Direction::NonIncreasingTies => non_increasing(c, s),
    }
}

/// All elements of `s` are ties.
pub open spec fn is_flat<T, C: Compare<T>>(c: C, s: Seq<T>) -> bool {
    consistent::<T, C>(c) ==> sorted(c, s) && non_increasing(c, s)
}

/// `s` with the range [from, to) in reverse order and the rest unchanged.
pub open spec fn reversed<T>(s: Seq<T>, from: int, to: int) -> Seq<T> {
    Seq::new(s.len(), |i: int| if from <= i < to { s[from + to - 1 - i] } else { s[i] })
}

proof fn push_up<T, C: Compare<T>>(c: C, s: Seq<T>, x: T)
    requires
        consistent::<T, C>(c),
        sorted(c, s),
        s.len() > 0 ==> c.le(s.last(), x),
    ensures
        sorted(c, s.push(x)),
{
    let t = s.push(x);
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies #[trigger] c.le(t[i], t[j]) by {
        if j < s.len() {
            assert(c.le(s[i], s[j]));
        } else if i < s.len() - 1 {
            assert(c.le(s[i], s[s.len() - 1]));
            trans(c, s[i], s.last(), x);
        }
    }
}

proof fn push_down<T, C: Compare<T>>(c: C, s: Seq<T>, x: T)
    requires
        consistent::<T, C>(c),
        non_increasing(c, s),
        s.len() > 0 ==> c.le(x, s.last()),
    ensures
        non_increasing(c, s.push(x)),
{
    let t = s.push(x);
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies c.le(#[trigger] t[j], #[trigger] t[i]) by {
        if j < s.len() {
            assert(c.le(s[j], s[i]));
        } else if i < s.len() - 1 {
            assert(c.le(s[s.len() - 1], s[i]));
            trans(c, x, s.last(), s[i]);
        }
    }
}

proof fn push_strictly_down<T, C: Compare<T>>(c: C, s: Seq<T>, x: T)
    requires
        consistent::<T, C>(c),
        decreasing(c, s),
        s.len() > 0 ==> !c.le(s.last(), x),
    ensures
        decreasing(c, s.push(x)),
{
    let t = s.push(x);
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies !c.le(#[trigger] t[i], #[trigger] t[j]) by {
        if j < s.len() {
            assert(!c.le(s[i], s[j]));
        } else if i < s.len() - 1 {
            assert(!c.le(s[i], s[s.len() - 1]));
            if c.le(s[i], x) {
                total(c, s.last(), x);
                trans(c, s[i], x, s.last());
            }
        }
    }
}

proof fn decreasing_is_non_increasing<T, C: Compare<T>>(c: C, s: Seq<T>)
    requires
        consistent::<T, C>(c),
        decreasing(c, s),
    ensures
        non_increasing(c, s),
{
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies c.le(#[trigger] s[j], #[trigger] s[i]) by {
        total(c, s[i], s[j]);
        assert(!c.le(s[i], s[j]));
    }
}

/// Reversing a strictly decreasing run moves no two ties past each other.
proof fn rev_decreasing<T, C: Compare<T>>(c: C, s: Seq<T>)
    requires
        consistent::<T, C>(c) ==> decreasing(c, s),
    ensures
        rel(c, rev(s), s),
        consistent::<T, C>(c) ==> sorted(c, rev(s)),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(rev(s) =~= s);
        rel_refl(c, s);
    } else {
        let one = seq![s[0]];
        let t = s.subrange(1, s.len() as int);
        assert(s =~= one + t);
        assert(rev(s) =~= rev(t) + one);
        rev_decreasing(c, t);
        rel_refl(c, one);
        rel_add(c, rev(t), t, one, one);
        rel_swap(c, t, one);
        rel_trans(c, rev(s), t + one, s);
        if consistent::<T, C>(c) {
            decreasing_is_non_increasing(c, s);
            rev_non_increasing(c, s);
        }
    }
}

proof fn rev_non_increasing<T, C: Compare<T>>(c: C, s: Seq<T>)
    requires
        non_increasing(c, s),
    ensures
        sorted(c, rev(s)),
{
    let r = rev(s);
    assert forall|i: int, j: int| 0 <= i < j < r.len() implies #[trigger] c.le(r[i], r[j]) by {
        let (a, b) = (s.len() - 1 - j, s.len() - 1 - i);
        assert(c.le(s[b], s[a]));
    }
}

fn reverse<T: Copy>(array: &mut Vec<T>, from: u32, to: u32, meter: &mut Meter)
    requires
        from + 2 <= to <= old(array).len(),
    ensures
        final(array)@ =~= reversed(old(array)@, from as int, to as int),
        old(meter).calls() <= final(meter).calls() <= old(meter).calls(),
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 1 + (to - from) / 2,
{
    meter.tick();
    let mut left: u32 = from;
    let mut right: u32 = to - 1;

    while left < right
        invariant
            meter.calls() == old(meter).calls(),
            meter.steps() == old(meter).steps() + 1 + (left - from),
            from + 2 <= to <= array.len(),
            array.len() == old(array).len(),
            from <= left <= right + 1,
            left + right == from + to - 1,
            forall|i: int|
                0 <= i < array.len() ==> #[trigger] array@[i] == (if from <= i < left || right < i < to {
                    old(array)@[from + to - 1 - i]
                } else {
                    old(array)@[i]
                }),
        decreases right + 1 - left,
    {
        meter.tick();
        let t = array[left as usize];
        array.set(left as usize, array[right as usize]);
        array.set(right as usize, t);
        left += 1;
        right -= 1;
    }
}

/// One group [g, k) of the reversed run `r` is turned back. `d` is what
/// became of r[0, g).
proof fn group_step<T, C: Compare<T>>(c: C, r: Seq<T>, d: Seq<T>, g: int, k: int)
    requires
        0 <= g < k <= r.len(),
        rel(c, d, rev(r.subrange(0, g))),
        consistent::<T, C>(c) ==> sorted(c, r),
        consistent::<T, C>(c) && g > 0 ==> !c.le(r[g], r[g - 1]),
    ensures
        rel(c, d + rev(r.subrange(g, k)), rev(r.subrange(0, k))),
{
    let a = rev(r.subrange(0, g));
    let b = rev(r.subrange(g, k));
    if consistent::<T, C>(c) {
        assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() implies !eqv(
            c,
            #[trigger] a[i],
            #[trigger] b[j],
        ) by {
            let (x, y) = (g - 1 - i, k - 1 - j);
            assert(a[i] == r[x] && b[j] == r[y]);
            if c.le(r[y], r[x]) {
                if g < y {
                    assert(c.le(r[g], r[y]));
                    trans(c, r[g], r[y], r[x]);
                }
                if x < g - 1 {
                    assert(c.le(r[x], r[g - 1]));
                    trans(c, r[g], r[x], r[g - 1]);
                }
            }
        }
    }
    rel_refl(c, b);
    rel_add(c, d, a, b, b);
    rel_swap(c, a, b);
    rel_trans(c, d + b, a + b, b + a);
    assert(b + a =~= rev(r.subrange(0, k)));
}

/// `s` and `r` tie at every position, so one is sorted if the other is.
#[verifier::opaque]
pub open spec fn same_keys<T, C: Compare<T>>(c: C, s: Seq<T>, r: Seq<T>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> eqv(c, #[trigger] s[i], r[i])
}

proof fn same_keys_sorted<T, C: Compare<T>>(c: C, s: Seq<T>, r: Seq<T>)
    requires
        consistent::<T, C>(c),
        s.len() == r.len(),
        same_keys(c, s, r, s.len() as int),
        sorted(c, r),
    ensures
        sorted(c, s),
{
    reveal(same_keys);
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] c.le(s[i], s[j]) by {
        assert(eqv(c, s[i], r[i]) && eqv(c, s[j], r[j]));
        assert(c.le(r[i], r[j]));
        trans(c, s[i], r[i], r[j]);
        trans(c, s[i], r[j], s[j]);
    }
}

/// The elements of a group that was reversed still tie with the ones before.
proof fn group_keys<T, C: Compare<T>>(c: C, r: Seq<T>, g: int, k: int)
    requires
        consistent::<T, C>(c),
        0 <= g < k <= r.len(),
        sorted(c, r),
        forall|i: int| g <= i < k ==> c.le(#[trigger] r[i], r[g]),
    ensures
        forall|i: int| g <= i < k ==> eqv(c, r[g + k - 1 - i], #[trigger] r[i]),
{
    assert forall|i: int| g <= i < k implies eqv(c, r[g + k - 1 - i], #[trigger] r[i]) by {
        let j = g + k - 1 - i;
        assert(c.le(r[i], r[g]) && c.le(r[j], r[g]));
        total(c, r[g], r[g]);
        if g < i {
            assert(c.le(r[g], r[i]));
        }
        if g < j {
            assert(c.le(r[g], r[j]));
        }
        trans(c, r[i], r[g], r[j]);
        trans(c, r[j], r[g], r[i]);
    }
}

/// Turning the group [g, k) back keeps the keys of all of [0, k).
proof fn keys_step<T, C: Compare<T>>(c: C, r: Seq<T>, s1: Seq<T>, s2: Seq<T>, g: int, k: int)
    requires
        consistent::<T, C>(c),
        0 <= g < k <= r.len(),
        s1.len() == r.len(),
        s2.len() == r.len(),
        sorted(c, r),
        forall|i: int| g <= i < k ==> c.le(#[trigger] r[i], r[g]),
        same_keys(c, s1, r, g),
        forall|i: int| 0 <= i < g ==> #[trigger] s2[i] == s1[i],
        forall|i: int| g <= i < k ==> #[trigger] s2[i] == r[g + k - 1 - i],
    ensures
        same_keys(c, s2, r, k),
{
    reveal(same_keys);
    group_keys(c, r, g, k);
    assert forall|i: int| 0 <= i < k implies eqv(c, #[trigger] s2[i], r[i]) by {
        if i < g {
            assert(eqv(c, s1[i], r[i]));
        } else {
            assert(eqv(c, r[g + k - 1 - i], r[i]));
        }
    }
}

fn restore_ties<T: Copy, C: Compare<T>>(array: &mut Vec<T>, compare: &C, from: u32, to: u32, meter: &mut Meter)
    requires
        from < to <= old(array).len(),
        consistent::<T, C>(*compare) ==> sorted(*compare, old(array)@.subrange(from as int, to as int)),
    ensures
        frame(old(array)@, final(array)@, from as int, to as int),
        rel(
            *compare,
            final(array)@.subrange(from as int, to as int),
            rev(old(array)@.subrange(from as int, to as int)),
        ),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(from as int, to as int)),
        old(meter).calls() <= final(meter).calls() <= old(meter).calls() + (to - from) - 1,
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 3 * (to - from) - 1,
{
    meter.tick();
    let mut group: u32 = from;
    let mut cursor: u32 = from + 1;
    let end: u32 = to;
    let mut prev = array[from as usize];

    let ghost r = array@.subrange(from as int, to as int);
    proof {
        let d = array@.subrange(from as int, from as int);
        assert(d =~= rev(r.subrange(0, 0)));
        rel_refl(*compare, d);
        reveal(same_keys);
        if consistent::<T, C>(*compare) {
            total(*compare, r[0], r[0]);
        }
    }

    while cursor < end
        invariant
            old(meter).calls() <= meter.calls() <= old(meter).calls() + (cursor - from) - 1,
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 1 + 2 * ((cursor - from) - 1) + (group - from),
            from <= group < cursor <= end == to <= array.len(),
            r == old(array)@.subrange(from as int, to as int),
            prev == r[cursor - 1 - from],
            frame(old(array)@, array@, from as int, to as int),
            forall|i: int| group <= i < to ==> #[trigger] array@[i] == r[i - from],
            rel(*compare, array@.subrange(from as int, group as int), rev(r.subrange(0, group - from))),
            consistent::<T, C>(*compare) ==> {
                &&& sorted(*compare, r)
                &&& group > from ==> !compare.le(r[group - from], r[group - from - 1])
                &&& forall|i: int|
                    group - from <= i < cursor - from ==> compare.le(#[trigger] r[i], r[group - from])
                &&& same_keys(*compare, array@.subrange(from as int, to as int), r, group - from)
            },
        decreases end - cursor,
    {
        meter.tick();
        let next = array[cursor as usize];
        let ghost (g, k) = (group - from, cursor - from);

        match meter.compare(compare, prev, next) {
            Ordering::Less => {
                let ghost before = array@;
                if cursor - group > 1 {
                    reverse(array, group, cursor, meter);
                }
                proof {
                    let d = before.subrange(from as int, group as int);
                    group_step(*compare, r, d, g, k);
                    assert(array@.subrange(from as int, cursor as int) =~= d + rev(r.subrange(g, k)));
                    if consistent::<T, C>(*compare) {
                        let s1 = before.subrange(from as int, to as int);
                        let s2 = array@.subrange(from as int, to as int);
                        keys_step(*compare, r, s1, s2, g, k);
                        total(*compare, r[k], r[k]);
                    }
                }
                group = cursor;
            },
            _ => {
                proof {
                    if consistent::<T, C>(*compare) {
                        trans(*compare, next, prev, r[g]);
                    }
                }
            },
        }

        prev = next;
        cursor += 1;
    }

    let ghost before = array@;
    if to - group > 1 {
        reverse(array, group, to, meter);
    }
    proof {
        let (g, k) = (group - from, to - from);
        let d = before.subrange(from as int, group as int);
        let s = array@.subrange(from as int, to as int);
        group_step(*compare, r, d, g, k);
        assert(s =~= d + rev(r.subrange(g, k)));
        assert(r.subrange(0, k) =~= r);
        if consistent::<T, C>(*compare) {
            keys_step(*compare, r, before.subrange(from as int, to as int), s, g, k);
            same_keys_sorted(*compare, s, r);
        }
    }
}

pub fn straighten<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    compare: &C,
    from: u32,
    to: u32,
    direction: Direction,
    meter: &mut Meter,
)
    requires
        from < to <= old(array).len(),
        direction is NonDecreasing || from + 2 <= to,
        is_run(*compare, old(array)@.subrange(from as int, to as int), direction),
    ensures
        frame(old(array)@, final(array)@, from as int, to as int),
        rel(
            *compare,
            final(array)@.subrange(from as int, to as int),
            old(array)@.subrange(from as int, to as int),
        ),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(from as int, to as int)),
        old(meter).calls() <= final(meter).calls() <= old(meter).calls() + (if direction is NonIncreasingTies { (to - from) - 1 } else { 0 }),
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 4 * (to - from),
{
    meter.tick();
    let ghost s = array@.subrange(from as int, to as int);
    match direction {
        Direction::NonDecreasing => {
            proof { rel_refl(*compare, s); }
        },
        Direction::Decreasing => {
            reverse(array, from, to, meter);
            proof {
                rev_decreasing(*compare, s);
                assert(array@.subrange(from as int, to as int) =~= rev(s));
            }
        },
        Direction::NonIncreasingTies => {
            reverse(array, from, to, meter);
            proof {
                assert(array@.subrange(from as int, to as int) =~= rev(s));
                if consistent::<T, C>(*compare) {
                    rev_non_increasing(*compare, s);
                }
            }
            restore_ties(array, compare, from, to, meter);
            assert(rev(rev(s)) =~= s);
        },
    }
}

pub fn run_length<T: Copy, C: Compare<T>>(array: &Vec<T>, compare: &C, start: u32, size: u32, meter: &mut Meter) -> (r: (
    u32,
    Direction,
))
    requires
        start < size <= array.len(),
    ensures
        1 <= r.0 <= size - start,
        r.1 is NonDecreasing || r.0 >= 2,
        is_run(*compare, array@.subrange(start as int, start + r.0), r.1),
        old(meter).calls() <= final(meter).calls() <= old(meter).calls() + r.0,
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 2 * r.0 + 2,
{
    meter.tick();
    let end: u32 = size;
    let mut cursor: u32 = start + 1;

    if cursor == end {
        return (1, Direction::NonDecreasing);
    }
    let mut prev = array[cursor as usize];
    let mut order = meter.compare(compare, prev, array[start as usize]);
    cursor += 1;

    let ghost c = *compare;
    let ghost a = array@;
    // The elements before the last one read are all ties.
    let ghost mut flat = a.subrange(start as int, start + 1);
    while cursor < end
        invariant_except_break
            meter.steps() <= old(meter).steps() + 2 * (cursor - start) - 1,
        invariant
            old(meter).calls() <= meter.calls() <= old(meter).calls() + (cursor - start) - 1,
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 2 * (cursor - start),
            start + 2 <= cursor <= end == size <= array.len(),
            c == *compare,
            a == array@,
            prev == a[cursor - 1],
            flat == a.subrange(start as int, cursor - 1),
            is_flat(c, flat),
            c.may(prev, a[cursor - 2], order),
        decreases end - cursor,
    {
        meter.tick();
        match order {
            Ordering::Equal => {},
            _ => break,
        }

        proof {
            assert(flat.last() == a[cursor - 2]);
            if consistent::<T, C>(c) {
                push_up(c, flat, prev);
                push_down(c, flat, prev);
            }
            assert(flat.push(prev) =~= a.subrange(start as int, cursor as int));
            flat = flat.push(prev);
        }
        let next = array[cursor as usize];
        order = meter.compare(compare, next, prev);
        cursor += 1;
        prev = next;
    }
    proof {
        assert(flat.last() == a[cursor - 2]);
        assert(flat.push(prev) =~= a.subrange(start as int, cursor as int));
    }

    match order {
        Ordering::Less => {
            let mut ties = cursor - start > 2;
            proof {
                if consistent::<T, C>(c) {
                    push_down(c, flat, prev);
                    if !ties {
                        push_strictly_down(c, flat, prev);
                    }
                }
            }

            while cursor < end
                invariant_except_break
                    old(meter).calls() <= meter.calls() <= old(meter).calls() + (cursor - start) - 1,
                    old(meter).steps() <= meter.steps() <= old(meter).steps() + 2 * (cursor - start),
                invariant
                    start + 2 <= cursor <= end == size <= array.len(),
                    c == *compare,
                    a == array@,
                    prev == a[cursor - 1],
                    is_run(
                        c,
                        a.subrange(start as int, cursor as int),
                        if ties { Direction::NonIncreasingTies } else { Direction::Decreasing },
                    ),
                ensures
                    old(meter).calls() <= meter.calls() <= old(meter).calls() + (cursor - start),
                    old(meter).steps() <= meter.steps() <= old(meter).steps() + 2 * (cursor - start) + 2,
                decreases end - cursor,
            {
                meter.tick();
                let next = array[cursor as usize];
                let ghost s = a.subrange(start as int, cursor as int);
                proof {
                    assert(s.last() == prev);
                    assert(s.push(next) =~= a.subrange(start as int, cursor + 1));
                    if consistent::<T, C>(c) && !ties {
                        decreasing_is_non_increasing(c, s);
                    }
                }

                match meter.compare(compare, next, prev) {
                    Ordering::Less => {
                        proof {
                            if consistent::<T, C>(c) {
                                if ties {
                                    push_down(c, s, next);
                                } else {
                                    push_strictly_down(c, s, next);
                                }
                            }
                        }
                        cursor += 1;
                        prev = next;
                    },
                    Ordering::Equal => {
                        proof {
                            if consistent::<T, C>(c) {
                                push_down(c, s, next);
                            }
                        }
                        cursor += 1;
                        prev = next;
                        ties = true;
                    },
                    Ordering::Greater => break,
                }
            }

            (cursor - start, if ties { Direction::NonIncreasingTies } else { Direction::Decreasing })
        },
        _ => {
            proof {
                if consistent::<T, C>(c) {
                    push_up(c, flat, prev);
                }
            }
            while cursor < end
                invariant_except_break
                    old(meter).calls() <= meter.calls() <= old(meter).calls() + (cursor - start) - 1,
                    old(meter).steps() <= meter.steps() <= old(meter).steps() + 2 * (cursor - start),
                invariant
                    start + 2 <= cursor <= end == size <= array.len(),
                    c == *compare,
                    a == array@,
                    prev == a[cursor - 1],
                    is_run(c, a.subrange(start as int, cursor as int), Direction::NonDecreasing),
                ensures
                    old(meter).calls() <= meter.calls() <= old(meter).calls() + (cursor - start),
                    old(meter).steps() <= meter.steps() <= old(meter).steps() + 2 * (cursor - start) + 2,
                decreases end - cursor,
            {
                meter.tick();
                let next = array[cursor as usize];
                let ghost s = a.subrange(start as int, cursor as int);
                proof {
                    assert(s.last() == prev);
                    assert(s.push(next) =~= a.subrange(start as int, cursor + 1));
                }

                match meter.compare(compare, next, prev) {
                    Ordering::Less => break,
                    _ => {
                        proof {
                            if consistent::<T, C>(c) {
                                push_up(c, s, next);
                            }
                        }
                        cursor += 1;
                        prev = next;
                    },
                }
            }

            (cursor - start, Direction::NonDecreasing)
        },
    }
}

pub fn next_run<T: Copy, C: Compare<T>>(
    array: &mut Vec<T>,
    compare: &C,
    size: u32,
    long_run: u32,
    from: u32,
    first_len: u32,
    first_direction: Direction,
    meter: &mut Meter,
) -> (r: (u32, u32))
    requires
        9 <= long_run <= size <= old(array).len(),
        size < 0x8000_0000,
        from + first_len <= size,
        first_direction is NonDecreasing || first_len >= 2,
        is_run(*compare, old(array)@.subrange(from as int, from + first_len), first_direction),
    ensures
        from <= r.0,
        r.0 + r.1 <= size,
        // No run: the array is as it was.
        r.1 == 0 ==> r.0 == size && final(array)@ == old(array)@,
        r.1 != 0 ==> r.1 >= long_run,
        frame(old(array)@, final(array)@, r.0 as int, r.0 + r.1),
        rel(
            *compare,
            final(array)@.subrange(r.0 as int, r.0 + r.1),
            old(array)@.subrange(r.0 as int, r.0 + r.1),
        ),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(r.0 as int, r.0 + r.1)),
        // The cost is linear in how far the look gets. The run that was already
        // measured is paid for by the caller.
        old(meter).calls() <= final(meter).calls(),
        final(meter).calls() + first_len <= old(meter).calls() + 3 * (r.0 - from) + 2 * r.1,
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + 7 * (r.0 + r.1 - from) + 2,
{
    meter.tick();
    let mut start: u32 = from;
    let mut len: u32 = first_len;
    let mut direction: Direction = first_direction;

    loop
        invariant
            old(meter).calls() <= meter.calls(),
            meter.calls() + first_len <= old(meter).calls() + 3 * (start - from) + len,
            old(meter).steps() <= meter.steps() <= old(meter).steps() + 7 * (start - from) + (if len == 0 { 1 } else { 2 * len + 4 }),
            len == 0 ==> start == from && first_len == 0,
            9 <= long_run <= size <= array.len(),
            size < 0x8000_0000,
            from <= start,
            start + len <= size,
            direction is NonDecreasing || len >= 2,
            array@ == old(array)@,
            is_run(*compare, array@.subrange(start as int, start + len), direction),
        // Every step moves `start` on by at least long_run / 2, except a first
        // step without a measured run.
        decreases size - start, (if len == 0 { 1int } else { 0int }),
    {
        meter.tick();
        if len >= long_run {
            straighten(array, compare, start, start + len, direction, meter);
            return (start, len);
        }
        if len > long_run / 2 {
            let run_start: u32 = start;
            start += len;

            match direction {
                Direction::NonIncreasingTies => {
                    let limit: u32 = run_start + long_run / 2;
                    let last = array[(start - 1) as usize];
                    start -= 1;

                    let ghost (top, calls, steps) = (start as int, meter.calls(), meter.steps());
                    while start > limit
                        invariant_except_break
                            meter.calls() <= calls + (top - start),
                            meter.steps() <= steps + 2 * (top - start),
                        invariant
                            limit <= start <= top,
                            calls <= meter.calls() <= calls + (top - start) + 1,
                            steps <= meter.steps() <= steps + 2 * (top - start) + 2,
                            limit <= start < size <= array.len(),
                        decreases start,
                    {
                        meter.tick();
                        match meter.compare(compare, array[(start - 1) as usize], last) {
                            Ordering::Equal => start -= 1,
                            _ => break,
                        }
                    }
                },
                _ => {},
            }
        } else if len > 0 {
            start += long_run / 2;
        }
        if start > size - long_run {
            proof { rel_refl(*compare, array@.subrange(size as int, size as int)); }
            return (size, 0);
        }
        let (next_len, next_direction) = run_length(array, compare, start, size, meter);
        len = next_len;
        direction = next_direction;
    }
}

} // verus!
