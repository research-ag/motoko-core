//! The layout of a List: which data blocks there are, how large they are, and
//! where element `i` is. Pure mathematics; nothing here is executed.
use vstd::prelude::*;

verus! {

/// The capacity of data block `b`: 1, 1, 2, 2, 2, 4 x 6, 8 x 12, ...
pub open spec fn cap(b: int) -> int
    decreases b,
{
    if b < 3 {
        1
    } else {
        2 * cap(b / 2)
    }
}

/// How many elements the data blocks before block `b` hold.
#[verifier::opaque]
pub open spec fn start(b: int) -> int {
    b * cap(b) - cap(b) * cap(b)
}

/// The place of element `i`: data block and position. Element 0 is at (1, 0);
/// the next place is one further in the block, or in the next block.
pub open spec fn place(i: int) -> (int, int)
    decreases i,
{
    if i <= 0 {
        (1, 0)
    } else {
        let (b, j) = place(i - 1);
        if j + 1 < cap(b) {
            (b, j + 1)
        } else {
            (b + 1, 0)
        }
    }
}

/// The lengths the index block can have: 1, 2, 3, 4, 6, 8, 12, 16, ...
pub open spec fn ladder(n: int) -> bool
    decreases n,
{
    n == 1 || n == 2 || n == 3 || (n > 3 && n % 2 == 0 && ladder(n / 2))
}

/// The next length after `n` on the ladder.
pub open spec fn next(n: int) -> int
    decreases n,
{
    if n <= 3 {
        n + 1
    } else {
        2 * next(n / 2)
    }
}

/// The largest index block, and the largest List.
pub spec const MAX_BLOCK: int = 0xC000_0000;

pub spec const MAX_SIZE: int = 0x2000_0000_0000_0000;

/// Blocks of capacity c > 1 are the blocks 3c/2 to 3c - 1.
pub proof fn cap_range(b: int)
    ensures
        cap(b) >= 1,
        b < 3 * cap(b),
        b >= 3 ==> cap(b) >= 2 && 3 * cap(b) <= 2 * b,
    decreases b,
{
    if b >= 3 {
        cap_range(b / 2);
        if b / 2 < 3 {
            assert(cap(b / 2) == 1);
        }
    }
}

/// ... and this range determines the capacity.
pub proof fn cap_unique(b: int, c: int, h: nat)
    requires
        c == vstd::arithmetic::power2::pow2(h),
        b >= 1,
        b < 3 * c,
        c > 1 ==> 3 * c <= 2 * b,
    ensures
        cap(b) == c,
    decreases h,
{
    use vstd::arithmetic::power2::*;
    lemma2_to64();
    if h > 0 {
        lemma_pow2_unfold(h);
        lemma_pow2_pos((h - 1) as nat);
        if h > 1 {
            lemma_pow2_unfold((h - 1) as nat);
        }
        cap_unique(b / 2, c / 2, (h - 1) as nat);
    }
}

pub proof fn cap_step(b: int)
    requires
        b >= 1,
    ensures
        cap(b + 1) == cap(b) || (cap(b + 1) == 2 * cap(b) && b + 1 == 3 * cap(b)),
        start(b + 1) == start(b) + cap(b),
        start(b) >= 0,
        cap(b) <= b,
    decreases b,
{
    reveal(start);
    cap_range(b);
    cap_range(b + 1);
    let c = cap(b);
    if b >= 3 {
        cap_step(b / 2);
        if b % 2 == 0 {
            assert((b + 1) / 2 == b / 2);
        } else {
            assert((b + 1) / 2 == b / 2 + 1);
        }
    }
    if cap(b + 1) == c {
        assert((b + 1) * c - c * c == b * c - c * c + c) by (nonlinear_arith);
    } else {
        assert(b + 1 == 3 * c && (b + 1) * (2 * c) - (2 * c) * (2 * c) == b * c - c * c + c)
            by (nonlinear_arith)
            requires
                b + 1 == 3 * c,
        ;
    }
    assert(b * c - c * c >= 0) by (nonlinear_arith)
        requires
            b >= c,
            c >= 1,
    ;
}

pub proof fn start_mono(a: int, b: int)
    requires
        1 <= a <= b,
    ensures
        start(a) + (b - a) <= start(b),
        a < b ==> start(a) + cap(a) <= start(b),
    decreases b - a,
{
    if a < b {
        cap_step(b - 1);
        cap_range(b - 1);
        start_mono(a, b - 1);
    }
}

/// `place(i)` is the one place whose index is `i`.
pub proof fn place_is(i: int)
    requires
        i >= 0,
    ensures
        place(i).0 >= 1,
        0 <= place(i).1 < cap(place(i).0),
        start(place(i).0) + place(i).1 == i,
    decreases i,
{
    if i == 0 {
        first_block();
    } else {
        place_is(i - 1);
        let (b, j) = place(i - 1);
        cap_step(b);
        cap_range(b + 1);
    }
}

pub proof fn place_unique(i: int, b: int, j: int)
    requires
        b >= 1,
        0 <= j < cap(b),
        i == start(b) + j,
    ensures
        i >= 0,
        place(i) == (b, j),
{
    cap_step(b);
    place_is(i);
    let (p, q) = place(i);
    if p < b {
        start_mono(p, b);
    } else if b < p {
        start_mono(b, p);
    }
}

/// Block indices grow with the square root of the size.
pub proof fn sqrt_bound(b: int)
    requires
        b >= 1,
    ensures
        2 * (b * b) <= 9 * start(b) + 2,
{
    reveal(start);
    let c = cap(b);
    cap_range(b);
    cap_step(b);
    if b < 3 {
        assert(c == 1);
        assert(b == 1 || b == 2);
    } else {
        assert(2 * (b * b) <= 9 * (b * c - c * c)) by (nonlinear_arith)
            requires
                3 * c <= 2 * b,
                b < 3 * c,
                c >= 2,
        ;
    }
}

pub proof fn first_block()
    ensures
        cap(1) == 1,
        start(1) == 0,
        start(2) == 1,
{
    reveal(start);
}

/// The same with `r`, the square root of the size rounded up.
pub proof fn root_bound(b: int, len: int, r: int)
    requires
        b >= 1,
        2 * (b * b) <= 9 * len + 2,
        r >= 0,
        len <= r * r,
    ensures
        5 * b <= 11 * r + 5,
{
    if 5 * b >= 11 * r + 6 {
        assert(25 * (b * b) >= 121 * (r * r) + 132 * r + 36) by (nonlinear_arith)
            requires
                5 * b >= 11 * r + 6,
                r >= 0,
        ;
        assert(r * r >= 0) by (nonlinear_arith);
    }
}

/// The largest block index stands for the largest size.
pub proof fn max_size()
    ensures
        cap(MAX_BLOCK) == 0x8000_0000,
        start(MAX_BLOCK) == MAX_SIZE,
        ladder(MAX_BLOCK),
{
    reveal(start);
    vstd::arithmetic::power2::lemma2_to64();
    cap_unique(MAX_BLOCK, 0x8000_0000, 31);
    assert(ladder(0xC000_0000)) by (compute);
}

pub proof fn next_facts(n: int)
    requires
        ladder(n),
    ensures
        n >= 1,
        ladder(next(n)),
        4 * n <= 3 * next(n),
        next(n) <= 2 * n,
        n >= 2 ==> 2 * next(n) <= 3 * n && next(next(n)) == 2 * n,
    decreases n,
{
    if n > 3 {
        next_facts(n / 2);
        assert(2 * next(n / 2) / 2 == next(n / 2));
    } else {
        reveal_with_fuel(ladder, 3);
        reveal_with_fuel(next, 3);
    }
}

/// There is nothing on the ladder between `n` and `next(n)`.
pub proof fn next_gap(n: int, m: int)
    requires
        ladder(n),
        ladder(m),
        n < m,
    ensures
        next(n) <= m,
    decreases m,
{
    if n > 3 {
        next_gap(n / 2, m / 2);
    } else if m > 3 {
    }
}

pub proof fn ladder_double(n: int)
    requires
        ladder(n),
        n >= 2,
    ensures
        ladder(2 * n),
        next(2 * n) == 2 * next(n),
{
    assert(2 * n / 2 == n);
    if n < 4 {
        reveal_with_fuel(ladder, 4);
        reveal_with_fuel(next, 4);
    }
}

pub open spec fn pos(x: int) -> int {
    if x > 0 { x } else { 0 }
}

/// Steps saved up by cheap calls for a List of `len` elements with insertion
/// block `b`, index block length `n` and last allocated data block `t`. They
/// pay for the next growing of the index block, the next shrinking of it, and
/// the next new data block.
#[verifier::opaque]
pub open spec fn saved(n: int, b: int, t: int, len: int) -> int {
    pos(3 * n - 12 * (n - b)) + pos(3 * n - 9 * (2 * b - n)) + pos(
        2 * cap(t + 1) - 4 * (start(t + 1) - len),
    )
}

pub proof fn saved_nonneg(n: int, b: int, t: int, len: int)
    ensures
        saved(n, b, t, len) >= 0,
{
    reveal(saved);
}

/// One more element, perhaps moving on to the next block.
pub proof fn saved_add(n: int, b: int, b2: int, t: int, len: int)
    requires
        b <= b2 <= b + 1,
    ensures
        saved(n, b2, t, len + 1) <= saved(n, b, t, len) + 16,
{
    reveal(saved);
}

/// One element less in the same block.
pub proof fn saved_remove(n: int, b: int, t: int, len: int)
    ensures
        saved(n, b, t, len - 1) <= saved(n, b, t, len),
{
    reveal(saved);
}

pub proof fn saved_grow(n: int, t: int, len: int)
    requires
        ladder(n),
    ensures
        saved(next(n), n, t, len) + next(n) + n <= saved(n, n, t, len) + 6,
{
    reveal(saved);
    next_facts(n);
}

/// A new data block `b`, when all blocks before it are full.
pub proof fn saved_alloc(n: int, b: int)
    requires
        b >= 1,
    ensures
        saved(n, b, b, start(b)) + cap(b) <= saved(n, b, b - 1, start(b)),
{
    reveal(saved);
    cap_step(b);
    cap_range(b);
}

pub proof fn saved_shrink(b: int, t: int, len: int)
    requires
        ladder(b),
        b >= 2,
    ensures
        saved(next(b), b, t, len) + 2 * next(b) <= saved(2 * b, b, t, len),
{
    reveal(saved);
    next_facts(b);
}

/// From position 0 of block `b` back into block b - 1. Block b + 1 is freed
/// if it was there; block b stays.
pub proof fn saved_step_back(n: int, b: int, t: int, t2: int)
    requires
        b >= 2,
        b - 1 <= t <= b + 1,
        t2 == (if t == b + 1 { b } else { t }),
    ensures
        saved(n, b - 1, t2, start(b) - 1) <= saved(n, b, t, start(b)) + 18,
{
    reveal(saved);
    cap_step(b);
    cap_range(b);
}

pub proof fn saved_empty()
    ensures
        saved(1, 1, 0, 0) == 5,
{
    reveal(saved);
    first_block();
}

} // verus!
