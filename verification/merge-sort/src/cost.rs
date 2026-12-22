//! Counting: the meter that every function of the sort carries, and the
//! arithmetic of the bounds.
use crate::spec::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// Counts `compare` calls and steps. It exists only in the proof: both fields
/// are ghost, and the compiled program does not count anything.
///
/// A step is a `compare` call, a function call, one round of a loop, or one
/// slot of a new array. Between two steps the code does a fixed amount of
/// work, so the running time is at most a constant times the steps, if
/// `compare` takes constant time.
///
/// The fields are private, so other modules can only count up.
pub struct Meter {
    calls: Ghost<int>,
    steps: Ghost<int>,
}

impl Meter {
    pub closed spec fn calls(&self) -> int {
        self.calls@
    }

    pub closed spec fn steps(&self) -> int {
        self.steps@
    }

    pub fn new() -> (m: Meter)
        ensures
            m.calls() == 0,
            m.steps() == 0,
    {
        Meter { calls: Ghost(0), steps: Ghost(0) }
    }

    /// A function call or a round of a loop.
    pub fn tick(&mut self)
        ensures
            final(self).calls() == old(self).calls(),
            final(self).steps() == old(self).steps() + 1,
    {
        self.steps = Ghost(self.steps@ + 1);
    }

    /// The only way the proved code calls `compare`.
    pub fn compare<T, C: Compare<T>>(&mut self, compare: &C, a: T, b: T) -> (r: Ordering)
        ensures
            compare.may(a, b, r),
            final(self).calls() == old(self).calls() + 1,
            final(self).steps() == old(self).steps() + 1,
    {
        self.calls = Ghost(self.calls@ + 1);
        self.steps = Ghost(self.steps@ + 1);
        compare.compare(a, b)
    }

    /// A new array; every slot costs a step.
    pub fn new_vec<T: Copy>(&mut self, x: T, n: usize) -> (v: Vec<T>)
        ensures
            v.len() == n,
            final(self).calls() == old(self).calls(),
            final(self).steps() == old(self).steps() + n,
    {
        self.steps = Ghost(self.steps@ + n);
        vec![x; n]
    }
}

/// log2(n) rounded up; 0 for n <= 1. `clog_is_log2` ties it to powers of 2.
pub open spec fn clog(n: int) -> int
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + clog((n + 1) / 2)
    }
}

/// clog(n) is the smallest k with n <= 2^k.
pub proof fn clog_is_log2(n: int)
    requires
        n >= 1,
    ensures
        clog(n) >= 0,
        n <= vstd::arithmetic::power2::pow2(clog(n) as nat),
        n > 1 ==> vstd::arithmetic::power2::pow2((clog(n) - 1) as nat) < n,
    decreases n,
{
    use vstd::arithmetic::power2::*;
    lemma2_to64();
    if n > 1 {
        let h = (n + 1) / 2;
        clog_is_log2(h);
        lemma_pow2_unfold(clog(n) as nat);
        if h > 1 {
            lemma_pow2_unfold((clog(n) - 1) as nat);
        }
    }
}

pub proof fn clog_mono(a: int, b: int)
    requires
        a <= b,
    ensures
        0 <= clog(a) <= clog(b),
    decreases b,
{
    if b > 1 {
        clog_mono((a + 1) / 2, (b + 1) / 2);
        if a <= 1 {
            clog_mono(1, (b + 1) / 2);
        }
    }
}

/// Twice the most `compare` calls the merge sort makes on `n` elements:
/// n * log2(n) + n / 2 calls.
#[verifier::opaque]
pub open spec fn sort_calls2(n: int, log: int) -> int {
    n * (2 * log + 1)
}

/// The most steps of the merge sort on `n` elements.
#[verifier::opaque]
pub open spec fn sort_steps(n: int, log: int) -> int {
    2 * n * log
}

/// Both bounds add up over parts of an array.
pub proof fn sort_cost_add(a: int, b: int, log: int)
    ensures
        sort_calls2(a + b, log) == sort_calls2(a, log) + sort_calls2(b, log),
        sort_steps(a + b, log) == sort_steps(a, log) + sort_steps(b, log),
        sort_calls2(0, log) == 0,
        sort_steps(0, log) == 0,
{
    reveal(sort_calls2);
    reveal(sort_steps);
    assert((a + b) * (2 * log + 1) == a * (2 * log + 1) + b * (2 * log + 1)) by (nonlinear_arith);
    assert(2 * (a + b) * log == 2 * a * log + 2 * b * log) by (nonlinear_arith);
    assert(2 * 0 * log == 0) by (nonlinear_arith);
    assert(0 * (2 * log + 1) == 0) by (nonlinear_arith);
}

pub proof fn sort_cost_mono(n: int, log: int, log2: int)
    requires
        0 <= n,
        0 <= log <= log2,
    ensures
        0 <= sort_calls2(n, log) <= sort_calls2(n, log2),
        0 <= sort_steps(n, log) <= sort_steps(n, log2),
{
    reveal(sort_calls2);
    reveal(sort_steps);
    assert(0 <= n * (2 * log + 1) <= n * (2 * log2 + 1)) by (nonlinear_arith)
        requires
            0 <= n,
            0 <= log <= log2,
    ;
    assert(0 <= 2 * n * log <= 2 * n * log2) by (nonlinear_arith)
        requires
            0 <= n,
            0 <= log <= log2,
    ;
}

/// One more level: `n` more calls and 2 `n` more steps.
pub proof fn sort_cost_level(n: int, log: int)
    ensures
        sort_calls2(n, log + 1) == sort_calls2(n, log) + 2 * n,
        sort_steps(n, log + 1) == sort_steps(n, log) + 2 * n,
{
    reveal(sort_calls2);
    reveal(sort_steps);
    assert(n * (2 * (log + 1) + 1) == n * (2 * log + 1) + 2 * n) by (nonlinear_arith);
    assert(2 * n * (log + 1) == 2 * n * log + 2 * n) by (nonlinear_arith);
}

/// The insertion sorts stay within the bound of the merge sort.
pub proof fn leaf_cost(n: int)
    requires
        2 <= n <= 8,
    ensures
        n * (n - 1) <= sort_calls2(n, clog(n)),
        n * (n - 1) / 2 + 1 <= sort_steps(n, clog(n)),
        n >= 4 ==> n * (n - 1) / 2 + 4 <= sort_steps(n, clog(n)),
{
    if n == 2 {
        assert(sort_calls2(2, clog(2)) == 6 && sort_steps(2, clog(2)) == 4) by (compute);
        assert(n * (n - 1) == 2);
    } else if n == 3 {
        assert(sort_calls2(3, clog(3)) == 15 && sort_steps(3, clog(3)) == 12) by (compute);
        assert(n * (n - 1) == 6);
    } else if n == 4 {
        assert(sort_calls2(4, clog(4)) == 20 && sort_steps(4, clog(4)) == 16) by (compute);
        assert(n * (n - 1) == 12);
    } else if n == 5 {
        assert(sort_calls2(5, clog(5)) == 35 && sort_steps(5, clog(5)) == 30) by (compute);
        assert(n * (n - 1) == 20);
    } else if n == 6 {
        assert(sort_calls2(6, clog(6)) == 42 && sort_steps(6, clog(6)) == 36) by (compute);
        assert(n * (n - 1) == 30);
    } else if n == 7 {
        assert(sort_calls2(7, clog(7)) == 49 && sort_steps(7, clog(7)) == 42) by (compute);
        assert(n * (n - 1) == 42);
    } else {
        assert(n == 8);
        assert(sort_calls2(8, clog(8)) == 56 && sort_steps(8, clog(8)) == 48) by (compute);
        assert(n * (n - 1) == 56);
    }
}

/// The two halves and the merge of `n` elements cost at most the bound of `n`.
pub proof fn split_cost(n: int)
    requires
        n >= 2,
    ensures
        sort_calls2(n / 2, clog(n / 2)) + sort_calls2(n - n / 2, clog(n - n / 2)) + 2 * n <= sort_calls2(
            n,
            clog(n),
        ),
        sort_steps(n / 2, clog(n / 2)) + sort_steps(n - n / 2, clog(n - n / 2)) + 2 * n <= sort_steps(
            n,
            clog(n),
        ),
{
    let (a, b) = (n / 2, n - n / 2);
    let k = clog(b);
    assert(b == (n + 1) / 2);
    clog_mono(a, b);
    sort_cost_mono(a, clog(a), k);
    sort_cost_add(a, b, k);
    sort_cost_level(n, k);
}

} // verus!
