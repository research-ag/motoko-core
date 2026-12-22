//! The top of MergeSort.mo: longRunFor, naturalSort and sortInPlace.
use crate::cost::*;
use crate::insertion::*;
use crate::merge::*;
use crate::pieces::*;
use crate::runs::*;
use crate::spec::*;
use vstd::prelude::*;

verus! {

pub const NO_SCAN_SIZE: u32 = 16;

/// At most 31 runs of n / b elements fit into n elements.
proof fn few_runs(n: int, b: int)
    requires
        1 <= b <= 31,
        n / b >= 1,
        b <= 8 || n / b >= 31,
    ensures
        n / (n / b) <= 31,
{
    let r = n / b;
    let q = n / r;
    assert(n < b * r + b) by (nonlinear_arith)
        requires
            r == n / b,
            b >= 1,
    ;
    assert(b * r + b <= 32 * r) by (nonlinear_arith)
        requires
            1 <= b <= 31,
            r >= 1,
            b <= 8 || r >= 31,
    ;
    assert(q * r <= n) by (nonlinear_arith)
        requires
            q == n / r,
            r >= 1,
    ;
    assert(q <= 31) by (nonlinear_arith)
        requires
            q * r < 32 * r,
            r >= 1,
    ;
}

fn long_run_for(size: u32, meter: &mut Meter) -> (r: u32)
    requires
        NO_SCAN_SIZE < size < 0x8000_0000,
    ensures
        9 <= r <= size,
        size as int / r as int <= 31,
        final(meter).calls() == old(meter).calls(),
        final(meter).steps() == old(meter).steps() + 1,
{
    meter.tick();
    if size < 36 {
        9
    } else if size < 64 {
        proof { few_runs(size as int, 4); }
        size / 4
    } else if size < 256 {
        32
    } else if size < 8192 {
        proof { few_runs(size as int, 8); }
        size / 8
    } else {
        broadcast use vstd::std_specs::bits::axiom_u32_leading_zeros;

        let bits: u32 = 32 - size.leading_zeros();
        assert(9 <= size as int / bits as int <= size) by (nonlinear_arith)
            requires
                1 <= bits <= 32,
                size >= 8192,
        ;
        proof {
            // Below 2^31 the number has at most 31 bits.
            assert(size < 0x8000_0000 ==> (size >> 31u32) & 1u32 == 0u32) by (bit_vector);
            assert(bits <= 31);
            assert(size as int / bits as int >= 31) by (nonlinear_arith)
                requires
                    size >= 8192,
                    1 <= bits <= 31,
            ;
            few_runs(size as int, bits as int);
        }
        size / bits
    }
}

fn natural_sort<T: Copy, C: Compare<T>>(array: &mut Vec<T>, size: u32, compare: &C, first_run: u32, meter: &mut Meter)
    requires
        NO_SCAN_SIZE < size <= old(array).len(),
        size < 0x8000_0000,
        first_run <= size,
        is_run(*compare, old(array)@.subrange(0, first_run as int), Direction::NonDecreasing),
    ensures
        frame(old(array)@, final(array)@, 0, size as int),
        rel(*compare, final(array)@.subrange(0, size as int), old(array)@.subrange(0, size as int)),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(0, size as int)),
        old(meter).calls() <= final(meter).calls(),
        2 * final(meter).calls() <= 2 * old(meter).calls() + sort_calls2(size as int, clog(size as int)) + 20 * size,
        old(meter).steps() <= final(meter).steps() <= old(meter).steps() + sort_steps(size as int, clog(size as int)) + 63 * size,
{
    meter.tick();
    let long_run = long_run_for(size, meter);
    let ghost c = *compare;
    let ghost n = size as int;
    let ghost a0 = array@;
    proof {
        clog_mono(0, n);
        sort_cost_mono(n, 0, clog(n));
    }

    let (len, direction) = if first_run > 0 {
        (first_run, Direction::NonDecreasing)
    } else {
        run_length(array, compare, 0, size, meter)
    };

    proof { rel_refl(c, a0.subrange(0, len as int)); }
    if len < long_run {
        if size < 64 {
            merge_sort_whole(array, size, compare, meter);
            return;
        }
    } else {
        match direction {
            Direction::NonDecreasing => {},
            _ => straighten(array, compare, 0, len, direction, meter),
        }
    }
    let ghost a1 = array@;
    proof { rel_widen(c, a0, a1, 0, len as int, 0, n); }

    if len == size {
        return;
    }
    if size >= 64 {
        sort_pieces(
            array,
            size,
            compare,
            len,
            if len < long_run { direction } else { Direction::NonDecreasing },
            long_run,
            meter,
        );
        proof { rel_trans(c, array@.subrange(0, n), a1.subrange(0, n), a0.subrange(0, n)); }
        return;
    }
    let rest: u32 = size - len;
    let buffer_size: u32 = if len >= rest {
        rest
    } else if len > rest / 2 {
        len
    } else {
        rest / 2
    };
    let mut buffer = meter.new_vec(array[0], buffer_size as usize);

    proof {
        clog_mono(rest as int, n);
        sort_cost_mono(rest as int, clog(rest as int), clog(n));
        sort_cost_mono(len as int, 0, clog(n));
        sort_cost_add(len as int, rest as int, clog(n));
        if 2 <= rest <= 8 {
            leaf_cost(rest as int);
        }
    }

    if rest > 8 {
        merge_sort_in_place(array, &mut buffer, compare, len, size, meter);
    } else if rest > 1 {
        insertion_sort_small(array, compare, len, rest, meter);
    } else {
        proof { rel_refl(c, a1.subrange(len as int, n)); }
    }
    let ghost a2 = array@;
    proof {
        rel_widen(c, a1, a2, len as int, n, 0, n);
        assert(a2.subrange(0, len as int) =~= a1.subrange(0, len as int));
    }

    merge_runs(array, &mut buffer, compare, 0, len, size, meter);
    proof {
        rel_trans(c, array@.subrange(0, n), a2.subrange(0, n), a1.subrange(0, n));
        rel_trans(c, array@.subrange(0, n), a1.subrange(0, n), a0.subrange(0, n));
    }
}

/// The main theorem. Sorts array[0, size) and leaves the rest as it is.
///
/// For any `compare`: the sort ends, stays inside the array and its buffers,
/// never overflows, and the result has the same elements as the input.
/// If `compare` is consistent, the result is also sorted and stable.
pub fn sort_in_place<T: Copy, C: Compare<T>>(array: &mut Vec<T>, size: u32, compare: &C, meter: &mut Meter)
    requires
        size <= old(array).len(),
        size < 0x8000_0000,
    ensures
        final(array).len() == old(array).len(),
        forall|i: int| size <= i < old(array).len() ==> #[trigger] final(array)@[i] == old(array)@[i],
        final(array)@.subrange(0, size as int).to_multiset() == old(array)@.subrange(
            0,
            size as int,
        ).to_multiset(),
        consistent::<T, C>(*compare) ==> {
            &&& sorted(*compare, final(array)@.subrange(0, size as int))
            &&& stable(*compare, final(array)@.subrange(0, size as int), old(array)@.subrange(0, size as int))
        },
        // The cost, for any `compare`; `clog` is log2 rounded up:
        // at most n * log2(n) + 10.5 * n calls of `compare`,
        2 * final(meter).calls() <= 2 * old(meter).calls() + 2 * (size * clog(size as int)) + 21 * size,
        // and at most 2 * n * log2(n) + 64 * n + 1 steps.
        final(meter).steps() <= old(meter).steps() + 2 * (size * clog(size as int)) + 64 * size + 1,
{
    meter.tick();
    proof {
        let (n, k) = (size as int, clog(size as int));
        reveal(rel);
        reveal(sort_calls2);
        reveal(sort_steps);
        clog_mono(0, n);
        assert(n * (2 * k + 1) == 2 * (n * k) + n) by (nonlinear_arith);
        assert(2 * n * k == 2 * (n * k)) by (nonlinear_arith);
        assert(0 <= n * k) by (nonlinear_arith)
            requires
                0 <= n,
                0 <= k,
        ;
        if 2 <= n <= 8 {
            leaf_cost(n);
        }
    }
    if size <= 1 {
        return;
    }
    if size <= 8 {
        insertion_sort_small(array, compare, 0, size, meter);
        return;
    }
    if size <= NO_SCAN_SIZE {
        merge_sort_whole(array, size, compare, meter);
        return;
    }
    natural_sort(array, size, compare, 0, meter);
}

} // verus!
