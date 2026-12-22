//! The top of MergeSort.mo: longRunFor, naturalSort and sortInPlace.
use crate::insertion::*;
use crate::merge::*;
use crate::pieces::*;
use crate::runs::*;
use crate::spec::*;
use vstd::prelude::*;

verus! {

pub const NO_SCAN_SIZE: u32 = 16;

fn long_run_for(size: u32) -> (r: u32)
    requires
        size > NO_SCAN_SIZE,
    ensures
        9 <= r <= size,
{
    if size < 36 {
        9
    } else if size < 64 {
        size / 4
    } else if size < 256 {
        32
    } else if size < 8192 {
        size / 8
    } else {
        broadcast use vstd::std_specs::bits::axiom_u32_leading_zeros;

        let bits: u32 = 32 - size.leading_zeros();
        assert(9 <= size as int / bits as int <= size) by (nonlinear_arith)
            requires
                1 <= bits <= 32,
                size >= 8192,
        ;
        size / bits
    }
}

fn natural_sort<T: Copy, C: Compare<T>>(array: &mut Vec<T>, size: u32, compare: &C, first_run: u32)
    requires
        NO_SCAN_SIZE < size <= old(array).len(),
        size < 0x8000_0000,
        first_run <= size,
        is_run(*compare, old(array)@.subrange(0, first_run as int), Direction::NonDecreasing),
    ensures
        frame(old(array)@, final(array)@, 0, size as int),
        rel(*compare, final(array)@.subrange(0, size as int), old(array)@.subrange(0, size as int)),
        consistent::<T, C>(*compare) ==> sorted(*compare, final(array)@.subrange(0, size as int)),
{
    let long_run = long_run_for(size);
    let ghost c = *compare;
    let ghost n = size as int;
    let ghost a0 = array@;

    let (len, direction) = if first_run > 0 {
        (first_run, Direction::NonDecreasing)
    } else {
        run_length(array, compare, 0, size)
    };

    proof { rel_refl(c, a0.subrange(0, len as int)); }
    if len < long_run {
        if size < 64 {
            merge_sort_whole(array, size, compare);
            return;
        }
    } else {
        match direction {
            Direction::NonDecreasing => {},
            _ => straighten(array, compare, 0, len, direction),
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
    let mut buffer = vec![array[0]; buffer_size as usize];

    if rest > 8 {
        merge_sort_in_place(array, &mut buffer, compare, len, size);
    } else if rest > 1 {
        insertion_sort_small(array, compare, len, rest);
    } else {
        proof { rel_refl(c, a1.subrange(len as int, n)); }
    }
    let ghost a2 = array@;
    proof {
        rel_widen(c, a1, a2, len as int, n, 0, n);
        assert(a2.subrange(0, len as int) =~= a1.subrange(0, len as int));
    }

    merge_runs(array, &mut buffer, compare, 0, len, size);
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
pub fn sort_in_place<T: Copy, C: Compare<T>>(array: &mut Vec<T>, size: u32, compare: &C)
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
{
    proof { reveal(rel); }
    if size <= 1 {
        return;
    }
    if size <= 8 {
        insertion_sort_small(array, compare, 0, size);
        return;
    }
    if size <= NO_SCAN_SIZE {
        merge_sort_whole(array, size, compare);
        return;
    }
    natural_sort(array, size, compare, 0);
}

} // verus!
