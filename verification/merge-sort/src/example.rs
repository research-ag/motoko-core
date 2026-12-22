//! The contract of `sort_in_place` used from verified code. This shows that
//! `consistent` can be met and that the result says what a caller needs.
use crate::cost::*;
use crate::sort::*;
use crate::spec::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// Orders pairs by their first part only, so there are ties.
pub struct ByKey;

impl Compare<(u32, u32)> for ByKey {
    open spec fn may(&self, a: (u32, u32), b: (u32, u32), r: Ordering) -> bool {
        r == (if a.0 < b.0 {
            Ordering::Less
        } else if a.0 == b.0 {
            Ordering::Equal
        } else {
            Ordering::Greater
        })
    }

    open spec fn le(&self, a: (u32, u32), b: (u32, u32)) -> bool {
        a.0 <= b.0
    }

    fn compare(&self, a: (u32, u32), b: (u32, u32)) -> (r: Ordering) {
        if a.0 < b.0 {
            Ordering::Less
        } else if a.0 == b.0 {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
}

pub fn sort_pairs(v: &mut Vec<(u32, u32)>)
    requires
        old(v).len() < 0x8000_0000,
    ensures
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        forall|i: int, j: int| 0 <= i < j < final(v).len() ==> (#[trigger] final(v)@[i]).0 <= (#[trigger] final(v)@[j]).0,
        // Pairs with the same key keep their order.
        forall|k: (u32, u32)| #[trigger] ties_of(ByKey, k, final(v)@) == ties_of(ByKey, k, old(v)@),
{
    let n = v.len() as u32;
    let ghost before = v@;
    proof { reveal(consistent); }
    sort_in_place(v, n, &ByKey, &mut Meter::new());
    proof {
        assert(before.subrange(0, n as int) =~= before);
        assert(v@.subrange(0, n as int) =~= v@);
        assert forall|i: int, j: int| 0 <= i < j < v.len() implies (#[trigger] v@[i]).0 <= (#[trigger] v@[j]).0 by {
            assert(ByKey.le(v@[i], v@[j]));
        }
    }
}

} // verus!
