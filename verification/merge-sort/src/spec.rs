//! What "sorted", "stable" and "permutation" mean, how `compare` is modelled,
//! and the lemmas about them that every proof uses.
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// The `compare` argument of the sort.
///
/// `may(a, b, r)` says that a call `compare(a, b)` is allowed to answer `r`.
/// Nothing is assumed about it, so it covers an inconsistent `compare` and one
/// that answers differently each time. `le` is the order that `compare` claims
/// to follow; it only matters when `consistent` holds.
pub trait Compare<T> {
    spec fn may(&self, a: T, b: T, r: Ordering) -> bool;

    spec fn le(&self, a: T, b: T) -> bool;

    fn compare(&self, a: T, b: T) -> (r: Ordering)
        ensures
            self.may(a, b, r),
    ;
}

/// `le` is a total preorder and every answer of `compare` agrees with it.
#[verifier::opaque]
pub open spec fn consistent<T, C: Compare<T>>(c: C) -> bool {
    &&& forall|a: T, b: T| #[trigger] c.le(a, b) || c.le(b, a)
    &&& forall|a: T, b: T, d: T| #[trigger] c.le(a, b) && #[trigger] c.le(b, d) ==> c.le(a, d)
    &&& forall|a: T, b: T, r: Ordering| #[trigger]
        c.may(a, b, r) ==> ((r == Ordering::Less) <==> !c.le(b, a)) && ((r == Ordering::Greater)
            <==> !c.le(a, b))
}

/// `a` and `b` are ties.
pub open spec fn eqv<T, C: Compare<T>>(c: C, a: T, b: T) -> bool {
    c.le(a, b) && c.le(b, a)
}

pub open spec fn sorted<T, C: Compare<T>>(c: C, s: Seq<T>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] c.le(s[i], s[j])
}

/// The elements of `s` that tie with `k`, in their order in `s`.
pub open spec fn ties_of<T, C: Compare<T>>(c: C, k: T, s: Seq<T>) -> Seq<T> {
    s.filter(|x: T| eqv(c, x, k))
}

/// Every group of ties has the same elements in the same order in `s` and `t`.
pub open spec fn stable<T, C: Compare<T>>(c: C, s: Seq<T>, t: Seq<T>) -> bool {
    forall|k: T| #[trigger] ties_of(c, k, s) == ties_of(c, k, t)
}

/// `s` is a permutation of `t`, for any `compare`; and if `compare` is
/// consistent, ties are in the same order in both.
#[verifier::opaque]
pub open spec fn rel<T, C: Compare<T>>(c: C, s: Seq<T>, t: Seq<T>) -> bool {
    &&& s.to_multiset() == t.to_multiset()
    &&& consistent::<T, C>(c) ==> stable(c, s, t)
}

/// `b` differs from `a` only inside [from, to).
pub open spec fn frame<T>(a: Seq<T>, b: Seq<T>, from: int, to: int) -> bool {
    &&& b.len() == a.len()
    &&& forall|i: int| 0 <= i < a.len() && !(from <= i < to) ==> #[trigger] b[i] == a[i]
}

pub open spec fn rev<T>(s: Seq<T>) -> Seq<T> {
    Seq::new(s.len(), |i: int| s[s.len() - 1 - i])
}

pub broadcast proof fn answer<T, C: Compare<T>>(c: C, a: T, b: T, r: Ordering)
    requires
        #[trigger] c.may(a, b, r),
        consistent::<T, C>(c),
    ensures
        (r == Ordering::Less) <==> !c.le(b, a),
        (r == Ordering::Greater) <==> !c.le(a, b),
        c.le(a, b) || c.le(b, a),
{
    reveal(consistent);
    assert(c.le(a, b) || c.le(b, a));
}

pub proof fn trans<T, C: Compare<T>>(c: C, a: T, b: T, d: T)
    requires
        consistent::<T, C>(c),
        c.le(a, b),
        c.le(b, d),
    ensures
        c.le(a, d),
{
    reveal(consistent);
}

pub proof fn total<T, C: Compare<T>>(c: C, a: T, b: T)
    requires
        consistent::<T, C>(c),
    ensures
        c.le(a, b) || c.le(b, a),
        c.le(a, a),
{
    reveal(consistent);
    assert(c.le(a, a) || c.le(a, a));
    assert(c.le(a, b) || c.le(b, a));
}

proof fn filter_none<T>(s: Seq<T>, p: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> !p(#[trigger] s[i]),
    ensures
        s.filter(p) == Seq::<T>::empty(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert(!p(s.last()));
        filter_none(s.drop_last(), p);
    }
    assert(s.filter(p) =~= Seq::<T>::empty());
}

proof fn filter_add<T>(s: Seq<T>, t: Seq<T>, p: spec_fn(T) -> bool)
    ensures
        (s + t).filter(p) == s.filter(p) + t.filter(p),
    decreases t.len(),
{
    reveal(Seq::filter);
    if t.len() == 0 {
        assert(s + t =~= s);
        assert(s.filter(p) + t.filter(p) =~= s.filter(p));
    } else {
        assert((s + t).drop_last() =~= s + t.drop_last());
        assert((s + t).last() == t.last());
        filter_add(s, t.drop_last(), p);
        assert((s + t).filter(p) =~= s.filter(p) + t.filter(p));
    }
}

pub proof fn rel_refl<T, C: Compare<T>>(c: C, s: Seq<T>)
    ensures
        rel(c, s, s),
{
    reveal(rel);
}

pub proof fn rel_trans<T, C: Compare<T>>(c: C, s: Seq<T>, t: Seq<T>, u: Seq<T>)
    requires
        rel(c, s, t),
        rel(c, t, u),
    ensures
        rel(c, s, u),
{
    reveal(rel);
    if consistent::<T, C>(c) {
        assert forall|k: T| #[trigger] ties_of(c, k, s) == ties_of(c, k, u) by {
            assert(ties_of(c, k, s) == ties_of(c, k, t));
            assert(ties_of(c, k, t) == ties_of(c, k, u));
        }
    }
}

pub proof fn rel_len<T, C: Compare<T>>(c: C, s: Seq<T>, t: Seq<T>)
    requires
        rel(c, s, t),
    ensures
        s.len() == t.len(),
{
    reveal(rel);
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert(s.to_multiset().len() == s.len());
    assert(t.to_multiset().len() == t.len());
}

/// Related parts put together are related.
pub proof fn rel_add<T, C: Compare<T>>(c: C, a: Seq<T>, a2: Seq<T>, b: Seq<T>, b2: Seq<T>)
    requires
        rel(c, a, a2),
        rel(c, b, b2),
    ensures
        rel(c, a + b, a2 + b2),
{
    reveal(rel);
    vstd::seq_lib::lemma_multiset_commutative(a, b);
    vstd::seq_lib::lemma_multiset_commutative(a2, b2);
    if consistent::<T, C>(c) {
        assert forall|k: T| #[trigger] ties_of(c, k, a + b) == ties_of(c, k, a2 + b2) by {
            let p = |x: T| eqv(c, x, k);
            filter_add(a, b, p);
            filter_add(a2, b2, p);
            assert(ties_of(c, k, a) == ties_of(c, k, a2));
            assert(ties_of(c, k, b) == ties_of(c, k, b2));
        }
    }
}

/// Two neighbouring blocks may change places if no element of one ties with an
/// element of the other. All stability arguments rest on this.
pub proof fn rel_swap<T, C: Compare<T>>(c: C, x: Seq<T>, y: Seq<T>)
    requires
        consistent::<T, C>(c) ==> forall|i: int, j: int|
            0 <= i < x.len() && 0 <= j < y.len() ==> !eqv(c, #[trigger] x[i], #[trigger] y[j]),
    ensures
        rel(c, x + y, y + x),
{
    reveal(rel);
    vstd::seq_lib::lemma_multiset_commutative(x, y);
    vstd::seq_lib::lemma_multiset_commutative(y, x);
    assert((x + y).to_multiset() =~= (y + x).to_multiset());
    if consistent::<T, C>(c) {
        assert forall|k: T| #[trigger] ties_of(c, k, x + y) == ties_of(c, k, y + x) by {
            let p = |z: T| eqv(c, z, k);
            filter_add(x, y, p);
            filter_add(y, x, p);
            if forall|i: int| 0 <= i < x.len() ==> !p(#[trigger] x[i]) {
                filter_none(x, p);
            } else {
                let i = choose|i: int| 0 <= i < x.len() && p(#[trigger] x[i]);
                assert forall|j: int| 0 <= j < y.len() implies !p(#[trigger] y[j]) by {
                    if p(y[j]) {
                        trans(c, x[i], k, y[j]);
                        trans(c, y[j], k, x[i]);
                    }
                }
                filter_none(y, p);
            }
            assert(x.filter(p) + y.filter(p) =~= y.filter(p) + x.filter(p));
        }
    }
}

/// A change inside [from, to) that keeps the elements there keeps them in any
/// wider range too.
pub proof fn rel_widen<T, C: Compare<T>>(
    c: C,
    a: Seq<T>,
    b: Seq<T>,
    from: int,
    to: int,
    lo: int,
    hi: int,
)
    requires
        0 <= lo <= from <= to <= hi <= a.len(),
        frame(a, b, from, to),
        rel(c, b.subrange(from, to), a.subrange(from, to)),
    ensures
        rel(c, b.subrange(lo, hi), a.subrange(lo, hi)),
{
    let (a1, a2, a3) = (a.subrange(lo, from), a.subrange(from, to), a.subrange(to, hi));
    let (b1, b2, b3) = (b.subrange(lo, from), b.subrange(from, to), b.subrange(to, hi));
    assert(b1 =~= a1);
    assert(b3 =~= a3);
    rel_refl(c, a1);
    rel_refl(c, a3);
    rel_add(c, b1, a1, b2, a2);
    rel_add(c, b1 + b2, a1 + a2, b3, a3);
    assert(a1 + a2 + a3 =~= a.subrange(lo, hi));
    assert(b1 + b2 + b3 =~= b.subrange(lo, hi));
}

} // verus!
