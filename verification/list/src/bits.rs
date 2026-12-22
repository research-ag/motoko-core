//! The machine arithmetic of List.mo, and proofs that it computes the layout.
use crate::layout::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;
use vstd::std_specs::bits::*;

verus! {

/// Motoko's `x <>> s` on Nat64: rotate right by `s` mod 64.
pub fn rotr64(x: u64, s: u64) -> (r: u64)
    ensures
        r == (if s & 63 == 0 { x } else { (x >> (s & 63)) | (x << ((64 - (s & 63)) as u64)) }),
{
    let t = s & 63;
    assert(t < 64) by (bit_vector)
        requires
            t == s & 63,
    ;
    if t == 0 { x } else { (x >> t) | (x << (64 - t)) }
}

/// Motoko's `x <>> s` on Nat32.
pub fn rotr32(x: u32, s: u32) -> (r: u32)
    ensures
        r == (if s & 31 == 0 { x } else { (x >> (s & 31)) | (x << ((32 - (s & 31)) as u32)) }),
{
    let t = s & 31;
    assert(t < 32) by (bit_vector)
        requires
            t == s & 31,
    ;
    if t == 0 { x } else { (x >> t) | (x << (32 - t)) }
}

pub fn clz64(x: u64) -> (r: u64)
    ensures
        r <= 64,
        x == 0 <==> r == 64,
        r < 64 ==> x >> ((63 - r) as u64) == 1,
{
    broadcast use axiom_u64_leading_zeros;

    let r = x.leading_zeros();
    proof {
        if 0 < r < 64 {
            assert(x >> ((63 - r) as u64) == 1) by (bit_vector)
                requires
                    0 < r < 64,
                    x >> ((64 - r) as u64) == 0,
                    (x >> ((63 - r) as u64)) & 1 != 0,
            ;
        } else if r == 0 {
            assert(x >> 63u64 == 1) by (bit_vector)
                requires
                    (x >> 63u64) & 1 != 0,
            ;
        }
    }
    r as u64
}

pub fn clz32(x: u32) -> (r: u32)
    ensures
        r <= 32,
        x == 0 <==> r == 32,
        r < 32 ==> x >> ((31 - r) as u32) == 1,
{
    broadcast use axiom_u32_leading_zeros;

    let r = x.leading_zeros();
    proof {
        if 0 < r < 32 {
            assert(x >> ((31 - r) as u32) == 1) by (bit_vector)
                requires
                    0 < r < 32,
                    x >> ((32 - r) as u32) == 0,
                    (x >> ((31 - r) as u32)) & 1 != 0,
            ;
        } else if r == 0 {
            assert(x >> 31u32 == 1) by (bit_vector)
                requires
                    (x >> 31u32) & 1 != 0,
            ;
        }
    }
    r
}

pub proof fn shl_is_pow2(h: u64)
    requires
        h < 64,
    ensures
        (1u64 << h) == pow2(h as nat),
{
    vstd::bits::lemma_u64_pow2_no_overflow(h as nat);
    vstd::bits::lemma_u64_shl_is_mul(1, h);
}

/// From the bits of `i` to its place: with h position bits and c = 2^h, block
/// (i >> h) + c and position i mod c.
pub proof fn place_from_bits(i: u64, h: u64, c: u64, x: u64, a: u64, b: u64)
    requires
        h <= 32,
        c == 1u64 << h,
        x == i >> h,
        b == i & sub(c, 1),
        a == x + c,
        x < 2 * c,
        c > 1 ==> c <= 2 * x,
    ensures
        place(i as int) == (a as int, b as int),
        b < cap(a as int),
{
    shl_is_pow2(h);
    vstd::bits::lemma_u64_shr_is_div(i, h);
    lemma_pow2_pos(h as nat);
    vstd::bits::lemma_u64_low_bits_mask_is_mod(i, h as nat);
    vstd::bits::lemma_low_bits_mask_values();
    assert(vstd::bits::low_bits_mask(h as nat) == c - 1);
    cap_unique(a as int, c as int, h as nat);
    let (ii, cc, xx, bb) = (i as int, c as int, x as int, b as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ii, cc);
    assert((xx + cc) * cc - cc * cc == cc * xx) by (nonlinear_arith);
    reveal(start);
    place_unique(ii, a as int, bb);
}

/// `locate`: `lz` is the number of leading zeros of `i`.
pub proof fn locate_even(i: u64, lz: u64)
    requires
        lz <= 64,
        i == 0 <==> lz == 64,
        lz < 64 ==> i >> ((63 - lz) as u64) == 1,
        lz & 1 == 0,
    ensures
        ({
            let a = ((i << (lz >> 1)) >> 32) ^ (0x1_0000_0000u64 >> (lz >> 1));
            let b = i & (0xFFFF_FFFFu64 >> (lz >> 1));
            place(i as int) == (a as int, b as int) && b < cap(a as int)
        }),
{
    let k = lz >> 1;
    assert(k <= 32 && lz == 2 * k) by (bit_vector)
        requires
            lz <= 64,
            lz & 1 == 0,
            k == lz >> 1,
    ;
    let h = (32 - k) as u64;
    let c = 1u64 << h;
    let x = i >> h;
    let a = ((i << k) >> 32) ^ (0x1_0000_0000u64 >> k);
    let b = i & (0xFFFF_FFFFu64 >> k);
    if lz == 64 {
        assert(a == 1 && b == 0 && x == 0 && c == 1) by (bit_vector)
            requires
                i == 0,
                k == 32,
                h == 0,
                c == 1u64 << h,
                x == i >> h,
                a == ((i << k) >> 32) ^ (0x1_0000_0000u64 >> k),
                b == i & (0xFFFF_FFFFu64 >> k),
        ;
    } else {
        assert(i >> sub(63, mul(2, k)) == 1);
        assert(x < c && c <= mul(2, x) && c <= 0x1_0000_0000 && a == add(x, c)) by (bit_vector)
            requires
                k < 32,
                h == sub(32, k),
                i >> sub(63, mul(2, k)) == 1,
                c == 1u64 << h,
                x == i >> h,
                a == ((i << k) >> 32) ^ (0x1_0000_0000u64 >> k),
        ;
    }
    assert(b == i & sub(c, 1)) by (bit_vector)
        requires
            k <= 32,
            h == sub(32, k),
            c == 1u64 << h,
            b == i & (0xFFFF_FFFFu64 >> k),
    ;
    place_from_bits(i, h, c, x, a, b);
}

pub proof fn locate_odd(i: u64, lz: u64)
    requires
        lz <= 64,
        i == 0 <==> lz == 64,
        lz < 64 ==> i >> ((63 - lz) as u64) == 1,
        lz & 1 != 0,
    ensures
        ({
            let a = ((i << (lz >> 1)) >> 31) ^ (0x1_8000_0000u64 >> (lz >> 1));
            let b = i & (0x7FFF_FFFFu64 >> (lz >> 1));
            place(i as int) == (a as int, b as int) && b < cap(a as int)
        }),
{
    let k = lz >> 1;
    assert(k <= 31 && lz == 2 * k + 1) by (bit_vector)
        requires
            lz <= 64,
            lz & 1 != 0,
            k == lz >> 1,
    ;
    let h = (31 - k) as u64;
    let c = 1u64 << h;
    let x = i >> h;
    let a = ((i << k) >> 31) ^ (0x1_8000_0000u64 >> k);
    let b = i & (0x7FFF_FFFFu64 >> k);
    assert(i >> sub(62, mul(2, k)) == 1);
    assert(c <= x && x < mul(2, c) && c <= 0x8000_0000 && a == add(x, c)) by (bit_vector)
        requires
            k <= 31,
            h == sub(31, k),
            i >> sub(62, mul(2, k)) == 1,
            c == 1u64 << h,
            x == i >> h,
            a == ((i << k) >> 31) ^ (0x1_8000_0000u64 >> k),
    ;
    assert(b == i & sub(c, 1)) by (bit_vector)
        requires
            k <= 31,
            h == sub(31, k),
            c == 1u64 << h,
            b == i & (0x7FFF_FFFFu64 >> k),
    ;
    place_from_bits(i, h, c, x, a, b);
}

/// `locate`: data block and position of element `i`.
pub fn locate(i: u64) -> (r: (u64, u64))
    ensures
        place(i as int) == (r.0 as int, r.1 as int),
        r.1 < cap(r.0 as int),
{
    let lz = clz64(i);
    let lz2 = lz >> 1;
    assert(lz2 <= 32) by (bit_vector)
        requires
            lz <= 64,
            lz2 == lz >> 1,
    ;
    if lz & 1 == 0 {
        proof { locate_even(i, lz); }
        (((i << lz2) >> 32) ^ (0x1_0000_0000 >> lz2), i & (0xFFFF_FFFF >> lz2))
    } else {
        proof { locate_odd(i, lz); }
        (((i << lz2) >> 31) ^ (0x1_8000_0000 >> lz2), i & (0x7FFF_FFFF >> lz2))
    }
}

/// The arithmetic of `size`: the number of elements before a place.
pub fn index_of(block_index: u64, element_index: u64) -> (r: u64)
    requires
        1 <= block_index <= MAX_BLOCK,
        element_index < cap(block_index as int),
        start(block_index as int) + element_index <= MAX_SIZE,
    ensures
        r == start(block_index as int) + element_index,
{
    let d = block_index;
    let q = d.wrapping_mul(0xAAAA_AAAB) >> 33;
    proof {
        let p = d * 0xAAAA_AAAB;
        assert(p < 0x1_0000_0000_0000_0000);
        let t = d.wrapping_mul(0xAAAA_AAAB);
        assert(t == p);
        assert(t >> 33 == t / 0x2_0000_0000) by (bit_vector);
        assert(q == d / 3);
    }
    let lz = clz64(q);
    let one = rotr64(1, lz);
    let x = d.wrapping_sub(one);
    let y = rotr64(x, lz);
    proof {
        let c = one;
        let h = (64 - lz) as u64;
        if lz == 64 {
            assert(64u64 & 63 == 0) by (bit_vector);
            assert(c == 1 && y == x);
            lemma2_to64();
            cap_unique(d as int, 1, 0);
        } else {
            assert(lz >= 33 && c == 1u64 << h && q < c && c <= mul(2, q) && c <= 0x8000_0000 && lz & 63 == lz)
                by (bit_vector)
                requires
                    lz < 64,
                    q <= 0x4000_0000,
                    q >> sub(63, lz) == 1,
                    h == sub(64, lz),
                    c == (if lz & 63 == 0 { 1u64 } else { (1u64 >> (lz & 63)) | (1u64 << sub(64, lz & 63)) }),
            ;
            shl_is_pow2(h);
            cap_unique(d as int, c as int, h as nat);
            assert(x == d - c);
            assert(y == x << h) by (bit_vector)
                requires
                    33 <= lz < 64,
                    h == sub(64, lz),
                    x < 0x1_0000_0000,
                    y == (if lz & 63 == 0 { x } else { (x >> (lz & 63)) | (x << sub(64, lz & 63)) }),
            ;
            assert(x * c <= 0x8000_0000_0000_0000) by (nonlinear_arith)
                requires
                    0 <= x <= 0x1_0000_0000,
                    0 <= c <= 0x8000_0000,
            ;
            vstd::bits::lemma_u64_shl_is_mul(x, h);
        }
        let (dd, cc) = (d as int, c as int);
        assert((dd - cc) * cc == dd * cc - cc * cc) by (nonlinear_arith);
        assert(y == start(dd)) by {
            reveal(start);
        }
    }
    y.wrapping_add(element_index)
}

/// The arithmetic of `dataBlockSize`.
pub fn block_capacity(block_index: u32) -> (r: u32)
    requires
        1 <= block_index < MAX_BLOCK,
    ensures
        r == cap(block_index as int),
{
    let q = block_index / 3;
    let lz = clz32(q);
    let c = rotr32(1, lz);
    proof {
        if lz == 32 {
            assert(32u32 & 31 == 0) by (bit_vector);
            lemma2_to64();
            cap_unique(block_index as int, 1, 0);
        } else {
            let h = (32 - lz) as u32;
            assert(lz >= 2 && c == 1u32 << h && q < c && c <= mul(2, q) && h < 32) by (bit_vector)
                requires
                    lz < 32,
                    q < 0x4000_0000,
                    q >> sub(31, lz) == 1,
                    h == sub(32, lz),
                    c == (if lz & 31 == 0 { 1u32 } else { (1u32 >> (lz & 31)) | (1u32 << sub(32, lz & 31)) }),
            ;
            vstd::bits::lemma_u32_pow2_no_overflow(h as nat);
            vstd::bits::lemma_u32_shl_is_mul(1, h);
            cap_unique(block_index as int, c as int, h as nat);
        }
    }
    c
}

/// 2^s * 2 and 2^s * 3 are on the ladder, next to each other.
proof fn ladder_pow2(s: nat)
    ensures
        ladder((2 * pow2(s)) as int),
        ladder((3 * pow2(s)) as int),
        next((2 * pow2(s)) as int) == 3 * pow2(s),
        next((3 * pow2(s)) as int) == 4 * pow2(s),
        pow2(s) >= 1,
    decreases s,
{
    lemma2_to64();
    if s > 0 {
        ladder_pow2((s - 1) as nat);
        lemma_pow2_unfold(s);
        ladder_double((2 * pow2((s - 1) as nat)) as int);
        ladder_double((3 * pow2((s - 1) as nat)) as int);
    } else {
        reveal_with_fuel(next, 3);
    }
}

/// The two top bits of `b`, which decide where it is on the ladder.
proof fn top_bits(b: u32, lz: u32) -> (p: u32)
    requires
        2 <= b,
        lz < 32,
        b >> ((31 - lz) as u32) == 1,
    ensures
        lz <= 30,
        p >= 1,
        2 * p <= b < 4 * p,
        ladder(2 * p),
        ladder(3 * p),
        next(2 * p) == 3 * p,
        next(3 * p) == 4 * p,
        p == 1u32 << ((30 - lz) as u32),
{
    assert(lz <= 30) by (bit_vector)
        requires
            2 <= b,
            lz < 32,
            b >> sub(31, lz) == 1,
    ;
    let s = (30 - lz) as u32;
    let p = 1u32 << s;
    assert(p >= 1 && p <= 0x4000_0000 && mul(2, p) <= b && b / 2 < mul(2, p)) by (bit_vector)
        requires
            lz <= 30,
            b >> sub(31, lz) == 1,
            s == sub(30, lz),
            p == 1u32 << s,
    ;
    vstd::bits::lemma_u32_pow2_no_overflow(s as nat);
    vstd::bits::lemma_u32_shl_is_mul(1, s);
    ladder_pow2(s as nat);
    p
}

/// `newIndexBlockLength`: the length of an index block with room for block
/// `block_index`.
pub fn new_index_block_length(block_index: u32) -> (r: u64)
    requires
        block_index < MAX_BLOCK,
    ensures
        block_index < r <= MAX_BLOCK,
        ladder(r as int),
        block_index >= 1 ==> r <= 2 * block_index,
        block_index >= 1 && ladder(block_index as int) ==> r == next(block_index as int),
{
    if block_index <= 1 {
        2
    } else {
        let lz = clz32(block_index);
        let ghost p = top_bits(block_index, lz);
        let s = 30 - lz;
        let r = ((block_index >> s).wrapping_add(1)) << s;
        proof {
            let b = block_index;
            let t = b >> s;
            assert(t == 2 || t == 3) by (bit_vector)
                requires
                    lz <= 30,
                    b >> sub(31, lz) == 1,
                    s == sub(30, lz),
                    t == b >> s,
            ;
            assert(p <= 0x4000_0000 && (t == 3 ==> p <= 0x2000_0000)) by (bit_vector)
                requires
                    s <= 30,
                    b < 0xC000_0000,
                    t == b >> s,
                    p == 1u32 << s,
            ;
            assert((t == 2 ==> r == mul(3, p) && b < mul(3, p)) && (t == 3 ==> r == mul(4, p) && b >= mul(3, p)))
                by (bit_vector)
                requires
                    s <= 30,
                    b < 0xC000_0000,
                    t == b >> s,
                    t == 2 || t == 3,
                    p == 1u32 << s,
                    r == add(t, 1) << s,
            ;
            if ladder(b as int) {
                if t == 2 && b > 2 * p {
                    next_gap(2 * p, b as int);
                } else if t == 3 && b > 3 * p {
                    next_gap(3 * p, b as int);
                }
            }
            if t == 2 {
                max_size();
            } else {
                next_facts(3 * p);
            }
        }
        r as u64
    }
}

/// The test in `shrinkIndexBlockIfNeeded`: only the two top bits may be set.
pub fn is_on_ladder(block_index: u32) -> (r: bool)
    requires
        block_index >= 2,
    ensures
        r == ladder(block_index as int),
{
    let lz = clz32(block_index);
    let ghost p = top_bits(block_index, lz);
    let r = (block_index << lz) << 2 == 0;
    proof {
        let b = block_index;
        assert(r == (b == mul(2, p) || b == mul(3, p))) by (bit_vector)
            requires
                lz <= 30,
                b >> sub(31, lz) == 1,
                p == 1u32 << sub(30, lz),
                r == ((b << lz) << 2 == 0),
        ;
        assert(p <= 0x4000_0000) by (bit_vector)
            requires
                lz <= 30,
                p == 1u32 << sub(30, lz),
        ;
        if ladder(b as int) {
            if b > 3 * p {
                next_gap(3 * p, b as int);
            } else if b > 2 * p {
                next_gap(2 * p, b as int);
            }
        }
    }
    r
}

} // verus!
