//! Prints one line per test case: the number of `compare` calls, a hash of
//! which elements each call got, in order, and a hash of the result.
//! compare/Trace.mo.template does the same with the original Motoko; the two outputs
//! must be equal. Keep the generators in the two files the same.
use crate::cost::Meter;
use crate::recorder::*;
use crate::sort::sort_in_place;
use core::cmp::Ordering;
use std::cell::RefCell;
use std::rc::Rc;

struct Rng(u32);

impl Rng {
    fn next(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 17;
        self.0 ^= self.0 << 5;
        self.0
    }
    fn below(&mut self, n: u32) -> u32 {
        self.next() % n
    }
}

fn seed_of(a: u32, b: u32, c: u32) -> u32 {
    (a.wrapping_mul(2654435761) ^ b.wrapping_mul(40503) ^ c.wrapping_mul(69069)) | 1
}

fn long_run(n: u32) -> u32 {
    if n < 36 { 9 } else if n < 64 { n / 4 } else if n < 256 { 32 } else if n < 8192 { n / 8 } else { n / (32 - n.leading_zeros()) }
}

fn keys(pattern: u32, n: u32, seed: u32) -> Vec<u32> {
    let mut r = Rng(seed_of(pattern, n, seed));
    let mut k = vec![0u32; n as usize];
    if pattern <= 7 {
        for i in 0..n {
            k[i as usize] = match pattern {
                0 => r.below(1000000),
                1 => r.below(4),
                2 => i,
                3 => n - i,
                4 => (n - i) / 3,
                5 => 7,
                6 => if i + 1 + seed * 3 < n { i / 2 } else { r.below(n) },
                _ => if i < n / 3 || i > n - n / 4 { i } else { r.below(n) },
            };
        }
        return k;
    }
    // Runs one after the other: 8 of any length, 9 of about longRun elements,
    // 10 long ones, 11 with few distinct keys.
    let long = long_run(n);
    let mut i = 0;
    let mut v = r.below(100) + 1000000;
    while i < n {
        let len = match pattern {
            8 => 1 + r.below(n / 2 + 1),
            9 => long / 2 + r.below(long + 4),
            10 => long + r.below(2 * long),
            _ => 1 + r.below(long * 2),
        };
        let shape = r.below(5);
        let step = if pattern == 11 { 5 } else { 2 };
        let mut j = 0;
        while j < len && i < n {
            // The first element of a run often ties with the end of the last.
            if j > 0 || r.below(3) == 0 {
                match shape {
                    0 => v += 1,
                    1 => v -= 1,
                    2 => if r.below(step) == 0 { v += 1 },
                    3 => if r.below(step) == 0 { v -= 1 },
                    _ => v = 1000000 + r.below(50),
                }
            }
            k[i as usize] = v;
            i += 1;
            j += 1;
        }
    }
    k
}

struct State {
    calls: u32,
    h1: u32,
    h2: u32,
    rng: Rng,
    left: u32,
    answer: u32,
}

/// How `compare` answers: 0 by key; 1 at random; 2 at random in long streaks,
/// so that long false runs appear; 3 in a circle, which is not transitive.
fn answer(mode: u32, s: &mut State, a: Elem, b: Elem) -> Ordering {
    let of = |x| match x { 0 => Ordering::Less, 1 => Ordering::Equal, _ => Ordering::Greater };
    match mode {
        0 => a.0.cmp(&b.0),
        1 => of(s.rng.below(3)),
        2 => {
            if s.left == 0 {
                s.left = 1 + s.rng.below(60);
                s.answer = s.rng.below(3);
            }
            s.left -= 1;
            of(s.answer)
        }
        _ => of((a.0 % 3 + 4 - b.0 % 3) % 3),
    }
}

fn case(label: &str, keys: Vec<u32>, extra: u32, mode: u32, seed: u32) {
    let n = keys.len() as u32;
    let mut a: Vec<Elem> = keys.into_iter().enumerate().map(|(i, k)| (k, i as u32)).collect();
    for i in 0..extra {
        a.push((i, n + i));
    }
    let input = a.clone();
    let state = Rc::new(RefCell::new(State { calls: 0, h1: 1, h2: 1, rng: Rng(seed_of(mode, n, seed)), left: 0, answer: 0 }));
    let s = state.clone();
    let compare = recorder(move |x, y| {
        let mut s = s.borrow_mut();
        s.calls += 1;
        s.h1 = (s.h1 ^ x.1).wrapping_mul(16777619);
        s.h1 = (s.h1 ^ y.1).wrapping_mul(16777619);
        s.h2 = s.h2.wrapping_mul(1664525).wrapping_add(x.1.wrapping_mul(65537) ^ y.1).rotate_left(7);
        answer(mode, &mut s, x, y)
    });
    sort_in_place(&mut a, n, &compare, &mut Meter::new());

    // The Rust result is also checked by itself.
    if mode == 0 {
        let mut want = input.clone();
        want[..n as usize].sort_by_key(|x| (x.0, x.1));
        assert!(a == want, "wrong result: {label}");
    } else {
        let mut ids: Vec<u32> = a[..n as usize].iter().map(|x| x.1).collect();
        ids.sort();
        assert!(ids.iter().copied().eq(0..n) && a[n as usize..] == input[n as usize..], "lost element: {label}");
    }
    let (mut r1, mut r2) = (1u32, 1u32);
    for x in &a {
        r1 = (r1 ^ x.1).wrapping_mul(16777619);
        r2 = r2.wrapping_mul(1664525).wrapping_add(x.1.wrapping_mul(65537) ^ x.0).rotate_left(7);
    }
    let s = state.borrow();
    // The proved bound: n * log2(n) + 10.5 * n calls.
    let log = if n <= 1 { 0 } else { 32 - (n - 1).leading_zeros() } as u64;
    assert!(2 * s.calls as u64 <= 2 * n as u64 * log + 21 * n as u64, "too many calls: {label}");
    println!("{label} calls={} {} {} result={r1} {r2}", s.calls, s.h1, s.h2);
}

fn small(n: u32, base: u32) {
    let total = base.pow(n);
    for code in 0..total {
        let mut c = code;
        let k = (0..n).map(|_| { let d = c % base; c /= base; d }).collect();
        case(&format!("small {n} {base} {code}"), k, 0, 0, 0);
    }
}

fn patterns(from: u32, to: u32, step: u32, seeds: u32) {
    let mut n = from;
    while n < to {
        for pattern in 0..12 {
            for seed in 0..seeds {
                for mode in 0..4 {
                    // Bad answers do not depend on the order of the keys.
                    if mode == 0 || mode == 3 || pattern < 2 {
                        case(&format!("p{pattern} n={n} seed={seed} mode={mode}"), keys(pattern, n, seed), n % 3, mode, seed);
                    }
                }
            }
        }
        n += step;
    }
}

pub fn main() {
    let part: u32 = std::env::args().nth(2).unwrap().parse().unwrap();
    match part {
        // Every order and every tie of up to 6 elements, and keys 0-2 up to 9.
        0 => { for n in 0..7 { small(n, n.max(1)) }; for n in 7..10 { small(n, 3) } }
        1 => patterns(7, 40, 1, 60),
        2 => patterns(40, 72, 1, 60),
        3 => patterns(72, 300, 1, 12),
        4 => patterns(500, 2100, 97, 40),
        5 => patterns(8180, 8200, 3, 12),
        6 => patterns(8190, 8194, 1, 20),
        _ => patterns(16380, 16390, 4, 12),
    }
}
