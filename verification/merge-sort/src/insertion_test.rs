//! Run-time test of the two trusted insertion sorts against their contract.
use crate::insertion::*;
use crate::cost::Meter;
use crate::recorder::*;
use core::cmp::Ordering;
use std::cell::RefCell;
use std::rc::Rc;

const PAD: usize = 3;
const MARK: Elem = (u32::MAX, u32::MAX);

/// Runs both functions on `keys` and returns the two sorted ranges. Checks
/// that nothing outside the target range and nothing in the source changes.
fn run(keys: &[u32], make: &dyn Fn() -> Recorder) -> [Vec<Elem>; 2] {
    let len = keys.len();
    let mut src = vec![MARK; PAD];
    src.extend(keys.iter().enumerate().map(|(i, &k)| (k, i as u32)));
    src.extend([MARK; PAD]);

    let mut a = src.clone();
    insertion_sort_small(&mut a, &make(), PAD as u32, len as u32, &mut Meter::new());
    assert!(a.len() == src.len() && a[..PAD] == src[..PAD] && a[PAD + len..] == src[PAD + len..]);

    let to = PAD + 2;
    let mut dest = vec![MARK; to + len + PAD];
    insertion_sort_small_move(&src, &mut dest, &make(), PAD as u32, len as u32, to as u32, &mut Meter::new());
    assert!(dest.len() == to + len + PAD);
    assert!(dest[..to].iter().chain(&dest[to + len..]).all(|&x| x == MARK));

    [a[PAD..PAD + len].to_vec(), dest[to..to + len].to_vec()]
}

fn by_key() -> Recorder {
    recorder(|a, b| a.0.cmp(&b.0))
}

/// Sorted by key and, among ties, by position; and every element once.
fn check_sorted(keys: &[u32]) {
    let mut want: Vec<Elem> = keys.iter().enumerate().map(|(i, &k)| (k, i as u32)).collect();
    want.sort_by_key(|x| (x.0, x.1));
    for got in run(keys, &by_key) {
        assert_eq!(got, want, "keys {keys:?}");
    }
}

fn permutations(p: &mut Vec<u32>, k: usize, f: &mut dyn FnMut(&[u32])) {
    if k == p.len() {
        return f(p);
    }
    for i in k..p.len() {
        p.swap(k, i);
        permutations(p, k + 1, f);
        p.swap(k, i);
    }
}

/// Every array of `len` keys below `base`.
fn arrays(len: usize, base: u32, f: &mut dyn FnMut(&[u32])) {
    let mut keys = vec![0; len];
    loop {
        f(&keys);
        let Some(i) = keys.iter().rposition(|&k| k + 1 < base) else { return };
        keys[i] += 1;
        keys[i + 1..].fill(0);
    }
}

/// Every possible sequence of answers, consistent or not: the sorts only ask
/// "is it #less?", so all paths through them are the yes/no sequences they can
/// be led along. Each path must give every element once, and make no more
/// calls than the contract says.
fn all_answers(len: usize) -> (usize, usize) {
    let (mut paths, mut most) = (0, 0);
    for which in 0..2 {
        let mut plan: Vec<bool> = vec![];
        loop {
            let asked = Rc::new(RefCell::new((0usize, plan.clone())));
            let shared = asked.clone();
            let make = move || {
                let s = shared.clone();
                s.borrow_mut().0 = 0;
                recorder(move |_, _| {
                    let mut s = s.borrow_mut();
                    let i = s.0;
                    s.0 += 1;
                    if i == s.1.len() {
                        s.1.push(false);
                    }
                    if s.1[i] { Ordering::Less } else { Ordering::Greater }
                })
            };
            let keys = vec![0; len];
            let mut src = vec![MARK; PAD];
            src.extend(keys.iter().enumerate().map(|(i, &k)| (k, i as u32)));
            let mut out = vec![MARK; PAD + len];
            if which == 0 {
                out = src.clone();
                insertion_sort_small(&mut out, &make(), PAD as u32, len as u32, &mut Meter::new());
            } else {
                insertion_sort_small_move(&src, &mut out, &make(), PAD as u32, len as u32, PAD as u32, &mut Meter::new());
            }
            let mut seen: Vec<u32> = out[PAD..].iter().map(|x| x.1).collect();
            seen.sort();
            assert_eq!(seen, (0..len as u32).collect::<Vec<_>>());
            paths += 1;
            // The next path: turn the last "no" into "yes".
            let (used, mut p) = asked.borrow().clone();
            // The trusted bound on the calls.
            assert!(used <= len * (len - 1) / 2);
            most = most.max(used);
            p.truncate(used);
            while p.last() == Some(&true) {
                p.pop();
            }
            match p.last_mut() {
                None => break,
                Some(x) => *x = true,
            }
            plan = p;
        }
    }
    (paths, most)
}

pub fn main() {
    let workers: Vec<_> = (1..=8usize)
        .map(|len| {
            std::thread::spawn(move || {
                let (mut perms, mut small, mut all) = (0, 0, 0);
                permutations(&mut (0..len as u32).collect(), 0, &mut |k| {
                    check_sorted(k);
                    perms += 1;
                });
                arrays(len, 3, &mut |k| {
                    check_sorted(k);
                    small += 1;
                });
                // Keys below `len` give every way `len` elements can be ordered
                // and tied.
                arrays(len, len as u32, &mut |k| {
                    check_sorted(k);
                    all += 1;
                });
                let (paths, most) = all_answers(len);
                format!("length {len}: {perms} permutations, {small} arrays of keys 0-2, {all} arrays of keys below {len}, {paths} answer paths with at most {most} calls")
            })
        })
        .collect();
    for w in workers {
        println!("{}", w.join().unwrap());
    }
    println!("insertion sorts: OK");
}
