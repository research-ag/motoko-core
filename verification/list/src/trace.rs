//! Runs calls on Lists and prints hashes of the answers, of the memory each call
//! allocates and of the layout.
//! compare/Trace.mo.template does the same with the original List.mo; the two
//! outputs must be equal. Keep the two files the same.
use crate::bits::*;
use crate::calls::*;
use crate::cost::Meter;
use crate::list::*;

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

struct Test {
    list: List<u32>,
    meter: Meter,
    rng: Rng,
    hash: u64,
    calls: u32,
    most: u64,
    bytes: u64,
}

impl Test {
    fn mix(&mut self, x: u64) {
        self.hash = (self.hash ^ x).wrapping_mul(0x100_0000_01B3);
        self.hash ^= self.hash >> 29;
    }

    fn element(&mut self, x: Option<u32>) {
        match x {
            None => self.mix(1),
            Some(x) => self.mix(x as u64 + 2),
        }
    }

    /// Everything about the layout, with the contents of the slots if `slots`.
    fn layout(&mut self, slots: bool) {
        self.mix(self.list.block_index);
        self.mix(self.list.element_index);
        self.mix(self.list.blocks.len() as u64);
        for b in 0..self.list.blocks.len() {
            self.mix(self.list.blocks[b].len() as u64);
            if slots {
                for j in 0..self.list.blocks[b].len() {
                    self.element(self.list.blocks[b][j]);
                }
            }
        }
    }

    fn call(&mut self, c: Call<u32>) {
        let before = self.meter.allocated();
        let a = call(&mut self.list, c, &mut self.meter);
        let after = self.meter.allocated();
        match a {
            Answer::Done => {}
            Answer::Trapped => panic!("trap"),
            Answer::Number(n) => self.mix(n),
            Answer::Bool(b) => self.mix(b as u64),
            Answer::Element(x) => self.element(x),
        }
        // An array of n slots takes n + 3 words in Motoko. An index from 2^61 on
        // is itself an object in the heap there, so those calls are left out.
        if !matches!(c, Call::Get(i) if i >= 1 << 61) {
            let bytes = 8 * (after.0 - before.0 + 3 * (after.1 - before.1));
            self.mix(bytes);
            self.bytes += bytes;
        }
        self.calls += 1;
        self.layout(self.calls % 64 == 0);
        let n = self.list.size(&mut self.meter);
        self.most = self.most.max(n);
    }

    fn add(&mut self) {
        let x = self.rng.next();
        self.call(Call::Add(x));
    }

    fn look(&mut self) {
        let n = self.list.size(&mut self.meter);
        self.call(Call::Size);
        self.call(Call::IsEmpty);
        self.call(Call::First);
        self.call(Call::Last);
        let i = self.rng.below(n as u32 + 3) as u64;
        self.call(Call::Get(i as u128));
        self.call(Call::Get(n as u128));
        self.call(Call::Get((1u128 << 64) + i as u128));
        self.call(Call::Get(1u128 << (i % 64)));
        if n > 0 {
            let i = self.rng.below(n as u32) as u64;
            self.call(Call::At(i));
            self.call(Call::At(n - 1));
            let x = self.rng.next();
            self.call(Call::Put(i, x));
            self.call(Call::At(i));
        }
    }

    fn line(&mut self, name: &str, a: u64) {
        self.layout(true);
        println!("{name} {a}: calls={} most={} bytes={} hash={}", self.calls, self.most, self.bytes, self.hash);
    }
}

fn new_test(seed: u32) -> Test {
    let mut meter = Meter::new();
    let list = List::empty(&mut meter);
    Test { list, meter, rng: Rng(seed.wrapping_mul(2654435761) | 1), hash: 0, calls: 0, most: 0, bytes: 0 }
}

/// Go to size `n`, back and forth around it, and down to 0 again.
fn around(n: u64) {
    let mut t = new_test(n as u32 + 1);
    for _ in 0..n {
        t.add();
    }
    for r in 1..=6 {
        for _ in 0..r {
            t.add();
        }
        t.look();
        for _ in 0..2 * r {
            t.call(Call::RemoveLast);
        }
        t.look();
        for _ in 0..r {
            t.add();
        }
    }
    for _ in 0..n + 14 {
        t.call(Call::RemoveLast);
    }
    t.look();
    t.line("around", n);
}

/// Random calls, for a while mostly `add`, then mostly `removeLast`.
fn walk(seed: u32) {
    let mut t = new_test(seed + 1000);
    for _ in 0..40 {
        let up = t.rng.below(100);
        let len = t.rng.below(1200);
        for _ in 0..len {
            let r = t.rng.below(100);
            if r < 4 {
                t.look();
            } else if t.rng.below(100) < up {
                t.add();
            } else {
                t.call(Call::RemoveLast);
            }
        }
        if t.rng.below(12) == 0 {
            t.call(Call::Clear);
        }
    }
    t.line("walk", seed as u64);
}

/// The position arithmetic, on indices far beyond any List in memory.
fn positions(part: u32) {
    let mut t = new_test(part + 77);
    for k in 0..64 {
        for d in 0..200u64 {
            let near = [1u64 << k, 3 << k][(d % 2) as usize].wrapping_add(d / 2).wrapping_sub(50);
            let any = (((t.rng.next() as u64) << 32) | t.rng.next() as u64) >> k;
            for i in [near, any] {
                let (a, b) = locate(i);
                t.mix(a);
                t.mix(b);
                if i < 1 << 61 {
                    let n = index_of(a, b);
                    assert!(n == i);
                    t.mix(n);
                    t.mix(block_capacity(a as u32) as u64);
                    t.mix(new_index_block_length(a as u32));
                }
            }
        }
        println!("positions {k}: hash={}", t.hash);
    }
}

pub fn main(part: u32) {
    for n in 0..400 {
        if n % 8 == part {
            around(n as u64);
        }
    }
    // Block 3 * 2^k begins at 2 * 4^k, block 2^(k+1) at 4^k: where the data
    // blocks double and where the index block is full.
    let mut i = 0;
    for k in 4..7 {
        for n in [1u64 << (2 * k), 2 << (2 * k)] {
            for d in 0..5 {
                if i % 8 == part {
                    around(n + d - 2);
                }
                i += 1;
            }
        }
    }
    for s in 0..6 {
        walk(part + 8 * s);
    }
    positions(part);
}
