//! The core of List.mo: empty, size, isEmpty, get, at, put, add, removeLast,
//! clear, first and last, with the helpers they use.
use crate::bits::*;
use crate::cost::*;
use crate::layout::*;
use vstd::prelude::*;

verus! {

/// Types.List. A Motoko `[var ?T]` is a `Vec<Option<T>>` here.
pub struct List<T> {
    pub blocks: Vec<Vec<Option<T>>>,
    pub block_index: u64,
    pub element_index: u64,
}

/// What a method returns where the Motoko traps.
pub struct Trap;

impl<T> List<T> {
    /// The number of elements, from the two position fields.
    pub open spec fn len(&self) -> int {
        start(self.block_index as int) + self.element_index
    }

    /// The list as a sequence: what the methods are specified by.
    pub open spec fn view(&self) -> Seq<T> {
        Seq::new(self.len() as nat, |i: int| self.blocks@[place(i).0]@[place(i).1]->Some_0)
    }

    /// The sizes of the index block and of the data blocks.
    pub open spec fn shape(&self) -> bool {
        let b = self.block_index as int;
        let n = self.blocks.len() as int;
        &&& 1 <= b <= n <= MAX_BLOCK
        &&& ladder(n)
        &&& n / 2 <= b
        &&& self.element_index < cap(b)
        &&& self.len() <= MAX_SIZE
        &&& self.blocks@[0].len() == 0
        // The blocks before the insertion point are full size, that block and
        // the one after it may be there, and the others are not.
        &&& forall|i: int| 1 <= i < b ==> (#[trigger] self.blocks@[i]).len() == cap(i)
        &&& forall|i: int| b <= i < n ==> (#[trigger] self.blocks@[i]).len() == 0 || self.blocks@[i].len() == cap(i)
        &&& forall|i: int| b + 1 < i < n ==> (#[trigger] self.blocks@[i]).len() == 0
        &&& b + 1 < n && self.blocks@[b + 1].len() > 0 ==> self.blocks@[b].len() > 0
        &&& self.element_index > 0 ==> b < n && self.blocks@[b].len() > 0
    }

    /// A slot holds an element exactly when it is before the insertion point.
    pub open spec fn filled(&self) -> bool {
        forall|i: int, j: int|
            0 <= i < self.blocks.len() && 0 <= j < self.blocks@[i].len() ==> ((
            #[trigger] self.blocks@[i]@[j]) is Some <==> i < self.block_index || (i == self.block_index && j
                < self.element_index))
    }

    /// The validity condition. Every method keeps it.
    pub open spec fn wf(&self) -> bool {
        self.shape() && self.filled()
    }

    /// The last data block that is allocated.
    pub open spec fn top(&self) -> int {
        let b = self.block_index as int;
        if b < self.blocks.len() && self.blocks@[b].len() > 0 {
            if b + 1 < self.blocks.len() && self.blocks@[b + 1].len() > 0 { b + 1 } else { b }
        } else {
            b - 1
        }
    }

    /// Steps saved up by cheap calls to pay for the next expensive one.
    pub open spec fn savings(&self) -> int {
        saved(self.blocks.len() as int, self.block_index as int, self.top(), self.len())
    }

    pub proof fn savings_nonneg(&self)
        ensures
            self.savings() >= 0,
    {
        saved_nonneg(self.blocks.len() as int, self.block_index as int, self.top(), self.len());
    }

    /// Where element `i` is.
    proof fn element_at(&self, i: int)
        requires
            self.wf(),
            0 <= i < self.len(),
        ensures
            ({
                let (b, j) = place(i);
                &&& 1 <= b < self.blocks.len()
                &&& 0 <= j < self.blocks@[b].len()
                &&& self.blocks@[b]@[j] == Some(self@[i])
            }),
    {
        place_is(i);
        let (b, j) = place(i);
        let bi = self.block_index as int;
        if bi < b {
            start_mono(bi, b);
        } else if b < bi {
            start_mono(b, bi);
        }
    }

    /// A slot is before the insertion point exactly when its index is below
    /// the size.
    proof fn place_vs_len(&self, i: int)
        requires
            self.wf(),
            0 <= i,
        ensures
            i < self.len() <==> place(i).0 < self.block_index || (place(i).0 == self.block_index
                && place(i).1 < self.element_index),
    {
        place_is(i);
        let (b, j) = place(i);
        let bi = self.block_index as int;
        if bi < b {
            start_mono(bi, b);
        } else if b < bi {
            start_mono(b, bi);
        }
    }

    /// Lists with the same insertion point and the same used slots are equal.
    proof fn same_view(&self, other: &Self)
        requires
            self.wf(),
            other.wf(),
            self.block_index == other.block_index,
            self.element_index == other.element_index,
            forall|b: int|
 1 <= b < self.block_index || (b == self.block_index && self.element_index > 0)
                    ==> #[trigger] self.blocks@[b] == other.blocks@[b],
        ensures
            self@ =~= other@,
    {
        cap_step(self.block_index as int);
        assert forall|i: int| #![auto] 0 <= i < self.len() implies self@[i] == other@[i] by {
            self.element_at(i);
            other.element_at(i);
            self.place_vs_len(i);
            let b = place(i).0;
            assert(self.blocks@[b] == other.blocks@[b]);
        }
    }

    /// The end of `add`: `self` is `ready` with `x` in the slot at the insertion
    /// point, and with the insertion point moved on.
    proof fn appended(&self, ready: Self, x: T)
        requires
            ready.wf(),
            ready.len() < MAX_SIZE,
            ready.block_index < ready.blocks.len(),
            ready.blocks@[ready.block_index as int].len() > 0,
            self.blocks.len() == ready.blocks.len(),
            forall|k: int|
                0 <= k < ready.blocks.len() && k != ready.block_index ==> #[trigger] self.blocks@[k]
                    == ready.blocks@[k],
            self.blocks@[ready.block_index as int]@ == ready.blocks@[ready.block_index as int]@.update(
                ready.element_index as int,
                Some(x),
            ),
            if ready.element_index + 1 == cap(ready.block_index as int) {
                self.block_index == ready.block_index + 1 && self.element_index == 0
            } else {
                self.block_index == ready.block_index && self.element_index == ready.element_index + 1
            },
        ensures
            self.wf(),
            self@ =~= ready@.push(x),
            self.savings() <= ready.savings() + 16,
    {
        let b = ready.block_index as int;
        let n = ready.len();
        cap_step(b);
        cap_step(b + 1);
        cap_range(b);
        cap_range(b + 1);
        assert(self.len() == n + 1);
        saved_add(ready.blocks.len() as int, b, self.block_index as int, ready.top(), n);
        assert(self.blocks@[b].len() == cap(b));
        assert(self.shape());
        assert(self.filled());
        assert(self.top() == ready.top());
        place_unique(n, b, ready.element_index as int);
        assert forall|i: int| #![auto] 0 <= i < n + 1 implies self@[i] == ready@.push(x)[i] by {
            self.element_at(i);
            place_is(i);
            if i < n {
                ready.element_at(i);
            }
        }
    }

    /// The slots of the first `k` data blocks, as they are.
    pub open spec fn data_slots(&self, k: int) -> int
        decreases k,
    {
        if k <= 0 { 0 } else { self.data_slots(k - 1) + self.blocks@[k - 1].len() }
    }

    /// The memory a List holds is `slots()` words and the headers of `arrays()`
    /// arrays: the index block and what its slots point to. Some slots can
    /// point to the same empty array; here it counts each time.
    pub open spec fn slots(&self) -> int {
        self.blocks.len() + self.data_slots(self.blocks.len() as int)
    }

    pub open spec fn arrays(&self) -> int {
        1 + self.blocks.len()
    }

    proof fn data_slots_are(&self, k: int)
        requires
            self.wf(),
            1 <= k <= self.blocks.len(),
        ensures
            self.data_slots(k) == start(if k <= self.top() + 1 { k } else { self.top() + 1 }),
        decreases k,
    {
        if k == 1 {
            first_block();
            assert(self.data_slots(0) == 0);
            assert(self.data_slots(1) == self.data_slots(0) + self.blocks@[0].len());
        } else {
            self.data_slots_are(k - 1);
            cap_step(k - 1);
            assert(self.blocks@[k - 1].len() == if k - 1 <= self.top() { cap(k - 1) } else { 0 });
        }
    }

    /// The waste: everything beyond the slots of the elements. `r` is the
    /// square root of the size, rounded up.
    pub proof fn waste(&self, r: int)
        requires
            self.wf(),
            r >= 0,
            self@.len() <= r * r,
        ensures
            3 * (self.slots() - self@.len()) <= 10 * self.block_index + 5,
            self.arrays() <= 2 * self.block_index + 2,
            self.slots() <= self@.len() + 8 * r + 5,
            self.arrays() <= 5 * r + 4,
            5 * self.block_index <= 11 * r + 5,
    {
        let b = self.block_index as int;
        cap_step(b);
        cap_step(b + 1);
        cap_range(b);
        self.data_slots_are(self.blocks.len() as int);
        self.small_index();
        root_bound(b, self@.len() as int, r);
    }

    /// The data blocks are O(sqrt(n)) in number, and so is the index block.
    pub proof fn small_index(&self)
        requires
            self.wf(),
        ensures
            2 * (self.block_index * self.block_index) <= 9 * self@.len() + 2,
            self.blocks.len() <= 2 * self.block_index + 1,
            cap(self.block_index as int) <= self.block_index,
    {
        cap_step(self.block_index as int);
        sqrt_bound(self.block_index as int);
    }
}

impl<T: Copy> List<T> {
    pub fn empty(meter: &mut Meter) -> (r: List<T>)
        ensures
            r.wf(),
            r@ =~= Seq::<T>::empty(),
            r.savings() <= 5,
            final(meter).steps() == old(meter).steps() + 2,
            final(meter).slots() == old(meter).slots() + 1,
            final(meter).arrays() == old(meter).arrays() + 2,
    {
        meter.tick();
        let blocks = meter.new_index_block(1);
        proof {
            first_block();
            saved_empty();
        }
        List { blocks, block_index: 1, element_index: 0 }
    }

    pub fn clear(&mut self, meter: &mut Meter)
        ensures
            final(self).wf(),
            final(self)@ =~= Seq::<T>::empty(),
            final(self).savings() <= 5,
            final(meter).steps() == old(meter).steps() + 2,
            final(meter).slots() == old(meter).slots() + 1,
            final(meter).arrays() == old(meter).arrays() + 2,
    {
        meter.tick();
        self.blocks = meter.new_index_block(1);
        self.block_index = 1;
        self.element_index = 0;
        proof {
            first_block();
            saved_empty();
        }
    }

    pub fn size(&self, meter: &mut Meter) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self@.len(),
            final(meter).steps() == old(meter).steps() + 1,
            final(meter).same_memory(*old(meter)),
    {
        meter.tick();
        proof { cap_step(self.block_index as int); }
        index_of(self.block_index, self.element_index)
    }

    pub fn is_empty(&self, meter: &mut Meter) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self@.len() == 0),
            final(meter).steps() == old(meter).steps() + 1,
            final(meter).same_memory(*old(meter)),
    {
        meter.tick();
        proof {
            first_block();
            start_mono(1, self.block_index as int);
        }
        self.block_index == 1
    }

    /// Any index is allowed, also beyond 2^64, as a Motoko Nat can be.
    pub fn get(&self, index: u128, meter: &mut Meter) -> (r: Option<T>)
        requires
            self.wf(),
        ensures
            r == (if index < self@.len() { Some(self@[index as int]) } else { None }),
            final(meter).steps() == old(meter).steps() + 1,
            final(meter).same_memory(*old(meter)),
    {
        meter.tick();
        proof { cap_step(self.block_index as int); }
        let i = #[verifier::truncate] (index as u64);
        assert(i as u128 == index <==> index < 0x1_0000_0000_0000_0000) by (bit_vector)
            requires
                i == index as u64,
        ;
        if i as u128 != index {
            return None;
        }
        let lz = clz64(i);
        let lz2 = lz >> 1;
        assert(lz2 <= 32) by (bit_vector)
            requires
                lz <= 64,
                lz2 == lz >> 1,
        ;
        proof {
            if lz & 1 == 0 {
                locate_even(i, lz);
            } else {
                locate_odd(i, lz);
            }
            place_is(i as int);
            self.place_vs_len(i as int);
            if i < self.len() {
                self.element_at(i as int);
            }
        }
        if lz & 1 == 0 {
            let a = ((i << lz2) >> 32) ^ (0x1_0000_0000 >> lz2);
            if a >= self.blocks.len() as u64 {
                return None;
            }
            let b = i & (0xFFFF_FFFF >> lz2);
            let db = &self.blocks[a as usize];
            if b < db.len() as u64 { db[b as usize] } else { None }
        } else {
            let a = ((i << lz2) >> 31) ^ (0x1_8000_0000 >> lz2);
            if a >= self.blocks.len() as u64 {
                return None;
            }
            let b = i & (0x7FFF_FFFF >> lz2);
            let db = &self.blocks[a as usize];
            if b < db.len() as u64 { db[b as usize] } else { None }
        }
    }

    /// The Motoko traps where this returns `Err(Trap)`: on an array access out
    /// of bounds or on an empty slot.
    pub fn at(&self, index: u64, meter: &mut Meter) -> (r: Result<T, Trap>)
        requires
            self.wf(),
        ensures
            index < self@.len() ==> r == Ok::<T, Trap>(self@[index as int]),
            index >= self@.len() ==> r is Err,
            final(meter).steps() == old(meter).steps() + 1,
            final(meter).same_memory(*old(meter)),
    {
        meter.tick();
        proof { cap_step(self.block_index as int); }
        let i = index;
        let lz = clz64(i);
        let lz2 = lz >> 1;
        assert(lz2 <= 32) by (bit_vector)
            requires
                lz <= 64,
                lz2 == lz >> 1,
        ;
        proof {
            if lz & 1 == 0 {
                locate_even(i, lz);
            } else {
                locate_odd(i, lz);
            }
            place_is(i as int);
            self.place_vs_len(i as int);
            if i < self.len() {
                self.element_at(i as int);
            }
        }
        let (a, b) = if lz & 1 == 0 {
            (((i << lz2) >> 32) ^ (0x1_0000_0000 >> lz2), i & (0xFFFF_FFFF >> lz2))
        } else {
            (((i << lz2) >> 31) ^ (0x1_8000_0000 >> lz2), i & (0x7FFF_FFFF >> lz2))
        };
        if a >= self.blocks.len() as u64 {
            return Err(Trap);
        }
        if b >= self.blocks[a as usize].len() as u64 {
            return Err(Trap);
        }
        match self.blocks[a as usize][b as usize] {
            Some(result) => Ok(result),
            None => Err(Trap),
        }
    }

    pub fn put(&mut self, index: u64, value: T, meter: &mut Meter) -> (r: Result<(), Trap>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).savings() == old(self).savings(),
            index < old(self)@.len() ==> r is Ok && final(self)@ =~= old(self)@.update(index as int, value),
            index >= old(self)@.len() ==> r is Err && final(self)@ == old(self)@,
            final(meter).steps() == old(meter).steps() + 1,
            final(meter).same_memory(*old(meter)),
    {
        meter.tick();
        proof { cap_step(self.block_index as int); }
        let i = index;
        let lz = clz64(i);
        let lz2 = lz >> 1;
        assert(lz2 <= 32) by (bit_vector)
            requires
                lz <= 64,
                lz2 == lz >> 1,
        ;
        proof {
            if lz & 1 == 0 {
                locate_even(i, lz);
            } else {
                locate_odd(i, lz);
            }
            place_is(i as int);
            self.place_vs_len(i as int);
            if i < self.len() {
                self.element_at(i as int);
            }
        }
        let (a, b) = if lz & 1 == 0 {
            (((i << lz2) >> 32) ^ (0x1_0000_0000 >> lz2), i & (0xFFFF_FFFF >> lz2))
        } else {
            (((i << lz2) >> 31) ^ (0x1_8000_0000 >> lz2), i & (0x7FFF_FFFF >> lz2))
        };
        if a >= self.blocks.len() as u64 {
            return Err(Trap);
        }
        if b >= self.blocks[a as usize].len() as u64 {
            return Err(Trap);
        }
        match self.blocks[a as usize][b as usize] {
            Some(_) => {
                let ghost before = *self;
                self.blocks[a as usize][b as usize] = Some(value);
                proof {
                    assert(self.wf());
                    assert forall|k: int| #![auto] 0 <= k < self.len() implies self@[k] == before@.update(index as int, value)[k] by {
                        before.element_at(k);
                        self.element_at(k);
                        place_is(k);
                    }
                }
                Ok(())
            },
            None => Err(Trap),
        }
    }

    pub fn first(&self, meter: &mut Meter) -> (r: Option<T>)
        requires
            self.wf(),
        ensures
            r == (if self@.len() > 0 { Some(self@[0]) } else { None }),
            final(meter).steps() == old(meter).steps() + 1,
            final(meter).same_memory(*old(meter)),
    {
        meter.tick();
        proof {
            first_block();
            start_mono(1, self.block_index as int);
            if self.len() > 0 {
                self.element_at(0);
            }
        }
        if self.block_index == 1 { None } else { self.blocks[1][0] }
    }

    pub fn last(&self, meter: &mut Meter) -> (r: Option<T>)
        requires
            self.wf(),
        ensures
            r == (if self@.len() > 0 { Some(self@.last()) } else { None }),
            final(meter).steps() == old(meter).steps() + 1,
            final(meter).same_memory(*old(meter)),
    {
        meter.tick();
        let e = self.element_index;
        proof {
            let n = self.len();
            let bi = self.block_index as int;
            cap_step(bi);
            first_block();
            if e > 0 {
                place_unique(n - 1, bi, e - 1);
                self.element_at(n - 1);
            } else if bi > 1 {
                cap_step(bi - 1);
                cap_range(bi - 1);
                place_unique(n - 1, bi - 1, cap(bi - 1) - 1);
                self.element_at(n - 1);
            }
        }
        if e > 0 {
            return self.blocks[self.block_index as usize][(e - 1) as usize];
        }
        let b = self.block_index - 1;
        if b == 0 {
            None
        } else {
            let block = &self.blocks[b as usize];
            block[block.len() - 1]
        }
    }

    fn data_block_size(block_index: u64, meter: &mut Meter) -> (r: u64)
        requires
            1 <= block_index < MAX_BLOCK,
        ensures
            r == cap(block_index as int),
            final(meter).steps() == old(meter).steps() + 1,
            final(meter).same_memory(*old(meter)),
    {
        meter.tick();
        block_capacity(block_index as u32) as u64
    }

    fn grow_index_block_if_needed(&mut self, meter: &mut Meter)
        requires
            old(self).wf(),
            old(self).block_index < MAX_BLOCK,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@,
            final(self).block_index == old(self).block_index,
            final(self).element_index == old(self).element_index,
            final(self).block_index < final(self).blocks.len(),
            old(self).block_index < old(self).blocks.len() ==> final(self).blocks == old(self).blocks
                && final(meter).steps() == old(meter).steps() + 1 && final(meter).same_memory(*old(meter)),
            old(self).block_index == old(self).blocks.len() ==> {
                &&& final(self).blocks.len() == next(old(self).blocks.len() as int)
                &&& final(self).blocks@[old(self).block_index as int].len() == 0
                &&& final(self).top() == old(self).top()
                &&& final(meter).steps() == old(meter).steps() + 1 + final(self).blocks.len()
                    + old(self).blocks.len()
                &&& final(meter).slots() == old(meter).slots() + final(self).blocks.len()
                &&& final(meter).arrays() == old(meter).arrays() + 2
            },
    {
        meter.tick();
        if self.blocks.len() as u64 == self.block_index {
            let ghost before = *self;
            let n = self.block_index as usize;
            let mut new_blocks = meter.new_index_block::<T>(
                new_index_block_length(self.block_index as u32) as usize,
            );
            let ghost m = new_blocks.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    new_blocks.len() == m,
                    i <= n == before.blocks.len(),
                    before.blocks.len() == self.blocks.len(),
                    n < new_blocks.len(),
                    self.block_index == before.block_index,
                    self.element_index == before.element_index,
                    forall|k: int| 0 <= k < i ==> #[trigger] new_blocks@[k] == before.blocks@[k],
                    forall|k: int| i <= k < n ==> #[trigger] self.blocks@[k] == before.blocks@[k],
                    forall|k: int| i <= k < new_blocks.len() ==> (#[trigger] new_blocks@[k]).len() == 0,
                    meter.steps() == old(meter).steps() + 1 + new_blocks.len() + i,
                    meter.slots() == old(meter).slots() + new_blocks.len(),
                    meter.arrays() == old(meter).arrays() + 2,
                decreases n - i,
            {
                meter.tick();
                core::mem::swap(&mut new_blocks[i], &mut self.blocks[i]);
                i += 1;
            }
            self.blocks = new_blocks;
            proof {
                next_facts(n as int);
                assert(self.shape());
                assert(self.filled());
                self.same_view(&before);
            }
        }
    }

    pub fn add(&mut self, element: T, meter: &mut Meter)
        requires
            old(self).wf(),
            // Beyond 2^61 elements the Motoko traps.
            old(self)@.len() < MAX_SIZE,
        ensures
            final(self).wf(),
            final(self)@ =~= old(self)@.push(element),
            // On average a constant number of steps, at worst O(sqrt(n)).
            final(meter).steps() + final(self).savings() <= old(meter).steps() + old(self).savings() + 25,
            final(meter).steps() <= old(meter).steps() + 4 * old(self).block_index + 3,
            // Never more new slots than steps, so also O(1) on average.
            final(meter).slots() - old(meter).slots() <= final(meter).steps() - old(meter).steps(),
            final(meter).slots() <= old(meter).slots() + 3 * old(self).block_index,
            final(meter).arrays() <= old(meter).arrays() + 3,
    {
        meter.tick();
        let ghost before = *self;
        let mut element_index = self.element_index;
        proof {
            let b = self.block_index as int;
            max_size();
            cap_step(b);
            if b >= MAX_BLOCK {
                start_mono(MAX_BLOCK, b);
            }
            next_facts(self.blocks.len() as int);
        }
        if element_index == 0 {
            self.grow_index_block_if_needed(meter);
            let block_index = self.block_index;
            let ghost grown = *self;
            proof {
                saved_grow(before.blocks.len() as int, before.top(), before.len());
                saved_alloc(self.blocks.len() as int, block_index as int);
            }

            if self.blocks[block_index as usize].len() == 0 {
                let capacity = Self::data_block_size(block_index, meter);
                let block = meter.new_data_block(capacity as usize);
                self.blocks[block_index as usize] = block;
            }
            proof {
                assert(self.shape());
                assert(self.filled());
                self.same_view(&grown);
            }
        }
        let ghost ready = *self;
        let b = self.block_index as usize;
        self.blocks[b][element_index as usize] = Some(element);

        element_index += 1;
        if element_index == self.blocks[b].len() as u64 {
            element_index = 0;
            self.block_index += 1;
        }
        self.element_index = element_index;
        proof { self.appended(ready, element); }
    }

    fn shrink_index_block_if_needed(&mut self, meter: &mut Meter)
        requires
            old(self).wf(),
            old(self).block_index >= 2,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@,
            final(self).block_index == old(self).block_index,
            final(self).element_index == old(self).element_index,
            final(self).blocks.len() / 2 <= old(self).block_index - 1,
            final(self).blocks == old(self).blocks && final(meter).steps() == old(meter).steps() + 1
                && final(meter).same_memory(*old(meter)) || {
                &&& old(self).blocks.len() == 2 * old(self).block_index
                &&& final(self).blocks.len() == next(old(self).block_index as int)
                &&& ladder(old(self).block_index as int)
                &&& final(self).blocks.len() > old(self).block_index
                &&& 2 * final(self).blocks.len() <= 3 * old(self).block_index
                &&& forall|k: int|
                    0 <= k < final(self).blocks.len() ==> #[trigger] final(self).blocks@[k] == old(
                        self,
                    ).blocks@[k]
                &&& final(meter).steps() == old(meter).steps() + 1 + 2 * final(self).blocks.len()
                &&& final(meter).slots() == old(meter).slots() + final(self).blocks.len()
                &&& final(meter).arrays() == old(meter).arrays() + 2
            },
    {
        meter.tick();
        let block_index = self.block_index as u32;
        let ghost before = *self;
        proof {
            let (b, n) = (block_index as int, self.blocks.len() as int);
            next_facts(n);
            if ladder(b) {
                next_facts(b);
                if next(b) < n {
                    next_gap(next(b), n);
                }
            }
            assert(n == 2 * b ==> ladder(b));
        }
        if block_index >> 31 != 0 {
            assert(block_index >= 0x8000_0000) by (bit_vector)
                requires
                    block_index >> 31 != 0,
            ;
            return;
        }
        assert(block_index < 0x8000_0000) by (bit_vector)
            requires
                block_index >> 31 == 0,
        ;
        if is_on_ladder(block_index) {
            let new_length = new_index_block_length(block_index);
            if new_length < self.blocks.len() as u64 {
                let n = new_length as usize;
                let mut new_blocks = meter.new_index_block::<T>(n);
                let mut i: usize = 0;
                while i < n
                    invariant
                        i <= n == new_blocks.len(),
                        n < before.blocks.len(),
                        before.blocks.len() == self.blocks.len(),
                        self.block_index == before.block_index,
                        self.element_index == before.element_index,
                        forall|k: int| 0 <= k < i ==> #[trigger] new_blocks@[k] == before.blocks@[k],
                        forall|k: int| i <= k < n ==> #[trigger] self.blocks@[k] == before.blocks@[k],
                        meter.steps() == old(meter).steps() + 1 + n + i,
                        meter.slots() == old(meter).slots() + n,
                        meter.arrays() == old(meter).arrays() + 2,
                    decreases n - i,
                {
                    meter.tick();
                    core::mem::swap(&mut new_blocks[i], &mut self.blocks[i]);
                    i += 1;
                }
                self.blocks = new_blocks;
                proof {
                    assert(self.shape());
                    assert(self.filled());
                    self.same_view(&before);
                }
            }
        }
    }

    pub fn remove_last(&mut self, meter: &mut Meter) -> (r: Option<T>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && final(self)@ =~= old(self)@.drop_last(),
            final(meter).steps() + final(self).savings() <= old(meter).steps() + old(self).savings() + 20,
            final(meter).steps() <= old(meter).steps() + 3 * old(self).block_index + 2,
            // Never more new slots than steps, so also O(1) on average.
            final(meter).slots() - old(meter).slots() <= final(meter).steps() - old(meter).steps(),
            2 * (final(meter).slots() - old(meter).slots()) <= 3 * old(self).block_index,
            final(meter).arrays() <= old(meter).arrays() + 3,
    {
        meter.tick();
        let ghost before = *self;
        let mut element_index = self.element_index;
        proof {
            cap_step(self.block_index as int);
            first_block();
        }
        if element_index == 0 {
            let mut block_index = self.block_index;
            if block_index == 1 {
                return None;
            }
            self.shrink_index_block_if_needed(meter);
            let ghost shrunk = *self;
            proof {
                if shrunk.blocks.len() != before.blocks.len() {
                    saved_shrink(block_index as int, before.top(), before.len());
                }
                let t = before.top();
                saved_step_back(
                    shrunk.blocks.len() as int,
                    block_index as int,
                    t,
                    if t == block_index + 1 { block_index as int } else { t },
                );
            }

            block_index -= 1;
            element_index = self.blocks[block_index as usize].len() as u64;

            if block_index + 2 < self.blocks.len() as u64 {
                self.blocks[(block_index + 2) as usize] = meter.new_empty_block();
            }
            self.block_index = block_index;
            proof {
                cap_step(block_index as int);
                cap_range(block_index as int);
                assert(element_index == cap(block_index as int));
            }
        }
        element_index -= 1;

        let b = self.block_index as usize;
        let e = element_index as usize;
        let element = self.blocks[b][e];
        self.blocks[b][e] = None;

        self.element_index = element_index;
        proof {
            let n = before.len();
            assert(self.len() == n - 1);
            saved_remove(before.blocks.len() as int, before.block_index as int, before.top(), n);
            if before.element_index == 0 {
                let t = before.top();
                let o = before.block_index as int;
                assert(self.blocks@[o - 1].len() > 0);
                if o < before.blocks.len() {
                    assert(self.blocks@[o].len() == before.blocks@[o].len());
                }
                assert(self.top() == if t == before.block_index + 1 { before.block_index as int } else { t });
            } else {
                assert(self.top() == before.top());
            }
            place_unique(n - 1, b as int, e as int);
            before.element_at(n - 1);
            assert(self.shape());
            assert(self.filled());
            assert forall|i: int| #![auto] 0 <= i < n - 1 implies self@[i] == before@.drop_last()[i] by {
                self.element_at(i);
                before.element_at(i);
                place_is(i);
            }
        }
        element
    }
}

} // verus!
