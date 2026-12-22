//! Counting steps and allocated memory.
use vstd::prelude::*;

verus! {

/// Counts steps: function calls, rounds of loops, and slots of new arrays.
/// Between two steps the code does a fixed amount of work. Also counts new
/// arrays and their slots: an array of `n` slots takes `n` words and a header.
///
/// The counts are ghost and private: they exist only in the proof, and other
/// modules can only count up. The last two fields repeat `slots` and `arrays` at
/// run time, for src/trace.rs, which compares them with what Motoko allocates.
/// Nothing proved mentions them.
pub struct Meter {
    steps: Ghost<int>,
    slots: Ghost<int>,
    arrays: Ghost<int>,
    run_slots: u64,
    run_arrays: u64,
}

impl Meter {
    pub closed spec fn steps(&self) -> int {
        self.steps@
    }

    /// The slots of all arrays made so far.
    pub closed spec fn slots(&self) -> int {
        self.slots@
    }

    /// The number of arrays made so far.
    pub closed spec fn arrays(&self) -> int {
        self.arrays@
    }

    /// Nothing was allocated since `before`.
    pub open spec fn same_memory(&self, before: Meter) -> bool {
        self.slots() == before.slots() && self.arrays() == before.arrays()
    }

    pub fn new() -> (m: Meter)
        ensures
            m.steps() == 0,
            m.slots() == 0,
            m.arrays() == 0,
    {
        Meter { steps: Ghost(0), slots: Ghost(0), arrays: Ghost(0), run_slots: 0, run_arrays: 0 }
    }

    /// `arrays` new arrays with `slots` slots together.
    fn allocate(&mut self, slots: usize, arrays: u64)
        ensures
            final(self).steps() == old(self).steps(),
            final(self).slots() == old(self).slots() + slots,
            final(self).arrays() == old(self).arrays() + arrays,
    {
        self.slots = Ghost(self.slots@ + slots);
        self.arrays = Ghost(self.arrays@ + arrays);
        self.run_slots = self.run_slots.wrapping_add(slots as u64);
        self.run_arrays = self.run_arrays.wrapping_add(arrays);
    }

    /// A function call or a round of a loop.
    pub fn tick(&mut self)
        ensures
            final(self).steps() == old(self).steps() + 1,
            final(self).same_memory(*old(self)),
    {
        self.steps = Ghost(self.steps@ + 1);
    }

    /// `VarArray.repeat<?T>(null, n)`: a new data block; every slot is a step.
    pub fn new_data_block<T: Copy>(&mut self, n: usize) -> (v: Vec<Option<T>>)
        ensures
            v.len() == n,
            forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == None::<T>,
            final(self).steps() == old(self).steps() + n,
            final(self).slots() == old(self).slots() + n,
            final(self).arrays() == old(self).arrays() + 1,
    {
        let mut v: Vec<Option<T>> = Vec::new();
        self.allocate(n, 1);
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                v.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] v@[k] == None::<T>,
                self.steps() == old(self).steps() + i,
                self.slots() == old(self).slots() + n,
                self.arrays() == old(self).arrays() + 1,
            decreases n - i,
        {
            self.tick();
            v.push(None);
            i += 1;
        }
        v
    }

    /// `VarArray.repeat<[var ?T]>([var], n)`: a new index block, and one empty
    /// array that all its slots point to.
    pub fn new_index_block<T>(&mut self, n: usize) -> (v: Vec<Vec<Option<T>>>)
        ensures
            v.len() == n,
            forall|i: int| 0 <= i < n ==> (#[trigger] v@[i]).len() == 0,
            final(self).steps() == old(self).steps() + n,
            final(self).slots() == old(self).slots() + n,
            final(self).arrays() == old(self).arrays() + 2,
    {
        let mut v: Vec<Vec<Option<T>>> = Vec::new();
        self.allocate(n, 2);
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                v.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] v@[k]).len() == 0,
                self.steps() == old(self).steps() + i,
                self.slots() == old(self).slots() + n,
                self.arrays() == old(self).arrays() + 2,
            decreases n - i,
        {
            self.tick();
            v.push(Vec::new());
            i += 1;
        }
        v
    }

    /// `[var]`: a new empty array.
    pub fn new_empty_block<T>(&mut self) -> (v: Vec<Option<T>>)
        ensures
            v.len() == 0,
            final(self).steps() == old(self).steps(),
            final(self).slots() == old(self).slots(),
            final(self).arrays() == old(self).arrays() + 1,
    {
        self.allocate(0, 1);
        Vec::new()
    }
}

} // verus!

impl Meter {
    /// Slots and arrays so far, for the comparison with Motoko.
    pub fn allocated(&self) -> (u64, u64) {
        (self.run_slots, self.run_arrays)
    }
}
