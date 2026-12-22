//! Counting steps. The counter exists only in the proof.
use vstd::prelude::*;

verus! {

/// Counts steps: function calls, rounds of loops, and slots of new arrays.
/// Between two steps the code does a fixed amount of work. The field is ghost
/// and private, so the compiled program counts nothing, and other modules can
/// only count up.
pub struct Meter {
    steps: Ghost<int>,
}

impl Meter {
    pub closed spec fn steps(&self) -> int {
        self.steps@
    }

    pub fn new() -> (m: Meter)
        ensures
            m.steps() == 0,
    {
        Meter { steps: Ghost(0) }
    }

    /// A function call or a round of a loop.
    pub fn tick(&mut self)
        ensures
            final(self).steps() == old(self).steps() + 1,
    {
        self.steps = Ghost(self.steps@ + 1);
    }

    /// `VarArray.repeat<?T>(null, n)`: a new data block; every slot is a step.
    pub fn new_data_block<T: Copy>(&mut self, n: usize) -> (v: Vec<Option<T>>)
        ensures
            v.len() == n,
            forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == None::<T>,
            final(self).steps() == old(self).steps() + n,
    {
        let mut v: Vec<Option<T>> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                v.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] v@[k] == None::<T>,
                self.steps() == old(self).steps() + i,
            decreases n - i,
        {
            self.tick();
            v.push(None);
            i += 1;
        }
        v
    }

    /// `VarArray.repeat<[var ?T]>([var], n)`: a new index block.
    pub fn new_index_block<T>(&mut self, n: usize) -> (v: Vec<Vec<Option<T>>>)
        ensures
            v.len() == n,
            forall|i: int| 0 <= i < n ==> (#[trigger] v@[i]).len() == 0,
            final(self).steps() == old(self).steps() + n,
    {
        let mut v: Vec<Vec<Option<T>>> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                v.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] v@[k]).len() == 0,
                self.steps() == old(self).steps() + i,
            decreases n - i,
        {
            self.tick();
            v.push(Vec::new());
            i += 1;
        }
        v
    }
}

} // verus!
