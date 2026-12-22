//! Any sequence of calls: a List answers like a plain sequence, and the whole
//! sequence of calls takes at most a constant number of steps per call.
use crate::cost::*;
use crate::layout::*;
use crate::list::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub enum Call<T> {
    Size,
    IsEmpty,
    Get(u128),
    At(u64),
    Put(u64, T),
    Add(T),
    RemoveLast,
    Clear,
    First,
    Last,
}

pub enum Answer<T> {
    Done,
    Trapped,
    Number(u64),
    Bool(bool),
    Element(Option<T>),
}

/// The contents after a call.
pub open spec fn after<T>(s: Seq<T>, call: Call<T>) -> Seq<T> {
    match call {
        Call::Put(i, x) => if i < s.len() { s.update(i as int, x) } else { s },
        Call::Add(x) => s.push(x),
        Call::RemoveLast => if s.len() > 0 { s.drop_last() } else { s },
        Call::Clear => Seq::empty(),
        _ => s,
    }
}

/// Whether `a` is the right answer to a call on a List with contents `s`.
pub open spec fn right<T>(s: Seq<T>, call: Call<T>, a: Answer<T>) -> bool {
    match call {
        Call::Size => a is Number && a->Number_0 == s.len(),
        Call::IsEmpty => a == Answer::<T>::Bool(s.len() == 0),
        Call::Get(i) => a == Answer::Element(if i < s.len() { Some(s[i as int]) } else { None }),
        Call::At(i) => a == if i < s.len() { Answer::Element(Some(s[i as int])) } else { Answer::Trapped },
        Call::Put(i, _) => a == if i < s.len() { Answer::<T>::Done } else { Answer::Trapped },
        Call::Add(_) | Call::Clear => a == Answer::<T>::Done,
        Call::RemoveLast | Call::Last => a == Answer::Element(if s.len() > 0 { Some(s.last()) } else { None }),
        Call::First => a == Answer::Element(if s.len() > 0 { Some(s[0]) } else { None }),
    }
}

/// The contents after the first `k` calls on an empty List.
pub open spec fn contents<T>(calls: Seq<Call<T>>, k: int) -> Seq<T>
    decreases k,
{
    if k <= 0 { Seq::empty() } else { after(contents(calls, k - 1), calls[k - 1]) }
}

pub fn call<T: Copy>(list: &mut List<T>, c: Call<T>, meter: &mut Meter) -> (a: Answer<T>)
    requires
        old(list).wf(),
        old(list)@.len() < MAX_SIZE,
    ensures
        final(list).wf(),
        final(list)@ =~= after(old(list)@, c),
        right(old(list)@, c, a),
        final(meter).steps() + final(list).savings() <= old(meter).steps() + old(list).savings() + 25,
        final(meter).slots() - old(meter).slots() <= final(meter).steps() - old(meter).steps(),
        final(meter).arrays() <= old(meter).arrays() + 3,
        // The peak: what the List held before, and all that the call allocates.
        // `r` is the square root of the size, rounded up.
        forall|r: int|
            r >= 0 && old(list)@.len() <= #[trigger] (r * r) ==> {
                &&& old(list).slots() + final(meter).slots() - old(meter).slots() <= old(list)@.len() + 14 * r + 8
                &&& old(list).arrays() + final(meter).arrays() - old(meter).arrays() <= 5 * r + 7
            },
{
    proof {
        list.savings_nonneg();
        assert forall|r: int| r >= 0 && list@.len() <= #[trigger] (r * r) implies {
            &&& list.slots() + 3 * list.block_index <= list@.len() + 14 * r + 8
            &&& list.arrays() <= 5 * r + 4
        } by {
            list.waste(r);
        }
    }
    match c {
        Call::Size => Answer::Number(list.size(meter)),
        Call::IsEmpty => Answer::Bool(list.is_empty(meter)),
        Call::Get(i) => Answer::Element(list.get(i, meter)),
        Call::At(i) => match list.at(i, meter) {
            Ok(x) => Answer::Element(Some(x)),
            Err(_) => Answer::Trapped,
        },
        Call::Put(i, x) => match list.put(i, x, meter) {
            Ok(_) => Answer::Done,
            Err(_) => Answer::Trapped,
        },
        Call::Add(x) => {
            list.add(x, meter);
            Answer::Done
        },
        Call::RemoveLast => Answer::Element(list.remove_last(meter)),
        Call::Clear => {
            list.clear(meter);
            Answer::Done
        },
        Call::First => Answer::Element(list.first(meter)),
        Call::Last => Answer::Element(list.last(meter)),
    }
}

/// `empty()` and then any calls.
pub fn run<T: Copy>(calls: &Vec<Call<T>>, meter: &mut Meter) -> (res: (List<T>, Vec<Answer<T>>))
    requires
        calls.len() <= MAX_SIZE,
    ensures
        res.0.wf(),
        res.0@ == contents(calls@, calls.len() as int),
        res.1.len() == calls.len(),
        forall|k: int| 0 <= k < calls.len() ==> right(contents(calls@, k), calls@[k], #[trigger] res.1@[k]),
        final(meter).steps() <= old(meter).steps() + 25 * calls.len() + 7,
        // All memory ever allocated, whether still in use or not.
        final(meter).slots() <= old(meter).slots() + 25 * calls.len() + 7,
        final(meter).arrays() <= old(meter).arrays() + 3 * calls.len() + 2,
        // The memory held at the end depends on the size at the end only.
        forall|r: int|
            r >= 0 && res.0@.len() <= #[trigger] (r * r) ==> {
                &&& res.0.slots() <= res.0@.len() + 8 * r + 5
                &&& res.0.arrays() <= 5 * r + 4
            },
{
    let mut list = List::empty(meter);
    let mut answers: Vec<Answer<T>> = Vec::new();
    let mut k: usize = 0;
    while k < calls.len()
        invariant
            k <= calls.len() <= MAX_SIZE,
            list.wf(),
            list@ == contents(calls@, k as int),
            list@.len() <= k,
            answers.len() == k,
            forall|i: int| 0 <= i < k ==> right(contents(calls@, i), calls@[i], #[trigger] answers@[i]),
            meter.steps() + list.savings() <= old(meter).steps() + 25 * k + 7,
            meter.slots() - old(meter).slots() <= meter.steps() - old(meter).steps(),
            meter.arrays() <= old(meter).arrays() + 3 * k + 2,
        decreases calls.len() - k,
    {
        let a = call(&mut list, calls[k], meter);
        answers.push(a);
        k += 1;
    }
    proof {
        list.savings_nonneg();
        assert forall|r: int| r >= 0 && list@.len() <= #[trigger] (r * r) implies {
            &&& list.slots() <= list@.len() + 8 * r + 5
            &&& list.arrays() <= 5 * r + 4
        } by {
            list.waste(r);
        }
    }
    (list, answers)
}

} // verus!
