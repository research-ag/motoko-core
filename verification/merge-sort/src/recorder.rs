//! Test code: a `compare` that records its calls.
use crate::spec::*;
use core::cmp::Ordering;
use std::cell::RefCell;
use vstd::prelude::*;

verus! {

/// An element: (key, position in the input).
pub type Elem = (u32, u32);

#[verifier::external_body]
pub struct Recorder {
    pub f: RefCell<Box<dyn FnMut(Elem, Elem) -> Ordering>>,
}

impl Compare<Elem> for Recorder {
    // Promises nothing, so the `external_body` below trusts nothing.
    open spec fn may(&self, a: Elem, b: Elem, r: Ordering) -> bool {
        true
    }

    open spec fn le(&self, a: Elem, b: Elem) -> bool {
        true
    }

    #[verifier::external_body]
    fn compare(&self, a: Elem, b: Elem) -> (r: Ordering) {
        (self.f.borrow_mut())(a, b)
    }
}

} // verus!
pub fn recorder(f: impl FnMut(Elem, Elem) -> Ordering + 'static) -> Recorder {
    Recorder { f: RefCell::new(Box::new(f)) }
}
