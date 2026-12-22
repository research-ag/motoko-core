mod bits;
mod calls;
mod cost;
mod layout;
mod list;
mod trace;

fn main() {
    let part = std::env::args().nth(1).and_then(|p| p.parse().ok()).expect("usage: main PART");
    trace::main(part);
}
