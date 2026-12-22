mod cost;
mod example;
mod insertion;
mod insertion_test;
mod merge;
mod pieces;
mod recorder;
mod runs;
mod sort;
mod spec;
mod trace;

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("insertion") => insertion_test::main(),
        Some("trace") => trace::main(),
        _ => eprintln!("usage: main insertion | main trace PART"),
    }
}
