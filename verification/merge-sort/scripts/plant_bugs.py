#!/usr/bin/env python3
"""Plants bugs in copies of the Rust, one at a time. Verus must reject each.

Each copy is also built without the proof and compared with the Motoko output
left by scripts/compare.sh, to show that the change is a real bug.
"""
import os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
FLAGS = ["-C", "opt-level=3", "-C", "debug-assertions=on", "-C", "overflow-checks=on", "-A", "dead_code"]

# name, file, function the text is in, old text, new text
BUGS = [
    ("tie taken from the high side, merge from the buffer", "merge", "fn merge_from_buffer", "Ordering::Less => {", "Ordering::Less | Ordering::Equal => {"),
    ("tie taken from the high side, merge into the buffer", "merge", "fn merge_into_buffer", "Ordering::Less => {", "Ordering::Less | Ordering::Equal => {"),
    ("tie taken from the wrong side, merge from the back", "merge", "'l: loop", "Ordering::Less => {", "Ordering::Less | Ordering::Equal => {"),
    ("merge sort buffer one slot too small", "merge", "fn merge_sort_whole", "(size / 2) as usize", "(size / 2 - 1) as usize"),
    ("shared buffer one slot too small", "pieces", "fn sort_pieces", "meter.new_vec(array[0], buffer_size as usize)", "meter.new_vec(array[0], (buffer_size - 1) as usize)"),
    ("shared buffer ignores the stretches", "pieces", "fn sort_pieces", "if stretch_need > merge_need {", "if false {"),
    ("`lengths` too small", "pieces", "fn sort_pieces", "(2 * (size / long_run) + 1) as usize", "(size / long_run) as usize"),
    ("restoreTies skipped", "runs", "pub fn straighten", "restore_ties(array, compare, from, to, meter);", ""),
    ("last group not restored", "runs", "fn restore_ties", "if to - group > 1 {", "if to - group > 2 {"),
    ("ties at the start of a run forgotten", "runs", "pub fn run_length", "let mut ties = cursor - start > 2;", "let mut ties = false;"),
    ("step back over ties without its limit", "runs", "pub fn next_run", "let limit: u32 = run_start + long_run / 2;", "let limit: u32 = run_start;"),
    ("stretch bit not cleared", "pieces", "fn sort_stretches", "lengths.set(piece as usize, len);", ""),
    ("odd piece at the end of a round dropped", "pieces", "fn merge_pieces", "count = written;", "count = written - (count % 2);"),
    # These two still sort correctly, but too slowly.
    ("SLOW: look for the next run one element on, no jump", "runs", "pub fn next_run", "start += long_run / 2;", "start += 1;"),
    ("SLOW: split off 4 elements instead of half", "merge", "pub fn merge_sort_in_place", "from + size / 2;", "from + 4;"),
]


def check(i):
    name, file, fn, old, new = BUGS[i]
    d = f"{ROOT}/out/bug{i}"
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree(f"{ROOT}/src", d)
    p = f"{d}/{file}.rs"
    s = open(p).read()
    at = s.index(old, s.index(fn))
    open(p, "w").write(s[:at] + new + s[at + len(old):])
    v = subprocess.run(["verus", f"{d}/main.rs", "--num-threads", "2", *FLAGS], capture_output=True, text=True, cwd=ROOT)
    out = v.stdout + v.stderr
    summary = next((l for l in out.split("\n") if l.startswith("verification results")), "NO RESULT: " + out[-300:])
    errors = sorted({l[7:] for l in out.split("\n") if l.startswith("error: ") and "aborting" not in l})
    rejected = "verification results" in summary and " 0 errors" not in summary
    b = subprocess.run(["verus", f"{d}/main.rs", "--no-verify", "--compile", "-o", f"{d}/main", *FLAGS], capture_output=True, text=True, cwd=ROOT)
    seen = "not built: " + b.stderr[-300:] if b.returncode else "no difference seen"
    for part in "1234" if not b.returncode else "":
        try:
            r = subprocess.run([f"{d}/main", "trace", part], capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired:
            seen = f"part {part} does not end"
            break
        if r.returncode:
            seen = "panic: " + next((l for l in r.stderr.split("\n")[2:] if l), r.stderr.split("\n")[1])[:110]
            break
        if r.stdout != open(f"{ROOT}/out/motoko{part}.txt").read():
            seen = f"differs from the Motoko in part {part}"
            break
    return rejected, f"{'REJECTED' if rejected else 'NOT REJECTED'}: {name}\n    {summary.split(':: ')[-1]}: {'; '.join(errors)}\n    at run time: {seen}"


with ThreadPoolExecutor(8) as ex:
    res = list(ex.map(check, range(len(BUGS))))
for _, text in res:
    print(text)
ok = sum(r for r, _ in res)
print(f"{ok} of {len(BUGS)} planted bugs rejected by Verus")
sys.exit(ok != len(BUGS))
