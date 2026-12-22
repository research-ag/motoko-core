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
    ("locate: shift one too small", "bits", "pub fn locate", "(((i << lz2) >> 31)", "(((i << lz2) >> 30)"),
    ("get: wrong mask for the position", "list", "pub fn get", "0x7FFF_FFFF >> lz2", "0x3FFF_FFFF >> lz2"),
    ("get: no check for indices from 2^64 on", "list", "pub fn get", "if i as u128 != index {", "if false {"),
    ("get: block index not checked", "list", "pub fn get", "if a >= self.blocks.len() as u64 {", "if false {"),
    ("put: wrong branch for the leading zeros", "list", "pub fn put", "let (a, b) = if lz & 1 == 0 {", "let (a, b) = if lz & 1 != 0 {"),
    ("size: wrong shift in the division by 3", "bits", "pub fn index_of", "0xAAAA_AAAB) >> 33", "0xAAAA_AAAB) >> 34"),
    ("data blocks double one block too late", "bits", "pub fn block_capacity", "block_index / 3", "(block_index - 1) / 3"),
    ("index block length not rounded up", "bits", "pub fn new_index_block_length", ".wrapping_add(1)", ".wrapping_add(0)"),
    ("add: index block not grown", "list", "pub fn add", "self.grow_index_block_if_needed(meter);", ""),
    ("SLOW: add: spare block always replaced", "list", "pub fn add", "if self.blocks[block_index as usize].len() == 0 {", "if true {"),
    ("add: next block one element too late", "list", "pub fn add", "if element_index == self.blocks[b].len() as u64 {", "if element_index > self.blocks[b].len() as u64 {"),
    ("growing copies one block too few", "list", "fn grow_index_block_if_needed", "while i < n", "while i + 1 < n"),
    ("removeLast: spare block freed too early", "list", "pub fn remove_last", "self.blocks[(block_index + 2) as usize]", "self.blocks[(block_index + 1) as usize]"),
    ("removeLast: spare block never freed", "list", "pub fn remove_last", "self.blocks[(block_index + 2) as usize] = meter.new_empty_block();", ""),
    ("removeLast: slot not cleared", "list", "pub fn remove_last", "self.blocks[b][e] = None;", ""),
    ("removeLast: index block never shrunk", "list", "pub fn remove_last", "self.shrink_index_block_if_needed(meter);", ""),
    ("shrinks to the smallest fitting length", "list", "fn shrink_index_block_if_needed", "let new_length = new_index_block_length(block_index);", "let new_length = block_index as u64;"),
    # These waste memory. The fourth also breaks the layout.
    ("MEMORY: a second spare block kept at the end", "list", "pub fn remove_last", "if block_index + 2 <", "if block_index + 3 <"),
    ("MEMORY: index block grown twice as far", "list", "fn grow_index_block_if_needed", "new_index_block_length(self.block_index as u32) as usize", "2 * new_index_block_length(self.block_index as u32) as usize"),
    ("MEMORY: index block shrunk too late", "list", "fn shrink_index_block_if_needed", "if new_length < self", "if 2 * new_length < self"),
    ("MEMORY: data blocks twice as large", "list", "pub fn add", "new_data_block(capacity as usize)", "new_data_block(2 * capacity as usize)"),
    ("MEMORY: put allocates", "list", "pub fn put", "let i = index;", "let i = index; let _unused = meter.new_data_block::<T>(1);"),
    ("last: previous block not used", "list", "pub fn last", "let b = self.block_index - 1;", "let b = self.block_index;"),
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
    for part in "01" if not b.returncode else "":
        try:
            r = subprocess.run([f"{d}/main", part], capture_output=True, text=True, timeout=30)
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
