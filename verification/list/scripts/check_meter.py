#!/usr/bin/env python3
"""Checks that nothing in the List goes uncounted.

Every method and every loop in list.rs must begin with `meter.tick()`, and new
arrays must go through the meter. bits.rs must be plain arithmetic: no loops, no
arrays and no recursion.
"""
import os, re, sys

src = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(__file__))), "src")
read = lambda name: re.sub(r"//[^\n]*", lambda m: " " * len(m[0]), open(f"{src}/{name}.rs").read())
bad, count = [], {"fn": 0, "loop": 0}

text = read("list")
line = lambda i: f"list.rs:{text.count(chr(10), 0, i) + 1}"
for m in re.finditer(r"vec!|Vec::|Meter::new|\bfor \w+ in|(?<!@)\.(?:clone|extend\w*|push|insert|remove|resize|truncate|drain|append|to_vec|iter\w*)\(", text):
    # `x@.push(..)` is a specification, not code. `Vec::new()` is Motoko's `[var]`: an empty array, a fixed amount of work.
    if text[m.start():m.start() + 10] != "Vec::new()":
        bad.append(f"{line(m.start())}: {m[0]} not through the meter")
for m in re.finditer(r"^    (?:pub )?fn (\w+)|^ +(while|loop)\b", text, re.M):
    # The body: the first `{` alone on its line after the contract.
    body = re.compile(r"\n *\{\n", re.M).search(text, m.end())
    count["fn" if m[1] else "loop"] += 1
    if not text[body.end():].lstrip().startswith("meter.tick();"):
        bad.append(f"{line(m.start())}: {m[1] or m[2]} does not begin with a tick")

text = read("bits")
names = re.findall(r"^pub fn (\w+)", text, re.M)
for part in re.split(r"^(?=pub fn |(?:pub )?proof fn )", text, flags=re.M):
    m = re.match(r"pub fn (\w+)", part)
    if not m:
        continue
    for w in re.finditer(r"\bwhile\b|\bloop\b|\bfor \w+ in|\bVec\b|\b(\w+)\(", part[m.end():]):
        # Functions only call the ones above them, so there is no recursion.
        if not w[1] or w[1] in names[names.index(m[1]):]:
            bad.append(f"bits.rs: {m[1]}: {w[0]}")

print("\n".join(bad))
print(f"list.rs: {count['fn']} functions and {count['loop']} loops; bits.rs: {len(names)} functions; {len(bad)} uncounted")
sys.exit(bool(bad))
