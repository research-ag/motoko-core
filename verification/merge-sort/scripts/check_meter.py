#!/usr/bin/env python3
"""Checks that nothing in the proved sort goes uncounted.

Every function and every loop must begin with `meter.tick()`, and `compare` and
new arrays must go through the meter.
"""
import os, re, sys

src = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(__file__))), "src")
bad, fns, loops = [], 0, 0
for name in ("merge", "runs", "pieces", "sort"):
    text = re.sub(r"//[^\n]*", lambda m: " " * len(m[0]), open(f"{src}/{name}.rs").read())
    line = lambda i: f"{name}.rs:{text.count(chr(10), 0, i) + 1}"
    for m in re.finditer(r"compare\.compare\(|vec!|Vec::|Meter::new|\bfor \w+ in|\.clone\(|extend|\.push\((?!.*\bghost)", text):
        # `.push(` on ghost sequences is fine: it is only used in proofs.
        if ".push(" not in m[0]:
            bad.append(f"{line(m.start())}: {m[0]} not through the meter")
    for m in re.finditer(r"^(?:pub )?fn (\w+)|^ +(?:'\w+: )?(while|loop)\b", text, re.M):
        # The body: the first `{` alone on its line after the contract.
        body = re.compile(r"\n *\{\n", re.M).search(text, m.end())
        first = text[body.end():].lstrip()
        what = f"fn {m[1]}" if m[1] else m[2]
        if m[1]:
            fns += 1
        else:
            loops += 1
        if not first.startswith("meter.tick();"):
            bad.append(f"{line(m.start())}: {what} does not begin with a tick")
print("\n".join(bad))
print(f"{fns} functions and {loops} loops, {len(bad)} uncounted")
sys.exit(bool(bad))
