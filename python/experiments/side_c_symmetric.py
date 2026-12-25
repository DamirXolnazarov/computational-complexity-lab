"""Experiment 012: exact B2 circuit cost of every symmetric function on 4 variables (value depends only on Hamming weight)."""
from algorithms.sat_synth import cost
n = 4; names = {}
res = []
for v in range(32):                 # bit w of v = value at weight w (w=0..4)
    f = sum(1 << t for t in range(16) if (v >> bin(t).count("1")) & 1)
    res.append((cost(f, n, sym=True), format(v, "05b")[::-1], hex(f)))
res.sort()
for c, pat, f in res: print(f"cost {c}  weights0..4={pat}  f={f}")
