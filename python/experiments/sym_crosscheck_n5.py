"""Experiment 009: n=5 cross-check. Build f from a random k-gate circuit (so cost(f) <= k). Require:
 sym finds a circuit at r=k (else the pruning lost a solution), and plain/sym agree at every r in [k-2,k]."""
import random, time, multiprocessing as mp
from algorithms.sat_synth import synth
n = 5; N = 32; M = (1 << N) - 1
def rand_fn(k, rng):
    ins = [sum(1 << t for t in range(N) if (t >> i) & 1) for i in range(n)]
    nodes = list(ins)
    for _ in range(k):
        a, b = rng.sample(range(len(nodes)), 2); op = rng.randrange(1, 16)
        x, y = nodes[a], nodes[b]; r = 0
        if op & 1: r |= ~x & ~y
        if op & 2: r |= ~x & y
        if op & 4: r |= x & ~y
        if op & 8: r |= x & y
        nodes.append(r & M)
    f = nodes[-1]
    return f ^ M if f & 1 else f
def w(f, r, sym, q): q.put(synth(f, n, r, sym))
def timed(f, r, sym, lim=90):
    q = mp.Queue(); p = mp.Process(target=w, args=(f, r, sym, q)); p.start(); p.join(lim)
    if p.is_alive(): p.kill(); p.join(); return None
    return q.get()
if __name__ == "__main__":
    rng = random.Random(9); bad = []; checked = 0; skipped = 0
    for k in (3, 4, 5, 5, 6, 6, 6):
        for _ in range(3):
            f = rand_fn(k, rng)
            if f in (0, M) or bin(f).count("1") in (0, N): continue
            for r in range(max(1, k - 2), k + 1):
                a, b = timed(f, r, False), timed(f, r, True)
                if a is None or b is None: skipped += 1; continue
                checked += 1
                if a != b or (r == k and b is not True and a is not True):
                    bad.append((hex(f), k, r, a, b)); print("MISMATCH", bad[-1], flush=True)
            print("k", k, hex(f), "ok so far; checked", checked, "skipped", skipped, flush=True)
    print("DONE checked", checked, "skipped(timeouts)", skipped, "mismatches", bad)
