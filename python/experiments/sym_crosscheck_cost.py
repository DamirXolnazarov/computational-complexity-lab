"""Experiment 009b: compare MINIMUM cost found by plain vs sym encoding on random n=5 functions of known cost <= k."""
import random
from experiments.sym_crosscheck_n5 import rand_fn, timed, n, N, M
ins = [sum(1 << t for t in range(N) if (t >> i) & 1) for i in range(n)]
def mincost(f, sym, kmax):
    if f in (0,) or f in ins: return 0
    for r in range(1, kmax + 1):
        res = timed(f, r, sym)
        if res is None: return "timeout"
        if res: return r
    return None
if __name__ == "__main__":
    rng = random.Random(77); n_ok = 0; bad = []
    for k in (3, 4, 5, 5, 6, 6):
        for _ in range(4):
            f = rand_fn(k, rng)
            a, b = mincost(f, False, k), mincost(f, True, k)
            n_ok += (a == b)
            if a != b: bad.append((hex(f), k, a, b)); print("MISMATCH", bad[-1], flush=True)
            if a is None or b is None: print("NOT FOUND within k (impossible!)", hex(f), k, a, b, flush=True)
    print("DONE functions:", n_ok + len(bad), "agree:", n_ok, "mismatches:", bad)
