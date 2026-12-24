"""Experiment 006: UNSAT proof time vs r for random n=4,5 functions, each query in a subprocess with hard timeout."""
import random, time, json, sys, multiprocessing as mp
from algorithms.sat_synth import synth

def worker(f, n, r, q): q.put(synth(f, n, r))

def timed(f, n, r, limit):
    q = mp.Queue(); p = mp.Process(target=worker, args=(f, n, r, q)); t = time.time(); p.start(); p.join(limit)
    if p.is_alive(): p.kill(); p.join(); return None, limit
    return q.get(), round(time.time() - t, 2)

if __name__ == "__main__":
    limit = 60; out = []
    for n, nf in ((4, 12), (5, 12)):
        rng = random.Random(100 + n)
        for _ in range(nf):
            f = rng.getrandbits(1 << n) & ~1
            for r in range(3, 13):
                res, secs = timed(f, n, r, limit)
                out.append(dict(n=n, f=hex(f), r=r, res=res, secs=secs)); print(out[-1], flush=True)
                if res is not False: break
            json.dump(out, open("data/synth_scaling2.json", "w"), indent=1)
