"""Experiment 005: time to find/refute r-gate circuits for random 5-var functions (per-call wall limit)."""
import random, time, signal, json
from algorithms.sat_synth import synth
class TO(Exception): pass
def h(*a): raise TO()
signal.signal(signal.SIGALRM, h)
rng = random.Random(5); n = 5; out = []
for _ in range(4):
    f = rng.getrandbits(32) & ~1
    for r in range(4, 12):
        signal.alarm(45); t = time.time()
        try: res = synth(f, n, r)
        except TO: res = None
        signal.alarm(0)
        out.append(dict(f=hex(f), r=r, res=res, secs=round(time.time()-t, 2)))
        print(out[-1], flush=True)
        if res is not False: break   # found circuit (True) or timed out (None)
json.dump(out, open("data/synth_scaling_n5.json", "w"), indent=1)
