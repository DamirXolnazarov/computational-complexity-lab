"""Experiment 002: PHP(n+1 pigeons, n holes), unsatisfiable; CDCL conflicts vs n.
Haken (1985) proved exponential resolution lower bounds; CDCL is resolution-based, so growth is expected.
This replicates a known result; finite n is evidence only."""
import json, time, sys
from pysat.solvers import Cadical153

def php(n):
    v = lambda p, h: p * n + h + 1  # pigeon p in 0..n, hole h in 0..n-1
    cl = [[v(p, h) for h in range(n)] for p in range(n + 1)]
    cl += [[-v(p, h), -v(q, h)] for h in range(n) for p in range(n + 1) for q in range(p + 1, n + 1)]
    return cl

if __name__ == "__main__":
    out = []
    for n in range(3, int(sys.argv[1]) + 1):
        t = time.time()
        with Cadical153(bootstrap_with=php(n)) as s:
            r = s.solve(); c = s.accum_stats()["conflicts"]
        out.append(dict(n=n, sat=r, conflicts=c, secs=round(time.time() - t, 2)))
        print(out[-1], flush=True)
        if out[-1]["secs"] > 60: break
    json.dump(out, open("data/pigeonhole.json", "w"), indent=1)
