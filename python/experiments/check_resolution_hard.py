import random, io, contextlib, time, collections
from experiments.check_resolution import bfs_min, unsat
from algorithms.min_resolution import min_refutation
rng = random.Random(11); t0 = time.time()
for nv, mlo, mhi, sz in ((3,4,6,(1,3)), (4,7,9,(2,3))):
    dist = collections.Counter(); tested = agree = 0; seen = set(); tries = 0
    while tested < 12 and time.time() - t0 < 200 and tries < 4000:
        tries += 1
        cl = [sorted(rng.sample(range(1, nv + 1), rng.randint(*sz))) for _ in range(rng.randint(mlo, mhi))]
        cl = [[v if rng.random() < .5 else -v for v in c] for c in cl]
        key = tuple(sorted(map(tuple, cl)))
        if key in seen or not unsat(cl, nv): continue
        seen.add(key)
        b = bfs_min(cl, 6)
        if b is None or b < (3 if nv == 3 else 4): continue     # only informative (longer) proofs
        with contextlib.redirect_stdout(io.StringIO()):
            s = min_refutation(cl, nv, False, 8)
        tested += 1; agree += (s == b); dist[b] += 1
        if s != b: print("MISMATCH", cl, b, s)
    print(f"nv={nv}: tested={tested} agree={agree} min-proof-length distribution={dict(sorted(dist.items()))} tries={tries}")
print("secs", round(time.time() - t0))
