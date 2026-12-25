"""Independent checker 3: exhaustive BFS for the shortest resolution refutation (counting DISTINCT derived clauses)
vs the SAT encoding (algorithms.min_resolution) on random small unsatisfiable CNFs. Seed 7."""
import itertools, random, io, contextlib
from algorithms.min_resolution import min_refutation

def resolvents(c1, c2):
    out = set()
    for l in c1:
        if -l in c2:
            r = (c1 - {l}) | (c2 - {-l})
            if not any(-x in r for x in r):          # skip tautologies
                out.add(frozenset(r))
    return out

def bfs_min(axioms, maxd=7):
    ax = [frozenset(c) for c in axioms]
    frontier = {frozenset()}                          # states = sets of derived clauses
    for d in range(1, maxd + 1):
        nxt = set()
        for st in frontier:
            cur = set(ax) | set(st)
            for c1, c2 in itertools.combinations(cur, 2):
                for r in resolvents(c1, c2):
                    if r in cur: continue
                    if len(r) == 0: return d
                    nxt.add(frozenset(st | {r}))
        frontier = nxt
    return None

def unsat(clauses, nv):
    for bits in itertools.product([False, True], repeat=nv):
        if all(any((bits[abs(l) - 1] == (l > 0)) for l in c) for c in clauses): return False
    return True

if __name__ == "__main__":
    rng = random.Random(7); nv = 3; tested = agree = 0; seen = set()
    while tested < 25:
        m = rng.randint(4, 6)
        cl = [sorted(rng.sample([1, 2, 3], rng.randint(1, 3))) for _ in range(m)]
        cl = [[v if rng.random() < .5 else -v for v in c] for c in cl]
        key = tuple(sorted(map(tuple, cl)))
        if key in seen or not unsat(cl, nv): continue
        seen.add(key)
        b = bfs_min(cl, 6)
        if b is None: continue
        with contextlib.redirect_stdout(io.StringIO()):
            s = min_refutation(cl, nv, False, 8)
        tested += 1; agree += (s == b)
        if s != b: print("MISMATCH", cl, "bfs", b, "sat", s)
    print(f"tested={tested} agree={agree}")
