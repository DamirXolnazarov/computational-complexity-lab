"""Exact minimum-length resolution refutation via SAT. A refutation = s derived clauses; each is the resolvent of two
earlier clauses (axioms or derived) on a pivot variable, no tautologies, no weakening; the last is empty.
dag mode: derived clauses may be reused. tree mode: each derived clause is used at most once."""
import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def php(n):
    v = lambda p, h: p * n + h + 1
    cl = [[v(p, h) for h in range(n)] for p in range(n + 1)]
    cl += [[-v(p, h), -v(q, h)] for h in range(n) for p in range(n + 1) for q in range(p + 1, n + 1)]
    return cl, (n + 1) * n

def exists_refutation(axioms, nv, s, tree=False, return_cnf=False):
    a = len(axioms); T = a + s
    top = [0]
    def new(): top[0] += 1; return top[0]
    lit = lambda l: 2 * (abs(l) - 1) + (1 if l < 0 else 0)          # literal index 0..2nv-1
    L = 2 * nv
    p = {(i, l): new() for i in range(a, T) for l in range(L)}      # presence in derived clauses
    def P(i, l):  # presence: constant for axioms, var for derived. returns ('c',bool) or ('v',var)
        if i < a: return ('c', l in {lit(x) for x in axioms[i]})
        return ('v', p[i, l])
    cl = []
    sel = {}
    for i in range(a, T):
        for v in range(nv): cl.append([-p[i, 2 * v], -p[i, 2 * v + 1]])
    for i in range(a, T):
        opts = []
        for j in range(i):
            for k in range(i):
                if j == k: continue
                for v in range(nv):
                    pos, neg = 2 * v, 2 * v + 1
                    pj, nk = P(j, pos), P(k, neg)
                    if pj == ('c', False) or nk == ('c', False): continue
                    x = new(); sel[i, j, k, v] = x; opts.append(x)
                    for t in (pj, nk):
                        if t[0] == 'v': cl.append([-x, t[1]])
                    for l in range(L):
                        if l in (pos, neg): cl.append([-x, -p[i, l]]); continue
                        a1, a2, r = P(j, l), P(k, l), p[i, l]
                        # r <-> a1 or a2
                        for tt in (a1, a2):
                            if tt[0] == 'c':
                                if tt[1]: cl.append([-x, r])
                            else: cl.append([-x, -tt[1], r])
                        ors = [tt[1] for tt in (a1, a2) if tt[0] == 'v']
                        if any(tt == ('c', True) for tt in (a1, a2)): continue
                        cl.append([-x, -r] + ors)
        cl.append(opts)
        for u, w in itertools.combinations(opts, 2): cl.append([-u, -w])
    last = T - 1
    for l in range(L): cl.append([-p[last, l]])
    if tree:   # derived clause i used as a premise at most once
        for i in range(a, T - 1):
            uses = [x for (ii, j, k, v), x in sel.items() if j == i or k == i]
            for u, w in itertools.combinations(uses, 2): cl.append([-u, -w])
    if return_cnf: return cl, top[0]
    with Cadical153(bootstrap_with=cl) as sv:
        if not sv.solve(): return False
        m = set(x for x in sv.get_model() if x > 0)
        proof = []
        for (i, j, k, v), x in sorted(sel.items()):
            if x in m: proof.append((i, j, k, v))
        return proof

def min_refutation(axioms, nv, tree=False, smax=40):
    for s in range(1, smax + 1):
        t = time.time(); r = exists_refutation(axioms, nv, s, tree)
        print(f"  s={s}: {'SAT' if r else 'UNSAT'} ({time.time()-t:.1f}s)", flush=True)
        if r:
            check_proof(axioms, nv, r)
            return s

def check_proof(axioms, nv, proof):
    """Independent verifier: replay each step with plain Python sets; last clause must be empty."""
    cls = [frozenset(c) for c in axioms]
    for (i, j, k, v) in sorted(proof):
        assert i == len(cls), "steps out of order"
        a, b = cls[j], cls[k]
        assert (v + 1) in a and -(v + 1) in b, "pivot not present"
        cls.append(frozenset((a - {v + 1}) | (b - {-(v + 1)})))
    assert len(cls[-1]) == 0, "last clause not empty"
    return True


if __name__ == "__main__":
    n = int(sys.argv[1]); tree = len(sys.argv) > 2 and sys.argv[2] == "tree"
    ax, nv = php(n); print(f"PHP n={n} {'tree' if tree else 'dag'}: min refutation length =", min_refutation(ax, nv, tree))

