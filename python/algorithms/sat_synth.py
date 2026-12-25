"""Exact synthesis of minimum B2 circuits via SAT (Knuth-style normal chains).
Nodes 0..n-1 inputs; gates n..n+r-1. Normal gates: g(0,0)=0. Output = last gate = f (f(0)=0).
Variables: sel[i,j,k] (gate i has fan-in j<k), op[i,p,q] for (p,q) in {01,10,11}, x[i,t] value of node i on row t>=1."""
import itertools, time
from pysat.solvers import Cadical153

def synth(f, n, r, sym=False, return_circuit=False, return_cnf=False):
    """Is there a normal r-gate circuit computing f (f(0)=0)? Returns (True/False/None, circuit|None)."""
    N = 1 << n
    cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    rows = range(1, N)
    nodes = range(n + r)
    x = {(i, t): new() for i in range(n, n + r) for t in rows}
    sel = {(i, j, k): new() for i in range(n, n + r) for j in range(i) for k in range(j + 1, i)}
    op = {(i, p, q): new() for i in range(n, n + r) for p, q in ((0, 1), (1, 0), (1, 1))}
    cl = []
    def val(i, t):  # literal-or-constant for node i on row t
        if i < n: return ('c', (t >> i) & 1)  # constant
        return ('v', x[i, t])
    for i in range(n, n + r):
        ks = [(j, k) for j in range(i) for k in range(j + 1, i)]
        cl.append([sel[i, j, k] for j, k in ks])
        for a in range(len(ks)):
            for b in range(a + 1, len(ks)):
                cl.append([-sel[i, *ks[a]], -sel[i, *ks[b]]])
        for j, k in ks:
            for t in rows:
                for a, b, c in itertools.product((0, 1), repeat=3):
                    # sel & x_j=a & x_k=b & x_i=c  ->  op(a,b)=c
                    c0 = [-sel[i, j, k]]; ok = True
                    for node, v in ((j, a), (k, b)):
                        tv = val(node, t)
                        if tv[0] == 'c':
                            if tv[1] != v: ok = False; break
                        else: c0.append(-tv[1] if v else tv[1])
                    if not ok: continue
                    c0.append(-x[i, t] if c else x[i, t])
                    if (a, b) == (0, 0):
                        if c == 1: cl.append(c0)          # normal: g(0,0)=0 so c must be 0
                    else:
                        o = op[i, a, b]
                        cl.append(c0 + [o if c else -o])
        if sym:  # a minimum circuit never uses constant-0 or projection gates
            o01, o10, o11 = op[i, 0, 1], op[i, 1, 0], op[i, 1, 1]
            for pat in ((0, 0, 0), (0, 1, 1), (1, 0, 1)):
                cl.append([(-o if v else o) for o, v in zip((o01, o10, o11), pat)])
    if sym:
        for i in range(n, n + r - 1):   # co-lex order of consecutive gates' fan-in pairs
            pairs_i = [(j, k) for j in range(i) for k in range(j + 1, i)]
            pairs_n = [(j, k) for j in range(i + 1) for k in range(j + 1, i + 1)]
            for (j, k) in pairs_i:
                for (j2, k2) in pairs_n:
                    if (k, j) > (k2, j2): cl.append([-sel[i, j, k], -sel[i + 1, j2, k2]])
        for i in range(n, n + r - 1):   # every non-output gate is used later
            users = [sel[l, j, k] for l in range(i + 1, n + r) for j in range(l) for k in range(j + 1, l) if i in (j, k)]
            cl.append(users)
    last = n + r - 1
    for t in rows:  # output constraint
        cl.append([x[last, t]] if (f >> t) & 1 else [-x[last, t]])
    if return_cnf: return cl, cnt[0]
    with Cadical153(bootstrap_with=cl) as s:
        if not s.solve(): return False
        if not return_circuit: return True
        m = set(v for v in s.get_model() if v > 0)
        gates = []
        for i in range(n, n + r):
            jk = [(j, k) for j in range(i) for k in range(j + 1, i) if sel[i, j, k] in m]
            assert len(jk) == 1
            gates.append((jk[0][0], jk[0][1], (op[i, 0, 1] in m, op[i, 1, 0] in m, op[i, 1, 1] in m)))
        return gates

def cost(f, n, rmax=12, sym=False):
    N = 1 << n; mask = (1 << N) - 1
    ins = [sum(1 << t for t in range(N) if (t >> i) & 1) for i in range(n)]
    g = f ^ mask if f & 1 else f      # normalize f(0)=0
    if g == 0: return 0
    if g in ins: return 0 if g == f else 1
    for r in range(1, rmax + 1):
        if synth(g, n, r, sym): return r
    return None

if __name__ == "__main__":
    import sys, collections, json
    n = int(sys.argv[1]); N = 1 << n
    hist = collections.Counter(); t0 = time.time()
    res = {}
    for f in range(1 << N):
        res[f] = cost(f, n); hist[res[f]] += 1
    print(n, dict(sorted(hist.items())), round(time.time() - t0, 1), "s")
