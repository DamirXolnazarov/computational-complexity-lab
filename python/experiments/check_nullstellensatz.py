import itertools, numpy as np, sys
pass
from experiments.side_b_nullstellensatz import php_axioms, deg
def rank2(M):
    M = M.copy() % 2; r = 0
    rows, cols = M.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c]), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        for i in range(rows):
            if i != r and M[i, c]: M[i] ^= M[r]
        r += 1
        if r == rows: break
    return r
for n in (2, 3):
    ax, nv = php_axioms(n)
    print("n", n, "nv", nv, "axioms", len(ax), "degrees", sorted({max(deg(m) for m in f) for f in ax}))
    for d in range(1, 8):
        monos = [sum(1 << i for i in c) for k in range(d + 1) for c in itertools.combinations(range(nv), k)]
        idx = {m: i for i, m in enumerate(monos)}; cols = []
        for f in ax:
            fd = max(deg(m) for m in f)
            for k in range(d - fd + 1):
                for c in itertools.combinations(range(nv), k):
                    mm = sum(1 << i for i in c); col = np.zeros(len(monos), dtype=np.uint8)
                    for t in f: col[idx[t | mm]] ^= 1
                    cols.append(col)
        if not cols: print(" d", d, "no columns"); continue
        A = np.array(cols).T; tgt = np.zeros((len(monos), 1), dtype=np.uint8); tgt[idx[0]] = 1
        r1, r2 = rank2(A), rank2(np.hstack([A, tgt]))
        print(" d", d, "cols", A.shape[1], "rank A", r1, "rank [A|1]", r2, "=> 1 in span:", r1 == r2)
        if r1 == r2: break
