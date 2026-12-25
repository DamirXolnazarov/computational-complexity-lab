"""Experiment 011: exact Nullstellensatz degree over GF(2) (multilinear ring, x^2=x) for PHP(n+1->n).
Smallest d s.t. 1 = sum q_i f_i with deg(q_i f_i) <= d, f_i = axiom polynomials. Linear algebra over GF(2) with int bitsets."""
import itertools, sys, time
def php_axioms(n):
    P = n + 1; v = lambda p, h: p * n + h; ax = []
    for p in range(P):    # pigeon p unplaced: prod_h (1 + x_ph)
        poly = {0}
        for h in range(n):
            # multiply by (1 + x): terms m and m|x ; over GF(2) symmetric difference
            nxt = set()
            for m in poly:
                nxt ^= {m}; nxt ^= {m | (1 << v(p, h))}
            poly = nxt
        ax.append(poly)
    for h in range(n):    # two pigeons in hole h: x_ph * x_qh
        for p, q in itertools.combinations(range(P), 2):
            ax.append({(1 << v(p, h)) | (1 << v(q, h))})
    return ax, P * n
def deg(m): return bin(m).count("1")
def ns_degree(n, dmax):
    ax, nv = php_axioms(n)
    for d in range(1, dmax + 1):
        monos = [m for k in range(d + 1) for c in itertools.combinations(range(nv), k) for m in [sum(1 << i for i in c)]]
        idx = {m: i for i, m in enumerate(monos)}; basis = {}   # pivot -> vector
        def insert(vec):
            while vec:
                piv = vec.bit_length() - 1
                if piv in basis: vec ^= basis[piv]
                else: basis[piv] = vec; return True
            return False
        for f in ax:
            fd = max(deg(m) for m in f)
            for k in range(d - fd + 1):
                for c in itertools.combinations(range(nv), k):
                    mm = sum(1 << i for i in c); prod = set()
                    for t in f: prod ^= {t | mm}
                    vec = 0
                    for t in prod: vec ^= 1 << idx[t]
                    insert(vec)
        target = 1 << idx[0]
        vec = target
        while vec:
            piv = vec.bit_length() - 1
            if piv in basis: vec ^= basis[piv]
            else: break
        if vec == 0: return d
        print(f"  n={n}: degree {d} insufficient", flush=True)
    return None
if __name__ == "__main__":
    for n in (1, 2, 3):
        t = time.time(); print(f"PHP n={n}: NS degree over GF(2) =", ns_degree(n, 6), f"({time.time()-t:.1f}s)", flush=True)
