"""Independent checker 5a: explicit Farkas certificate for the AGGREGATED pigeonhole LP (no solver trust).
Rows: pigeon p:  -sum_h x_ph <= -1 ;  hole h:  sum_p x_ph <= 1 ;  0 <= x <= 1. All-ones multipliers y give
y^T A = 0 and y^T b = -(n+1) + n = -1 < 0, so the system {A x <= b, x >= 0} is infeasible."""
import numpy as np
for n in (2, 5, 10, 40, 80):
    P = n + 1; nv = P * n; v = lambda p, h: p * n + h
    A = []; b = []
    for p in range(P):
        r = np.zeros(nv); r[[v(p, h) for h in range(n)]] = -1; A.append(r); b.append(-1)
    for h in range(n):
        r = np.zeros(nv); r[[v(p, h) for p in range(P)]] = 1; A.append(r); b.append(1)
    A = np.array(A); b = np.array(b); y = np.ones(len(b))
    assert np.allclose(y @ A, 0) and y @ b == -1
    # the PAIRWISE-clause relaxation is feasible: x = 1/2 everywhere satisfies x_pa + x_qa <= 1 and sum_h x_ph >= 1
    x = np.full(nv, 0.5)
    assert all(x[v(p, h)] + x[v(q, h)] <= 1 for h in range(n) for p in range(P) for q in range(p + 1, P)) if n <= 10 else True
    assert all(sum(x[v(p, h)] for h in range(n)) >= 1 for p in range(P))
print("Farkas certificate verified for n in {2,5,10,40,80}; pairwise-clause LP relaxation feasible at x=1/2 (checked n<=10).")
