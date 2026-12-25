"""Experiment 010: PHP(n+1 -> n) with the aggregated (cardinality) hole constraints is refuted by LP in one shot,
while CDCL on the pairwise clause form blows up. Different proof system / different representation, known theory (Cook-Coullard-Turan)."""
import time, numpy as np
from scipy.optimize import linprog
for n in (5, 10, 20, 40, 80):
    P = n + 1; nv = P * n; v = lambda p, h: p * n + h
    A, b = [], []
    for p in range(P):                      # sum_h x_ph >= 1   ->  -sum <= -1
        row = np.zeros(nv); row[[v(p, h) for h in range(n)]] = -1; A.append(row); b.append(-1)
    for h in range(n):                      # sum_p x_ph <= 1
        row = np.zeros(nv); row[[v(p, h) for p in range(P)]] = 1; A.append(row); b.append(1)
    t = time.time(); r = linprog(np.zeros(nv), A_ub=np.array(A), b_ub=b, bounds=(0, 1), method="highs")
    print(f"n={n}: LP status={r.status} ({'infeasible' if r.status == 2 else 'feasible?!'}) in {time.time()-t:.3f}s", flush=True)
