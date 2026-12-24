"""Experiment 001: random 3-SAT satisfiability threshold and CDCL hardness vs clause density.
Empirical only; finite-n evidence, not a theorem."""
import random, sys, json, statistics as st
from sat.cnf import random_ksat, cdcl_solve

def run(n=100, trials=40, ratios=(3.0,3.5,4.0,4.2,4.4,4.6,5.0,5.5), seed=0):
    rng = random.Random(seed); out = []
    for r in ratios:
        sat = 0; confl = []
        for _ in range(trials):
            a, c = cdcl_solve(random_ksat(n, round(r*n), 3, rng))
            sat += a is not None; confl.append(c)
        out.append(dict(n=n, ratio=r, frac_sat=sat/trials, median_conflicts=st.median(confl)))
        print(out[-1], flush=True)
    return out

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    json.dump(run(n), open(f"data/phase_transition_n{n}.json", "w"), indent=1)
