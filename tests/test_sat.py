import random
from sat.cnf import random_ksat, brute_force, cdcl_solve, evaluate, kissat_solve

def test_solvers_agree_with_brute_force():
    rng = random.Random(1); n = 10
    for _ in range(200):
        f = random_ksat(n, rng.randint(20, 55), 3, rng)
        bf = brute_force(f, n); a, _ = cdcl_solve(f); k = kissat_solve(f, n)
        assert (bf is not None) == (a is not None) == k
        if a is not None:  # certificate verification
            full = {i: a.get(i, False) for i in range(1, n+1)}
            assert evaluate(f, full)
