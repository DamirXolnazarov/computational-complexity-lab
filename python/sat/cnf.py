"""CNF formulas as lists of clauses; literals are nonzero ints (DIMACS convention)."""
import random, itertools, subprocess, tempfile, os
from pysat.solvers import Cadical153

CNF = list[list[int]]

def random_ksat(n: int, m: int, k: int = 3, rng: random.Random | None = None) -> CNF:
    """Uniform random k-SAT: m clauses, each on k distinct variables with random signs."""
    rng = rng or random.Random()
    return [[v if rng.random() < .5 else -v for v in rng.sample(range(1, n + 1), k)] for _ in range(m)]

def evaluate(cnf: CNF, assignment: dict[int, bool]) -> bool:
    """The polynomial-time verifier V(phi, certificate): the NP certificate check."""
    return all(any(assignment[abs(l)] == (l > 0) for l in c) for c in cnf)

def brute_force(cnf: CNF, n: int):
    """Exhaustive 2^n search; the ground-truth oracle for small n."""
    for bits in itertools.product([False, True], repeat=n):
        a = {i + 1: b for i, b in enumerate(bits)}
        if evaluate(cnf, a):
            return a
    return None

def cdcl_solve(cnf: CNF):
    """Returns (assignment|None, conflicts)."""
    with Cadical153(bootstrap_with=cnf) as s:
        if not s.solve():
            return None, s.accum_stats().get("conflicts", 0)
        model = s.get_model()
        return {abs(l): l > 0 for l in model}, s.accum_stats().get("conflicts", 0)

def to_dimacs(cnf: CNF, n: int) -> str:
    return f"p cnf {n} {len(cnf)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cnf)

def kissat_solve(cnf: CNF, n: int, timeout: int = 60):
    """Run the Kissat binary. Returns True/False/None(unknown)."""
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(to_dimacs(cnf, n)); path = f.name
    try:
        r = subprocess.run(["kissat", "-q", path], capture_output=True, text=True, timeout=timeout)
        return {10: True, 20: False}.get(r.returncode)
    except subprocess.TimeoutExpired:
        return None
    finally:
        os.unlink(path)
