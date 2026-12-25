"""Experiment B4: certified exact circuit sizes for the 4-variable NPN classes.

For each class representative f with table cost c >= 2:
  upper bound : extract a c-gate circuit from the SAT model of the PLAIN encoding and SIMULATE it;
  lower bound : the PLAIN encoding for r = c-1 gates is UNSAT; CaDiCaL (via PySAT cadical195) emits a DRAT proof
                which the independent checker drat-trim verifies.  The plain encoding is monotone in r (a circuit with
                fewer gates can be padded with unused gates inserted right after the inputs), so UNSAT at r = c-1
                certifies cost >= c.
NOT certified: that the CNF encodes "exists an r-gate (normal-chain) circuit computing f" (validated by BFS for n<=3,
two encodings, simulation, and agreement with the published table).
Env: DRAT_TRIM = path to drat-trim binary.  Usage:
  PYTHONPATH=python DRAT_TRIM=... uv run python -m experiments.certify_circuits [--only-cost K] [--workers W] [--tamper]
"""
import argparse, hashlib, json, multiprocessing as mp, os, subprocess, sys, time
from pysat.solvers import Solver
from algorithms.sat_synth import synth
from algorithms.npn_n4 import M
from experiments.check_circuits import simulate

N_VARS = 4
OUT = os.environ.get("CERT_DIR", "data/certs")


def write_dimacs(path, cl, nv):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(cl)}\n")
        for c in cl:
            f.write(" ".join(map(str, c)) + " 0\n")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()[:16]


def run_checker(cnf, drat, timeout):
    r = subprocess.run([os.environ["DRAT_TRIM"], cnf, drat, "-t", str(timeout)],
                       capture_output=True, text=True, timeout=timeout + 60)
    return ("s VERIFIED" in r.stdout), r.stdout


def job(a):
    rep, c, tamper = a
    n = N_VARS
    g = rep ^ M if rep & 1 else rep
    t0 = time.time()
    gates = synth(g, n, c, sym=False, return_circuit=True)
    ub_ok = isinstance(gates, list) and simulate(gates, n) == g
    cl, nv = synth(g, n, c - 1, sym=False, return_cnf=True)
    cnf = f"{OUT}/rep{rep:04x}_r{c-1}.cnf"; drat = cnf.replace(".cnf", ".drat")
    write_dimacs(cnf, cl, nv)
    s = Solver(name="cadical195", bootstrap_with=cl, with_proof=True)
    sat = s.solve(); proof = s.get_proof() if not sat else None; s.delete()
    res = dict(rep=hex(rep), cost=c, r=c - 1, upper_bound_circuit_simulated=ub_ok, unsat=(not sat),
               n_clauses=len(cl), n_vars=nv)
    if sat:
        res.update(verified=False, note="SAT at r=c-1: table cost would be too high")
        return res
    with open(drat, "w") as f:
        f.write("\n".join(proof) + "\n")
    res["proof_lines"] = len(proof); res["proof_bytes"] = os.path.getsize(drat)
    res["cnf_sha256_16"] = sha(cnf); res["drat_sha256_16"] = sha(drat)
    ok, _ = run_checker(cnf, drat, 900)
    res["verified"] = ok
    if tamper:   # negative control: the checker must REJECT a bogus refutation of a SATISFIABLE formula
        cl2, nv2 = synth(g, n, c, sym=False, return_cnf=True)      # r = c is satisfiable (circuit exists)
        cnf2 = cnf.replace(f"_r{c-1}.cnf", f"_r{c}_sat.cnf"); bogus = cnf2.replace(".cnf", ".bogus")
        write_dimacs(cnf2, cl2, nv2)
        with open(bogus, "w") as f:
            f.write("0\n")                                          # claims the empty clause is derivable
        ok2, _ = run_checker(cnf2, bogus, 300)
        res["negative_control_bogus_proof_rejected"] = (not ok2)
        os.remove(cnf2); os.remove(bogus)
    if ok:
        os.remove(drat); os.remove(cnf)      # keep only hashes/sizes; files are regenerable and large
    res["secs"] = round(time.time() - t0, 1)
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--only-cost", type=int, default=None)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--tamper", action="store_true")
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--out", default="data/certificates_n4.json")
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    table = {int(h, 16): v for h, v in json.load(open("data/npn4_costs.json")).items()}
    jobs = [(rep, c, a.tamper) for rep, c in sorted(table.items()) if c >= 2 and (a.only_cost in (None, c))]
    if a.limit: jobs = jobs[: a.limit]
    print(f"{len(jobs)} classes to certify", flush=True)
    results = []
    with mp.Pool(a.workers) as pool:
        for r in pool.imap_unordered(job, jobs):
            results.append(r)
            print(json.dumps(r), flush=True)
            json.dump(results, open(a.out, "w"), indent=1)
    done = len(results)
    print(f"SUMMARY classes={done} all_unsat={all(r['unsat'] for r in results)} "
          f"all_verified={all(r.get('verified') for r in results)} "
          f"all_upper_bounds_simulated={all(r['upper_bound_circuit_simulated'] for r in results)}")
