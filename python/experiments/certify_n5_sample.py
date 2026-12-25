"""B4 extension: certify exact costs for a SAMPLE of 5-variable functions (cost <= 7 only; higher costs need UNSAT at r>=7 with
the plain encoding, infeasible here). Sample = functions computed by random circuits of 4..7 gates (seed 5): a BIASED sample of
easy functions, NOT representative of all 5-variable functions (published Table II: most 5-input functions cost 9-10).
Per function: exact cost c via the symmetry-broken search; upper bound = extracted circuit simulated; lower bound = DRAT proof of
UNSAT at r = c-1 (plain encoding) verified by drat-trim.  Env DRAT_TRIM."""
import json, os, random, sys, time, multiprocessing as mp
from algorithms.sat_synth import cost, synth
from experiments.check_circuits import simulate
from experiments.certify_circuits import write_dimacs, sha, run_checker
from pysat.solvers import Solver
n = 5; NN = 32; MASK = (1 << NN) - 1; OUT = "data/certs"

def rand_fn(k, rng):
    ins = [sum(1 << t for t in range(NN) if (t >> i) & 1) for i in range(n)]
    nodes = list(ins)
    for _ in range(k):
        a, b = rng.sample(range(len(nodes)), 2); op = rng.randrange(1, 16); x, y = nodes[a], nodes[b]; r = 0
        if op & 1: r |= ~x & ~y
        if op & 2: r |= ~x & y
        if op & 4: r |= x & ~y
        if op & 8: r |= x & y
        nodes.append(r & MASK)
    f = nodes[-1]
    return f ^ MASK if f & 1 else f

def job(f):
    t0 = time.time(); c = cost(f, n, rmax=7, sym=True)
    if c is None or c < 2: return dict(f=hex(f), cost=c, skipped=True)
    gates = synth(f, n, c, sym=False, return_circuit=True)
    ub = isinstance(gates, list) and simulate(gates, n) == f
    cl, nv = synth(f, n, c - 1, sym=False, return_cnf=True)
    cnf = f"{OUT}/n5_{f:08x}_r{c-1}.cnf"; drat = cnf.replace(".cnf", ".drat")
    write_dimacs(cnf, cl, nv)
    s = Solver(name="cadical195", bootstrap_with=cl, with_proof=True); sat = s.solve(); pr = None if sat else s.get_proof(); s.delete()
    res = dict(f=hex(f), cost=c, r=c - 1, ub_simulated=ub, unsat=(not sat))
    if not sat:
        open(drat, "w").write("\n".join(pr) + "\n"); res["proof_bytes"] = os.path.getsize(drat)
        ok, _ = run_checker(cnf, drat, 1500); res["verified"] = ok
        os.remove(drat)
    os.remove(cnf); res["secs"] = round(time.time() - t0, 1)
    return res

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "40"
    if mode == "sym":      # all symmetric 5-variable functions (value depends only on Hamming weight), normalised f(0)=0
        fs = []
        for v in range(64):
            f = sum(1 << t for t in range(NN) if (v >> bin(t).count("1")) & 1)
            f = f ^ MASK if f & 1 else f
            if f not in fs and f != 0: fs.append(f)
    else:
        K = int(mode); rng = random.Random(5); fs = []
        while len(fs) < K:
            f = rand_fn(rng.randint(4, 7), rng)
            if f not in fs and f != 0: fs.append(f)
    out = []
    with mp.Pool(8) as pool:
        for r in pool.imap_unordered(job, fs):
            out.append(r); print(json.dumps(r), flush=True); json.dump(out, open(os.environ.get("N5_OUT","data/certificates_n5_sample.json"), "w"), indent=1)
    good = [r for r in out if not r.get("skipped")]
    print(f"SUMMARY sampled={len(out)} certified_candidates={len(good)} verified={sum(bool(r.get('verified')) for r in good)} "
          f"ub_ok={sum(bool(r.get('ub_simulated')) for r in good)} cost_hist={sorted(__import__('collections').Counter(r['cost'] for r in good).items())}")
