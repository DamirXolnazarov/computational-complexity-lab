"""Certify 'PHP(3 pigeons, 2 holes) has no resolution refutation with s derived clauses' for s = 9 (and smaller as a test).
CNF from algorithms.min_resolution (DAG-resolution, no weakening, tautologies forbidden). Solver: Kissat (writes a DRAT proof),
checker: drat-trim (independent).  Usage: PYTHONPATH=python DRAT_TRIM=... uv run python -m experiments.certify_resolution S"""
import os, subprocess, sys, time, hashlib
from algorithms.min_resolution import php, exists_refutation
s = int(sys.argv[1]); OUT = "data/certs"; os.makedirs(OUT, exist_ok=True)
ax, nv = php(2)
cl, nvars = exists_refutation(ax, nv, s, False, return_cnf=True)
cnf = f"{OUT}/php2_s{s}.cnf"; proof = f"{OUT}/php2_s{s}.proof"
with open(cnf, "w") as f:
    f.write(f"p cnf {nvars} {len(cl)}\n")
    for c in cl: f.write(" ".join(map(str, c)) + " 0\n")
print(f"s={s}: CNF vars={nvars} clauses={len(cl)}", flush=True)
t = time.time()
r = subprocess.run(["kissat", "-q", "-f", cnf, proof], capture_output=True, text=True)
print(f"kissat exit={r.returncode} (20=UNSAT,10=SAT) secs={time.time()-t:.0f} proof_bytes={os.path.getsize(proof) if os.path.exists(proof) else None}", flush=True)
if r.returncode != 20: sys.exit(1)
t = time.time()
c = subprocess.run([os.environ["DRAT_TRIM"], cnf, proof, "-t", "20000"], capture_output=True, text=True)
ok = "s VERIFIED" in c.stdout
print(f"drat-trim VERIFIED={ok} secs={time.time()-t:.0f}", flush=True)
h = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
print(f"cnf_sha={h(cnf)} proof_sha={h(proof)}")
