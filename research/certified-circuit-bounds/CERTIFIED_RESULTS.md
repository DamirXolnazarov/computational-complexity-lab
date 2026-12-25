# B4 result: certified lower bounds for all 4-variable NPN classes
Date: 2026-12-25. Code: `python/experiments/certify_circuits.py`. Data: `data/certificates_n4.json` (per-class sizes and SHA-256 prefixes of each CNF and proof), log `data/audit/certify_n4.log`.

## Claim (precise)
For each of the 218 NPN classes of 4-variable Boolean functions whose table cost is c >= 2 (classes of cost 2..7: 5, 20, 34, 75, 72, 12):
1. **Upper bound (simulated):** a c-gate circuit over the full binary basis (normal chain) was extracted from the SAT model of the plain encoding and its truth table simulated by separate code: 218/218 correct.
2. **Lower bound (certified):** the plain CNF "an r = c-1 gate chain computing f exists" is UNSAT; CaDiCaL 1.9.x (PySAT `cadical195`) produced a DRAT proof, and **drat-trim verified it: 218/218 "s VERIFIED"**. Total 679 MB of proofs checked (largest 67.5 MB, hardest class 52 s end-to-end).
3. **Negative control:** for each class, the satisfiable r = c CNF with a bogus "proof" consisting of the empty clause was **rejected by the checker: 218/218**. (An earlier control that truncated the proof was flawed — truncation of a small proof can remain valid — and was replaced.)
4. Monotonicity: the plain encoding (unused gates allowed, output = last gate) is monotone in r (a circuit with fewer gates can be padded by dummy gates inserted right after the inputs), so UNSAT at c-1 implies cost >= c.
Hence **cost(class) = c** for these 218 classes, with the lower bound certified by an independent checker and the upper bound by simulation.

## Checker provenance
drat-trim source tarball from github.com/marijnheule/drat-trim (master, downloaded 2026-12-25): sha256 `334099b54c2ac9c5a38a6509c705b4fca1f98ebfcba99c2f49366281a16d6186`. Built in an isolated scratch directory with `cc -O2 -std=c99 -o drat-trim drat-trim.c`: binary sha256 `f58f63b0f76945d4c4c9ff6e87afaf870f579e67c0f7cca589492df8fc7ebd47`. drat-trim is an unverified checker (it is independent of the solver but not formally verified; a verified LRAT checker such as cake_lpr would give stronger assurance).

## What is NOT certified
- That the CNF faithfully encodes "a normal chain of r gates computing f". Evidence only: BFS agreement for n <= 3, agreement of two encodings, simulation of extracted circuits, agreement with the published table. A formal proof of encoding correctness is not attempted.
- Normal-chain normalization (f(0) = 0 and every gate g(0,0) = 0 loses no generality) is a standard fact I did not prove here.
- Class invariance (cost is constant on NPN classes for cost >= 2; free negation/permutation in the basis) is standard but not formalized; it extends the 218 certified representatives to all 65,536 functions.
- Costs 0-1 (4 classes: constants, inputs/negated inputs, AND-type, XOR-type): trivial/convention-dependent; not certified here (a function that is not constant or an input needs at least one gate).
- Agreement with Knuth's table is via a secondary source (Haaswijk et al. 2017, Table I); Knuth's book was not read.

## Takeaway
The weakest item in the experiment audit (the lower-bound side of the n = 4 circuit table) is now backed by independently checked proofs, modulo the encoding-correctness link above. This is a reproduction and certification of known values, not a new mathematical result.

## Addendum: the pigeonhole resolution lower bound (PHP with 3 pigeons, 2 holes)
`python/experiments/certify_resolution.py 9`. CNF of the DAG-resolution encoding (no weakening, tautologies forbidden) for s = 9 derived clauses: 1,872 variables, 336,081 clauses, sha256-prefix `72c65c762ba14afc`. **Kissat** (UNSAT, 467 s) wrote a 2,257,838,808-byte DRAT proof (sha256-prefix `d73424eae8cb8798`), and **drat-trim verified it ("s VERIFIED", 590 s)**. A small test at s = 7 (23 MB proof) also verified. Together with the 10-step refutation found at s = 10 and replayed by independent Python code, this certifies: the minimum resolution refutation of PHP(3,2) in this model has exactly 10 steps, modulo the same caveat as above (the CNF-to-claim encoding link is validated, not certified; for this encoding it was cross-checked against exhaustive BFS on 49 small formulas). The proof and CNF files were deleted after verification (2.3 GB); they are regenerable with the script.
