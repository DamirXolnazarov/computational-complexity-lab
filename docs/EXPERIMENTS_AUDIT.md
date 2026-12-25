# Experiment audit (Task 3) — reproduction on 2026-12-25
Everything below was re-run from a clean command with `scripts/audit_run.sh` (sequential, so timings are not distorted
by parallel jobs; checkers were run afterwards, except the cheap resolution/circuit checkers which ran on other cores
while the last long job was running). Raw logs: `data/audit/*.log`, summary `data/audit/summary.txt`, environment
`data/audit/environment.txt`.

**Environment:** Apple M4 (10 cores, 16 GB), macOS 26.2 arm64, Python 3.12.16 (uv venv), python-sat 1.9.dev27 (solver:
CaDiCaL 1.5.3 via `Cadical153`), numpy 2.5.5, scipy 1.18.1 (HiGHS LP), Kissat 4.0.5, Lean 4.37.1. Repo commit at start: ba07a2f.
**Determinism:** every experiment is deterministic given the seed and solver version; all reported numbers reproduced
*exactly* (including solver conflict counts). Runtimes vary a little (±~10%) between runs.

Three things that must not be conflated (the audit's central point):
1. **Solver runtime / conflicts** (what a particular solver did on particular instances) — an *observation*.
2. **Proof size** (length of a certificate, e.g. a resolution refutation) — a *mathematical object* we can check.
3. **A lower bound** (a theorem over all proofs / all sizes) — can only come from a proof, never from (1).
No experiment below establishes (3).

---
## A. Random 3-SAT phase transition
- Code: `python/experiments/phase_transition.py`; `PYTHONPATH=python uv run python -m experiments.phase_transition 60`.
- Parameters: n=60 variables, 40 formulas per ratio, ratios {3.0,3.5,4.0,4.2,4.4,4.6,5.0,5.5}, m = round(ratio·n), seed 0, CaDiCaL.
- Result (reproduced): satisfiable fraction 1.0, 1.0, 0.85, 0.90, 0.50, 0.225, 0.075, 0.0; median conflicts peak 84–89 at ratios 4.4–4.6.
- Runtime 0.5 s. Independent checker: `tests/test_sat.py` (CDCL vs Kissat vs brute force agree on 200 random 10-var formulas; certificates verified).
- Limits: 40 samples per ratio ⇒ standard error ≈ 0.08 on fractions (the 4.0 vs 4.2 non-monotonicity is sampling noise); n=60 only; the known threshold ≈4.27 is from the literature, not derived here. Says nothing asymptotic.

## B. Pigeonhole formulas and CDCL (relation to Haken)
- Code: `python/experiments/pigeonhole.py`; `... -m experiments.pigeonhole 10`. Formula: PHP with n+1 pigeons, n holes, clauses: each pigeon in some hole; for each hole every pair of pigeons not both in it. CaDiCaL, default settings, no seed (deterministic).
- Result (reproduced exactly): conflicts n=3..10 = 7, 32, 137, 994, 6383, 37288, 319668, 2657952; time at n=10 52.9–57.9 s.
- Independent checking: UNSAT is a mathematical fact (pigeonhole), so the status is not in doubt; **no proof was extracted or checked** (no DRAT proof checker used).
- **Interpretation (corrected):** conflict counts are a *solver observation*. A CDCL run induces a resolution refutation, so large conflict counts are *consistent with* Haken's theorem that resolution refutations of these formulas are exponentially long, but they do **not** prove it and do not measure proof size exactly. Haken (1985) itself was **not** read (paywalled; see `LITERATURE_VERIFIED.md`); our statement of it is secondary.
- Limits: one solver, default heuristics (a different solver or symmetry breaking changes the numbers drastically); n ≤ 10.

## C. Exact circuit synthesis (basis: all 16 two-input gates; constants and inputs free; gates use two distinct earlier nodes)
- Code: `python/algorithms/min_circuit.py` (BFS), `sat_synth.py` (SAT encoding, normal chains), `npn_n4.py` (222 classes via input permutation, input negation, output negation).
- Results (reproduced): n=2 histogram {0:4,1:12}; n=3 BFS **and** SAT agree {0:5,1:33,2:114,3:80,4:24}; n=4 over all 65,536 functions {0:6,1:64,2:456,3:2474,4:10624,5:24184,6:25008,7:2720}, 222 classes, max 7. Runtimes: BFS n=3 4.4 s; SAT n=3 0.4 s; n=4 201 s.
- Independent checkers (new, this audit):
  1. *Upper bounds, constructively:* for 300 random 4-var functions (seed 2026) the circuit was **extracted from the SAT model and simulated**; 0 failures (`data/audit/check_circuits.log`).
  2. *Class reduction:* for the same 300 functions the cost computed **directly** (no class shortcut) equals the class-table cost whenever the class cost ≥ 2; 0 mismatches.
  3. *Two encodings* (plain vs symmetry-broken) agree: all 222 n=4 class reps and 24 random n=5 functions (Exps 008–009).
  4. BFS (exhaustive) vs SAT for n ≤ 3.
- **Compared with the published table:** our class- and function-level costs match Table I of Haaswijk et al. (ISMVL 2017), which reproduces Knuth's TAOCP 4A computation, exactly for costs 2–7; costs 0–1 differ only by the negation convention (literals free in the published count, one gate in ours). See `research/certified-circuit-bounds/PLAN_AND_COMPARISON.md`. (Secondary source: Knuth's book itself not read.)
- **Certified (B4, 2026-12-25):** for all 218 classes of cost 2..7 the lower bound "no (c-1)-gate circuit" has a DRAT proof verified by drat-trim (218/218), with the c-gate circuit simulated (218/218) and bogus-proof negative controls rejected (218/218); see `research/certified-circuit-bounds/CERTIFIED_RESULTS.md`. Remaining gap: the CNF-to-claim encoding link is not certified.
- **Previously not independently checked (now certified as above, modulo the encoding link):** the *lower-bound side* ("no circuit of r gates") at n=4 rests on UNSAT answers from the same SAT encoding family (cross-validated by BFS only up to n=3 and by the plain-vs-symmetry comparison). No DRAT proofs were checked. **Not compared with a published table** (e.g. Knuth) — so I do not claim these numbers are new, and they are very likely known.
- Limits: n ≤ 4 exact; the model conventions (constants free, ¬x costs 1 gate, no repeated fan-in) affect low counts.
- Scaling note (Exps 005/006/008): UNSAT time grows ~20× per extra gate at n=5; this is an observation about one encoding/solver, not a hardness result.

## D. Shortest resolution refutation (exact)
- Code: `python/algorithms/min_resolution.py` (`... -m algorithms.min_resolution 2`). Model: DAG-like resolution, s derived clauses, each the resolvent of two earlier clauses on a pivot, no weakening, tautologies forbidden, last clause empty.
- Result (reproduced): PHP(2 pigeons,1 hole) = 2 steps; **PHP(3 pigeons,2 holes) = 10 steps** (s=9 UNSAT in 525 s, s=10 SAT in 5.4 s; total 561 s wall).
- Independent checkers: (i) SAT answers: a plain-Python replay (`check_proof`) verified the 10-step proof; (ii) *lower-bound side cross-validated by exhaustive BFS on tiny formulas*: 25 random 3-var unsat formulas, 12 more 3-var ones with proof length 3, and 12 on 4 variables (proof lengths 4–6): **49/49 agree** (`check_resolution*.py`). The BFS cannot reach length 9–10, so the PHP(3,2) lower bound "no 9-step proof" rests on the encoding validated at shorter lengths, plus the earlier-found soundness fix.
- **Certified 2026-12-25:** the s=9 UNSAT claim has a Kissat DRAT proof (2.26 GB) verified by drat-trim (see `research/certified-circuit-bounds/CERTIFIED_RESULTS.md`).
- Bug history: the first version allowed tautologies and reported "5 steps" (unsound); fixed.
- Limits: one tiny formula; "proof length" counts derived clauses (DAG), not tree-like; no weakening. **Nothing here is a lower bound for any infinite family.**

## E. Linear programming and algebraic comparisons (pigeonhole)
- **LP (corrected interpretation).** Code `side_a_lp.py`. The LP uses the **aggregated** constraints Σ_h x_ph ≥ 1 (each pigeon) and Σ_p x_ph ≤ 1 (each hole), 0 ≤ x ≤ 1. Summing all constraints with multiplier 1 gives 0 ≤ −1, an explicit **Farkas certificate** (verified without the solver for n ∈ {2,5,10,40,80}: `check_lp_certificate.py`). HiGHS reports infeasible in ≤ 0.04 s for n up to 80 (reproduced).
  **This is NOT a comparison of two proof systems on the same input.** The aggregated hole constraint is not one of the original pairwise clauses; the LP relaxation of the *clause* formulation is **feasible** (x = ½ everywhere; verified for n ≤ 10). So the experiment shows only that the aggregated encoding is trivially infeasible; it does not show that "LP beats resolution" on the CNF. (Cutting-planes-style derivation of the aggregated constraint from clauses is a known result in the literature, but I did not read the source and the experiment does not test it.)
- **Nullstellensatz degree over GF(2)** (multilinear ring, Boolean axioms built in): PHP n=1,2,3 → 2, 4, 6. Two independent implementations (bitset basis in `side_b_nullstellensatz.py`; full-matrix rank in `check_nullstellensatz.py`) agree; at n=3, d=6 the span is all 2510 monomials. Three points show no law; the degree notion is convention-dependent.
- **Symmetric 4-var functions** (`side_c_symmetric.py`, 50 s): AND/OR/NAND/NOR/parity cost 3; exactly-weight-2 cost 6; majority-like thresholds cost 7 (the maximum). Cross-checked implicitly by the class table (same synthesis code), not by an independent method.

## Other experiments (not rerun in full this round)
- Exp 007 (restriction drops, `restriction_drop.py`): confounded by the cap on 3-var costs (drop ≥ k−4 automatically); treat as inconclusive.
- Exps 005/006/008/009: scaling and encoding cross-checks; seeds 5, 100+n, 9, 77; per-query subprocess timeouts of 45–240 s; timings machine-dependent.

## Modification note
`sat_synth.synth` gained an optional `return_circuit` argument (default `False`) during this audit so circuits can be extracted and simulated; with the default it is behaviourally identical (the reproduction run used the modified file, and all histograms matched).
