# Research log

## 2026-12-24 — Infrastructure
- Investigated: environment (M4, macOS 26.2, arm64 brew, Py 3.14 system).
- Set up: uv, elan, kissat 4.0.5, Lean ext, Python 3.12 venv (numpy/scipy/sympy/networkx/matplotlib/PySAT/jupyterlab/pytest).
- Experiment 001 (random 3-SAT, n=60, 40 trials/ratio, CaDiCaL via PySAT): 50% satisfiable near ratio 4.4; median conflicts peaked near threshold. [experiment] Consistent with the known threshold ≈4.27 shifted by finite size. Not a theorem.
- Tests: CDCL, Kissat and brute force agree on 200 random 10-var formulas (n=10 only).
- Proved/disproved: nothing. Uncertain: all of the main question.

## 2026-12-24 — Experiment 002: pigeonhole (PHP n+1 → n)
- [experiment] CaDiCaL conflicts: n=6: 994, n=8: 37,288, n=10: 2,657,952 (55 s). Growth ≈ 7–8× per hole.
- [established, from memory, verify] Haken 1985: exponential lower bound for resolution refutations of PHP. CDCL solvers are resolution-based, so this growth is expected. Our run replicates, it does not discover.
- Key caveat [established, from memory, verify]: PHP has polynomial-size proofs in stronger systems (e.g. Extended Frege; Cook–Reckhow). So this shows a limit of *resolution*, not a lower bound for NP or for all algorithms. Using it as evidence for P≠NP would be a category error.
- Finite range (n≤10) cannot distinguish exponential from high-degree polynomial; only Haken's theorem gives the asymptotics.
- Uncertain: nothing new about P vs NP.

## Research plan (next)
1. Literature map: proof-complexity hierarchy (Resolution < Cutting Planes < Frege < Extended Frege) and the Cook–Reckhow theorem (NP = coNP iff a poly-bounded propositional proof system exists). Verify statements from primary sources before citing.
2. Lean: formalize "SAT ∈ NP" verifier (certificate check is polynomial) once toolchain finishes.
3. Small-case circuit complexity (notebook subproblem 5) as a tractable independent investigation.

## 2026-12-24 — Experiment 003: exact minimum circuit size, n ≤ 3, basis B2
- Method: exhaustive BFS over circuit states (python/algorithms/min_circuit.py). Constants and the n inputs cost 0. Gates: any of 16 two-input ops on two distinct earlier nodes. [experiment, but exhaustive => exact within this model]
- n=2: 4 functions cost 0, 12 cost 1.
- n=3 histogram (256 functions): cost 0:5, 1:33, 2:114, 3:80, 4:24. Max cost = 4. Total checks to 256 ✓.
- Model caveat: I did not allow a gate to use the same node twice, and constants are free; both are conventions that affect small counts. Compare against published tables (Knuth, TAOCP 7.1.2) before quoting numbers — not yet verified.
- Limit: BFS state explosion at n=4 (570k states at n=3, size 4). Next: SAT encoding of "∃ circuit of size s computing f" and use symmetry (NPN classes) to reach n=4, 5.
- Relevance: tiny exact values are proven by exhaustion, but say nothing asymptotic. Best known explicit lower bounds on general circuit size are only linear (~3.1n for B2, from memory, verify); that gap is exactly where the field is stuck.

## 2026-12-24 — Lean + Mathlib working; first formalization
- Lean 4.37.1, Mathlib cache fetched, `import Mathlib` checks in ~90 s cold (lean/Basic/Smoke.lean).
- Proved in Lean (lean/Theorems/SatVerifier.lean): `verify_iff` (boolean verifier ⇔ declarative CNF semantics) and `satisfiable_iff_exists_accepting`. [proved, machine-checked; routine]
- Not proved, honestly flagged in file: (1) `steps_linear` is vacuous (steps defined = size); (2) certificate is an infinite assignment, not poly-length; (3) no Turing-machine model, so this is NOT yet "SAT ∈ NP". Mathlib's complexity-class infrastructure is thin; a cost model must be chosen and defended.
