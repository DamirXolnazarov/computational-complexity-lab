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
