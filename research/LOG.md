# Research log

## 2026-12-24 — Infrastructure
- Investigated: environment (M4, macOS 26.2, arm64 brew, Py 3.14 system).
- Set up: uv, elan, kissat 4.0.5, Lean ext, Python 3.12 venv (numpy/scipy/sympy/networkx/matplotlib/PySAT/jupyterlab/pytest).
- Experiment 001 (random 3-SAT, n=60, 40 trials/ratio, CaDiCaL via PySAT): 50% satisfiable near ratio 4.4; median conflicts peaked near threshold. [experiment] Consistent with the known threshold ≈4.27 shifted by finite size. Not a theorem.
- Tests: CDCL, Kissat and brute force agree on 200 random 10-var formulas (n=10 only).
- Proved/disproved: nothing. Uncertain: all of the main question.
