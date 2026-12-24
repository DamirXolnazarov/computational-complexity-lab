# Computational Complexity Lab

Independent research on efficient computation vs. efficient verification (P vs NP), SAT, algorithms, and lower bounds.

**Rules:** experiments are evidence, not proof. Every claim is tagged `[established]`, `[conjecture]`, `[experiment]` or `[unverified]`. No citation is recorded unless verified.

## Layout
- `research/` literature, conjectures, proofs, failed-approaches, open-questions, research-notes (+ `LOG.md`)
- `lean/` Lean 4 + Mathlib project (`CCLab`)
- `python/` `sat/` (CNF tools, solvers), `algorithms/`, `experiments/`
- `data/` experiment outputs · `tests/` pytest · `docs/` foundations, bibliography

## Setup
```
uv sync                                  # Python 3.12 venv
PYTHONPATH=python uv run pytest          # tests (needs kissat: brew install kissat)
PYTHONPATH=python uv run python -m experiments.phase_transition 60   # run from repo root
cd lean && lake build                    # after `lake exe cache get`
```
