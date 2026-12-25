# Computational Complexity Lab: a formal foundation for P vs NP

**This project does not solve P vs NP and makes no claim about whether P = NP.**
It is a machine-checked formal foundation (Lean 4 + Mathlib) for the vocabulary around the question,
plus some small exact computations. Everything proved here is a known, textbook-level result.

> Authorship note: this work was done by Damirbek Xolnazarov in collaboration with Claude (an AI
> assistant by Anthropic), which wrote most of the Lean code and experiments under human direction.
> All Lean proofs are checked by the Lean kernel; the experiments are reproducible scripts.

## What is formalized (Lean, no `sorry`, axioms: `propext`, `Classical.choice`, `Quot.sound` only)

All in `lean/Theorems/`. Model: **bit-stack TM2 machines** (Mathlib's `Turing.TM2` semantics
restricted to machines whose stacks hold `Bool`), with polynomial time bounds in `ℕ[X]`.

| File | Main results |
|---|---|
| `SatVerifier`, `SatVerifier2` | CNF verifier is correct; instrumented evaluator inspects ≤ `size φ` literals; satisfiable ⇔ ∃ finite certificate of length `maxVar φ + 1` |
| `SearchToDecision` | SAT search-to-decision: a correct satisfiability decider yields a satisfying assignment with one call per variable |
| `Classes` | Definitions of `InP`, `InNP`, `PeqNP` over Mathlib's `TM2ComputableInPolyTime`; the pairing `pairEnc` is injective |
| `TMSeq` | Sequential composition of TM2 machines with an **exact step count**: `t₁ + (2·\|y\| + 2) + t₂` |
| `PairDecoder` | A machine that decodes `pairEnc x w` to `x` in ≤ `3n+3` steps on every input |
| `PsubNP` | **P ⊆ NP** at machine level (`PsubNP_B`) |
| `OutputBound` | A machine's output length ≤ input length + C·(running time) |
| `SatEnc` | Bit encoding of CNF formulas; scanner `chk`; **`encBits φ ∈ SATB ↔ Satisfiable φ`**; SAT in verifier form (`SATB_iff_chkPair`) |
| `LoopLemmas`, `SatMachine`, `SatInNP` | Generic stack-loop lemmas; a 6-stack verifier machine for SAT proved correct with a polynomial step bound; **`SATB_in_NPB : InNPB SATB`** (SAT ∈ NP in our model; `SATB` also accepts some malformed strings, see `docs/SAT_NP_DEPENDENCY_MAP.md`) |
| `Karp` | Polynomial-time functions compose; Karp reductions compose; P is closed under Karp reductions; **an NP-complete language is in P ⇔ P = NP** |

Also: `lean/Experiments/ConstMachine.lean` (a first verified machine).

## What is NOT done
- **P vs NP itself.** Nothing here bears on whether NP ⊆ P.
- **SAT ∈ NP is proved** (`SATB_in_NPB`), but **no language is proved NP-hard or NP-complete**:
  Cook–Levin is not attempted, so `NPCompleteB` is still empty of examples.
- The model (bit-stack machines) is a standard but not the only convention. Equivalence with
  arbitrary-alphabet or multitape machines is not proved. `InPB`/`InNPB` are our own definitions;
  their faithfulness to the textbook classes is by inspection.

## Computational experiments (Python, `python/`, results in `data/`, log in `research/LOG.md`)
Exact minimum circuit sizes (full binary basis) of all Boolean functions on ≤ 4 variables via SAT
synthesis (validated against exhaustive search for n ≤ 3 and a symmetry-reduced class search for n = 4;
**not** yet compared with a published table); exact shortest resolution refutation of the pigeonhole
formula PHP(3 pigeons, 2 holes) = 10 steps; Nullstellensatz degrees of small pigeonhole formulas; random
3-SAT phase transition; LP refutation of aggregated pigeonhole. Finite experiments are evidence about
small cases only, never theorems about all inputs. Several bugs found and fixed along the way are
documented in the log.

## Build
```
# Lean (needs elan; first run downloads Mathlib cache, several GB)
cd lean && lake exe cache get && lake build Theorems

# Python
uv sync && PYTHONPATH=python uv run pytest
```
Kissat is optional (`brew install kissat`) and only used in one test.

## Layout
`lean/` formal proofs · `python/` experiments · `data/` outputs · `research/` log, literature map,
conjectures, failed approaches · `docs/` foundations notes and design docs · `tests/`

## Related work (prior art — please read)
This repository is an **independent learning and verification project**, not a claim of new formalizations. Lean 4 libraries
that already cover much of the same ground, found by search and (for the first two) read at the source level on 2026-12-25:
**CSLib** (`leanprover/cslib`, Apache-2.0): Boolean circuit complexity incl. Shannon's counting bound for any arity-≤2 basis and a
matching Lupanov upper bound; **Complexitylib** (`SamuelSchlesinger/complexitylib`, continuing at `cslib-community/complexitylib`):
machine models, complexity classes, and (claimed, unread) the Cook–Levin theorem and a time-hierarchy theorem. Cook–Levin has also
been mechanized in Coq (Gäher–Kunze) and Isabelle (Balbach), per search results I have not read. Our own contributions are the
specific bit-stack TM2 development, the audits, and the experiments; none of them should be presented as new mathematics. See
`research/shannon-counting/SHANNON_COUNTING_RESEARCH.md`.

## Audit documents (2026-12-25)
`docs/THEOREM_AUDIT.md` (every Lean theorem, axioms, caveats) · `docs/EXPERIMENTS_AUDIT.md` (reproduction + independent checkers) · `docs/LITERATURE_VERIFIED.md` (what was read in primary sources, what was not) · `docs/READINESS_ASSESSMENT.md` (verdict and next steps) · `docs/SAT_NP_DEPENDENCY_MAP.md` · `docs/REPORT.md` (older, partly superseded).

## License and citation
Released under the **MIT License** (see `LICENSE`). To cite, see `CITATION.cff` (GitHub's "Cite this repository" button reads it). This is an independent learning and verification project, not peer-reviewed research; most code and proofs were written by an AI assistant (Claude, Anthropic) under the author's direction.

## Honesty policy
Claims are tagged by how they were checked (machine-checked / exact computation / replication of a
known result / from memory and unverified). Citations in the literature notes come from search
summaries and have not been checked against primary sources.
