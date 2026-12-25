# Research readiness assessment (Task 5)
Date: 2026-12-25. Author: Claude, for Damirbek Xolnazarov. Based on the audits in this directory
(`THEOREM_AUDIT.md`, `EXPERIMENTS_AUDIT.md`, `LITERATURE_VERIFIED.md`, `SAT_NP_DEPENDENCY_MAP.md`).
**No speculative attack on P vs NP was attempted in this phase.**

## 1. What is mathematically established (machine-checked, Lean 4.37.1 + Mathlib, 46 theorems/defs audited, 0 `sorryAx`)
All in the *bit-stack TM2 model* (Mathlib's `Turing.TM2` semantics, stacks of `Bool`, polynomial bounds in ℕ[X]).
- SAT verifier correctness; verifier cost ≤ formula size (RAM-style); finite-certificate form; **search-to-decision**.
- **Composition of Turing machines** with an exact step count; a decoder machine; generic move/clear stack-loop lemmas.
- **P ⊆ NP**; output length ≤ input + C·time; polynomial-time functions compose; **Karp reductions compose and P is closed under them**; for an NP-complete L, `L ∈ P ⇔ P = NP`.
- A bit encoding of CNF formulas, a scanner `chk`, and `encBits φ ∈ SATB ⇔ Satisfiable φ`.
- **SAT ∈ NP at machine level**: `SATB_in_NPB : InNPB SATB` via a 6-stack, 19-label machine (≤ 2n²+14n+12 steps).
- Non-vacuity: `InPB_empty` (a concrete machine witnesses the definition is satisfiable).
Status of all of the above: **standard mathematics; no new result.**

## 2. What is experimentally observed (finite, reproducible; see `EXPERIMENTS_AUDIT.md`)
- Random 3-SAT n=60 transition near ratio 4.4 (known threshold ≈ 4.27).
- CDCL on pigeonhole PHP(n+1,n): conflicts 7 … 2,657,952 for n=3…10 (a *solver observation*, not a proof-size bound).
- Exact minimum circuit sizes (full binary basis) for **all 65,536 functions of 4 variables** (max 7); exhaustive-vs-SAT agreement for n ≤ 3; 300 random n=4 circuits extracted and simulated, 0 failures; class reduction confirmed.
- Exact shortest resolution refutation of PHP(3,2) = **10 steps** (encoding cross-checked against exhaustive search on 49 smaller cases).
- Nullstellensatz degree over GF(2) of PHP: 2, 4, 6 for n=1,2,3 (two independent computations).
- UNSAT-time growth ≈ 20× per extra gate for n=5 circuit synthesis (single encoding/solver).
Everything reproduced exactly on a clean rerun (Apple M4, Python 3.12.16, PySAT 1.9.dev27, Kissat 4.0.5).

## 3. What remains incomplete
- **No language is proved NP-hard**; Cook–Levin not attempted, so `NPCompleteB` has no example.
- `SATB` accepts a few malformed strings (dangling unary ticks before a clause end); correct on well-formed encodings only. Fixable (change `chk`, re-prove two lemmas) but not done.
- Model-equivalence: bit-stack TM2 ≠ proven equivalent to multitape/arbitrary-alphabet machines; `InPB/InNPB` faithfulness to the textbook classes is by inspection. `Classes.lean` defines `InP/InNP/PeqNP` in a *different* model and proves nothing about them.
- Literature: **Haken (1985) and Mulmuley–Sohoni GCT I not read**; Murray–Williams NQP ⊄ ACC⁰, Cook–Reckhow, the "3.5n (MS26)" claim unverified; journal pagination for AW, RR, Williams, BIP not verified.
- Circuit/proof-complexity data: **UPDATE 2026-12-25: n=4 circuit lower bounds are now DRAT-certified (218/218 classes) and match the published table (secondary source)**; still uncertified: the CNF-to-claim encoding link, and (certified since: the PHP(3,2) 9-step lower bound now has a drat-trim-verified DRAT proof).
- Exp 007 (restriction drops) is confounded and inconclusive.

## 4. What was incorrect or overstated (and corrected in the repo)
- 3.1n circuit bound: it is for **affine dispersers (computable in P)**, not an NP function; for NP functions not even a 10n bound is known (Li–Yang abstract).
- "LP refutes pigeonhole in milliseconds while resolution is exponential": **different encodings** (aggregated constraints vs clauses); the LP relaxation of the clause form is feasible. No proof-system separation shown.
- Solver conflict counts presented as consistent with Haken's theorem: they are observations only; Haken's paper itself is unread.
- First resolution-proof search (claimed 5 steps) and first circuit encoding (218 impossible cost-2 functions) were **unsound**; found by independent validation, fixed.
- `steps_linear` is vacuous (flagged). "A genuinely new idea is required" was too strong; what is supported: *no known technique suffices*, and several proof techniques are proven insufficient (relativization; natural proofs conditional on pseudorandom generators; algebrization, which applies to both P ≠ NP and P = NP per Aaronson–Wigderson).
- Early "frontier map" text contained search-snippet claims; superseded.

## 5. What is genuinely interesting (stated modestly)
- **Process results:** the bugs above show how plausible-looking small exact numbers can be wrong; the repo documents independent checkers (extract-and-simulate circuits, exhaustive BFS vs SAT resolution encoding, Farkas certificate).
- **A complete, gap-free Lean development from definitions to SAT ∈ NP in Mathlib's own Turing-machine model**, including a reusable generic loop-lemma technique. *Novelty unchecked*: prior art exists for Cook–Levin (Coq: Gäher–Kunze; Isabelle: Balbach) per search results I have **not** read; a Lean TM-level development may or may not already exist (e.g. "Complexitylib" and 2026 Lean circuit-lower-bound papers appear in search results; contents unverified).
- A modest exact dataset (4-variable circuit sizes; a minimal resolution proof) that is useful as a regression test, not as a result.
Nothing here is, by itself, a research contribution at the level of a publishable theorem.

## 6. Infrastructure that can now be considered finished
- Lean 4 + Mathlib toolchain; `lake build Theorems` builds all 14 files (~2,460 lines); `lake exe cache get` documented.
- Python 3.12 env with SAT/LP tooling; reproducible experiment scripts (`scripts/audit_run.sh`, ~15 min) with logged environment, seeds and independent checkers.
- Public repository with README, theorem/experiment/literature audits, design docs.
**Not finished:** Cook–Levin; DRAT/LRAT proof checking; published-table comparison.

## Verdict
**Ready to start Phase II (research mapping) on a *narrow* question; not ready to "attack" P vs NP.** The infrastructure is reliable enough to carry a focused project without inheriting hidden errors, provided every new claim is passed through the same audit loop (Lean statement printed, axioms checked, independent checker, literature check before any novelty claim).

## Candidate "Track B" questions (must pass a literature check before any novelty claim)
| Option | Description | Prior art (from unread search snippets) | Fit |
|---|---|---|---|
| B1 | Lean formalization of **Shannon's counting lower bound** | **ALREADY DONE in Lean**: CSLib (`leanprover/cslib`) proves it for any arity-≤2 basis plus the sharp 2^n/n via Lupanov; Complexitylib extends it (read, see `research/shannon-counting/SHANNON_COUNTING_RESEARCH.md`) | **redundant as a formalization**; only an instantiation bridge to our exact model would be new (small) |
| B2 | Formalize a **resolution lower bound** (PHP) in Lean | unknown | medium–large; ties to our proof-complexity data |
| B3 | **Cook–Levin** in our TM2 model | Coq and Isabelle exist; Lean unclear | very large; defensible only as a formalization project |
| B4 | **Compare our n ≤ 4 circuit tables with published ones** and extend with certified (DRAT/LRAT) lower bounds | tables likely known (unverified) | small; gives verified lower bounds to our current numbers |
Suggested order (revised after the B1 prior-work audit): B4 (turns our weakest audit item into a checked one), then the small-n counting-vs-exact comparison with certified numbers. B3 (Cook–Levin) is also reportedly already in Lean (Complexitylib; unread).
