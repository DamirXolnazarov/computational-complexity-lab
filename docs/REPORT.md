# Full report: what we did, what we found, what P vs NP would need, and our limits
(2026-12-25. Written by Claude for Damirbek Xolnazarov. Honest status: **P vs NP is not solved and we have no new idea about it.**)

## 1. The question, in plain words
P = problems a computer can *solve* quickly. NP = problems where, if someone hands you an answer, a computer can *check* it quickly. Every P problem is in NP. The open question: is every NP problem also in P? I.e. does fast checking always imply fast finding? Formally: is there a polynomial-time algorithm for SAT (or any NP-complete problem)?

## 2. What we built (infrastructure)
- Mac (M4) setup: `uv`, `elan` (Lean 4.37.1) + Mathlib, Kissat 4.0.5, Lean VS Code extension, Python 3.12 environment (numpy, scipy, sympy, networkx, matplotlib, PySAT, jupyter, pytest).
- Repository with research log (`research/LOG.md`), literature map, foundations notes, experiments, tests. **Public:** https://github.com/DamirXolnazarov/computational-complexity-lab

## 3. Computational experiments and what they showed
All are finite-case evidence, never theorems about all inputs.
1. **Random 3-SAT** (n=60): half of formulas satisfiable near clause/variable ratio 4.4 (known threshold ≈ 4.27; finite-size shift). Reproduces a known phenomenon.
2. **Pigeonhole formulas vs a modern SAT solver:** conflicts grew ~7–8× per extra hole (994 at n=6, 37,288 at n=8, 2,657,952 at n=10, 55 s). Consistent with Haken's resolution lower bound (known).
3. **Exact minimum circuit sizes** (all 16 two-input gates allowed): for ≤3 variables by exhaustive search (cost histogram {0:5, 1:33, 2:114, 3:80, 4:24}); for **all 65,536 functions of 4 variables** via SAT-based synthesis over 222 symmetry classes: {0:6, 1:64, 2:456, 3:2474, 4:10624, 5:24184, 6:25008, 7:2720}, maximum cost 7. Not yet compared with a published table.
4. **Bugs we caught (important):** (a) first synthesis encoding confused SAT variable ids with constants and claimed 218 of 256 three-variable functions cost 2 (impossible); (b) first resolution-proof search "found" a 5-step refutation of a pigeonhole formula, which was unsound (tautologies); the true minimum is 10. Both were found by independent validation. Lesson: plausible small numbers from new code are untrustworthy until cross-checked.
5. **Speed-up:** symmetry-breaking encoding validated on all n≤4 classes (222/222) and 24 random n=5 functions; ~5× faster, one extra gate of reach. Growth is still ~20× per gate: exact synthesis for 5+ variables is out of reach with this method.
6. **Gate-elimination-style analysis** (how many gates are lost when one input is fixed): inconclusive at n=4 (confound: tiny functions cap the drop).
7. **Different proof systems on the same formula** (pigeonhole): resolution needs exponential size; linear programming refutes the aggregated form in milliseconds even at n=80 (known; cutting-planes-type reasoning); Nullstellensatz degree over GF(2) = 2, 4, 6 for n=1,2,3 (checked two ways; three points prove no law).
8. **Exact shortest resolution refutation** of PHP(3 pigeons, 2 holes) = **10 steps** (proving "no 9-step proof" took 600 s vs 7 s to find the 10-step one).
9. **Symmetric functions on 4 variables:** parity/AND/OR cost 3; majority-type threshold functions cost 7, the maximum.

## 4. What the literature search found
SUPERSEDED by `docs/LITERATURE_VERIFIED.md` (primary-source audit). Key corrections to what I first wrote from search snippets:
- The 3.1n bound (Li–Yang, ECCC TR21-023) is for **affine dispersers, which are computable in P**, not for an NP function; the same abstract says it is unknown whether any NP function requires circuits of size 10n. A "3.5n (MS26)" claim is **unverified; do not cite**.
- Williams (manuscript read): NTIME[2^n] has no non-uniform polynomial-size ACC circuits (Thm 1.1); Thm 1.3 is the SAT-algorithm-to-lower-bound metatheorem. The Murray–Williams NQP claim is **unverified**.
- Haken (1985) and Mulmuley–Sohoni GCT I were **not** obtained; statements about them are secondary.
- Barriers verified in the papers: BGS oracles (scan), Razborov–Rudich Theorem 4.1 (conditional on pseudorandom generators), Aaronson–Wigderson (algebrization barrier applies to proving P ≠ NP **and** P = NP), BIP Theorem 1.4 (occurrence obstructions fail; multiplicity obstructions not ruled out).

## 5. What we proved formally (Lean 4 + Mathlib; kernel-checked; no `sorry`; axioms propext, Classical.choice, Quot.sound only)
Model: bit-stack TM2 machines (Mathlib's Turing.TM2 semantics, stacks of Bool), polynomial time bounds in ℕ[X].
- SAT verifier correctness; verifier cost ≤ formula size; satisfiable ⇔ exists a finite certificate of length maxVar+1.
- **SAT search-to-decision:** a correct satisfiability decider yields a satisfying assignment with one call per variable.
- Definitions of P, NP, P=NP (not asserted).
- **Composition of Turing machines** with exact step count t₁ + 2|y| + 2 + t₂ (≈550 lines).
- A decoder machine for the input/witness pairing, correct on every input in ≤ 3n+3 steps.
- **P ⊆ NP** at the machine level.
- Output length ≤ input length + C·time; polynomial-time functions compose; Karp reductions compose; P is closed under Karp reductions.
- **Standard theorem:** for an NP-complete language L, L ∈ P ⇔ P = NP.
- SAT bit encoding, scanner `chk`, and **encBits φ ∈ SATB ⇔ Satisfiable φ**; SAT in verifier form.
- Generic loop lemmas (move / clear a stack) reusable for new machines.
- *In progress:* the SAT verifier machine `vM` is defined and compiles (6 stacks, 19 labels); its correctness/time proofs are NOT done. So **SAT ∈ NP at machine level is not yet proved.**
All of this is known mathematics. Its value is a verified foundation, not a discovery.

## 6. What would be needed to settle P vs NP
**To prove P ≠ NP** one needs a superpolynomial lower bound for an NP problem (e.g. SAT needs superpolynomial-size circuits, or time). Today's best proven bound for an explicit function in general circuits is ~3.1n, for affine dispersers (computable in P); no such bound is known for an NP function (per the Li–Yang abstract). That means closing a gap between linear and superpolynomial, with a technique that avoids three proven barriers:
1. **Relativization** (Baker–Gill–Solovay): there are oracles A, B with P^A = NP^A and P^B ≠ NP^B (verified in the scanned original), so relativizing proofs cannot decide it.
2. **Natural proofs** (Razborov–Rudich): "constructive, large" circuit-lower-bound arguments are blocked if strong pseudorandom generators exist.
3. **Algebrization** (Aaronson–Wigderson): kills arithmetization-style extensions of (1).
Known non-relativizing, non-natural techniques (e.g. Williams' method, interactive-proof arithmetization, GCT) have not reached P vs NP. A proof would need a genuinely new idea, e.g. new lower-bound technique beyond gate elimination, or a breakthrough in proof complexity (superpolynomial Frege lower bounds would be a major step, still not NP≠coNP by themselves for Extended Frege), or hardness-magnification-type routes.
**To prove P = NP** one needs a polynomial-time algorithm for SAT. Decades of attempts and SAT-solver behaviour on structured instances give no hint of one, and much of cryptography presumes hardness, but that is evidence, not proof.
**Other logical possibility:** the statement might be unprovable in standard axioms. I'm not aware of any proof of this and have not verified partial results; treat as an open meta-question.

## 7. Our limits
- **Mathematical:** the barriers above; our experiments only touch n≤4 (n=5 is already out of reach: ~20× per extra gate); finite data cannot show asymptotic behaviour.
- **Method:** the formal foundation does not move toward the answer; the remaining formal milestones (SAT ∈ NP, Cook–Levin) are engineering of known results.
- **AI/tooling:** I (Claude) can formalize known results and run experiments, but I am not reliably able to invent a new lower-bound technique; my literature notes are from search summaries and need checking against primary sources; I made errors that independent checks caught.
- **Time/size:** SAT ∈ NP needs ~800–1500 more lines of Lean; Cook–Levin for general machines is a research-scale formalization.
- **Probability:** I think the chance this project resolves P vs NP is negligible. Realistic outcomes: a clean verified foundation, and learning.

## 8. If the goal is real research on the question
Read, in this order: Sipser (intro), Arora–Barak *Computational Complexity: A Modern Approach*, Aaronson's survey "P =? NP". Then pick one **narrow** open problem (small circuit models, proof complexity lower bounds, meta-complexity such as MCSP, hardness magnification), reproduce a recent lower-bound proof in Lean or code, and talk to researchers in the area. Verify every citation from primary sources.
