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

## 2026-12-24 — Experiment 004: SAT-based exact synthesis, n=4 (all 65,536 functions)
- Tool: python/algorithms/sat_synth.py (Knuth-style normal-chain encoding, CaDiCaL) + npn_n4.py (222 NPN-style classes: input perm, input negation, output negation).
- **Bug caught by validation:** first version treated SAT variable ids and constants both as Python ints, so gate variables were read as constants; it reported 218 of 256 3-var functions at cost 2 (impossible). Fixed by tagging constants. Lesson: never trust a new encoding without a cross-check against an independent method.
- Validation [experiment, exhaustive]: SAT encoding reproduces BFS histogram for n=3 exactly: {0:5,1:33,2:114,3:80,4:24}.
- Result n=4 [experiment; each value is a SAT/UNSAT proof, valid if encoding is correct]: cost histogram {0:6, 1:64, 2:456, 3:2474, 4:10624, 5:24184, 6:25008, 7:2720}; total 65536; 222 classes; max cost 7.
- Not yet verified: comparison with published tables (Knuth TAOCP 7.1.2 — recalled max 7 for n=4, 222 classes; unverified citation). Edge convention: constants and inputs free, negation of an input costs 1 gate when the function is a bare negated input.
- Uncertain/next: n=5 (616,126 classes; hard instances likely far slower — measure UNSAT time vs r to see the scaling of *proving* optimality). Nothing asymptotic follows from any of this.

## 2026-12-24 — Experiment 005: UNSAT proof time vs gate count, one random 5-var function (f=0x9f767c44)
- [experiment, single function, n=1 sample] r=4: 0.05s, r=5: 0.47s, r=6: 10.1s, r=7: >250s (killed; not completed). Growth ≈ 10–20× per extra gate.
- Harness flaw: SIGALRM cannot interrupt the C solver, so per-call limits did not work. Fix: run solver in a subprocess or use a solver with a conflict budget (e.g. Glucose via PySAT solve_limited).
- Interpretation: proving a *specific small* lower bound is expensive for CDCL on this encoding; says nothing about asymptotics or about all algorithms. Single sample: no statistical claim.
- Honest status note (asked "when can we solve it"): no timeline; P vs NP open; our results so far replicate known phenomena.

## 2026-12-24 — Literature survey (web search, summaries only)
Sources consulted (search results; not read in full): ECCC 2021/023 (Li–Yang 3.1n) https://eccc.weizmann.ac.il/report/2021/023/ ; Williams ACC lower bounds https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf ; GCT no-go arXiv 1611.00827, 1901.04576 ; proof-complexity surveys https://www.doc.ic.ac.uk/~itzamere/siglog.pdf , https://www.cs.mcgill.ca/~robere/files/ProofOpenProblems.pdf , https://export.arxiv.org/pdf/2504.04416 .
Findings in research/literature/frontier-map-2026-12-24.md. Conclusion: no approach is close; best general circuit bound is linear. A "3.5n" preprint claim is unverified.

## 2026-12-24 — Experiment 006: UNSAT proof time vs gate bound r (subprocess harness, 60 s cap)
- 12 random n=4 and 12 random n=5 functions. [experiment]
- Median UNSAT time (seconds), n=5: r=3: 0.10, r=4: 0.10, r=5: 0.48, r=6: 10.1 (max 11.0, all 12 functions); r=7: **all 12 timed out (>60 s)**.
- n=4: r=5: 0.36, r=6: 8.9 (only 1 sample reached r=6; others found a circuit first).
- Observations: (a) every random n=5 function needed ≥7 gates; (b) time depends almost entirely on r, not on which function (max/median ≈ 1.1 at r=6) — so the cost tracks the size of the search space of circuits, not any property of f; (c) ≈ 20× per extra gate at r=5→6.
- Interpretation: refuting "f has an r-gate circuit" costs time growing steeply with r under this encoding. This is a property of one solver+encoding on ~12 functions, NOT evidence of an inherent barrier. Better encodings (symmetry breaking, Kojevnikov–Kulikov–Yaroslavtsev style) and DAG-aware pruning would shift it. Single-encoding timings cannot support a hardness claim.

## 2026-12-24 — Experiment 007: gate-elimination-style restriction drops, all 65,536 four-variable functions
- Question: for f of cost k, max over the 8 restrictions (x_i=b) of k − cost(f|x_i=b) (3-var costs from exhaustive table). [experiment, exhaustive over n=4]
- Sanity check passed: 0 functions of cost ≥2 lack a restriction dropping ≥1 gate (as expected: a min circuit loses ≥1 gate when a used input is fixed).
- Best-drop distribution: cost 2: {1:56, 2:400}; cost 3: {1:26, 2:616, 3:1832}; cost 4: {2:128, 3:6600, 4:3896}; cost 5: {2:120,3:4224,4:17920,5:1920}; cost 6: {2:16,3:224,4:17344,5:7232,6:192}; cost 7: {4:608, 5:2112}. Examples with best drop <2: cost 2 f=0x3c0f, cost 3 f=0x4182.
- **Confound:** every 3-var function costs ≤4, so best drop ≥ k−4 automatically; rows for k≥5 are largely this artifact. Only k=2,3 (and the exact k=4 minimum of 2) carry independent information. Observed "best drop ≥2 for all k≥4" is therefore weak evidence.
- Not claimed: nothing here says gate elimination can eliminate ≥2 gates in general; at n=4 the table is too small and capped. A meaningful version needs n=5 → n=4 restrictions (costs for n=5 not available) or a *fixed-structure* argument. Proving lower bounds beyond ~3.1n by this route is the known hard frontier (Li–Yang), not something this table touches.

## 2026-12-25 — Lean: SAT verifier gaps closed (lean/Theorems/SatVerifier2.lean)
- Proved (machine-checked, Lean 4.37.1 + Mathlib): instrumented short-circuit evaluator `evalCNF` returns the same answer as `verify` (`evalCNF_fst`), and inspects ≤ `size φ` literals (`evalCNF_snd_le`) — a real cost bound, replacing the earlier vacuous one.
- Proved: `satisfiable_iff_finite_cert`: φ satisfiable ⇔ ∃ Boolean list w of length maxVar φ + 1 accepted by the verifier. Replaces the infinite-assignment certificate.
- Still NOT proved: SAT ∈ NP in the TM sense. Remaining gaps: (1) cost is a RAM-style literal count, not Turing-machine steps; (2) length is maxVar+1, which is poly in |φ| only after renaming variables below |φ| (not formalized); (3) no definition of class NP/P in Lean here. These are routine and tedious, not deep.
- Registered `Theorems` lean_lib in lakefile.toml so modules import each other.

## 2026-12-25 — Lean: precise statement of P, NP, P=NP (lean/Theorems/Classes.lean)
- Mathlib check: it has `TM2ComputableInPolyTime` (Turing.TM2 + polynomial step bound) but ONLY an identity machine, no composition closure, no P/NP definitions. A Turing-machine proof of SAT ∈ NP therefore needs hand-built TM2 programs: large engineering, not attempted yet.
- Defined (compiles): `InP`, `InNP` (verifier form with polynomially bounded witness over `pairEnc` pairing), `PeqNP`, `PsubNP`. These STATE the question; we assert nothing about whether `PeqNP` holds.
- Proved: `pairEnc_inj` (input/witness recoverable). [machine-checked, routine]
- Choices to defend: language = set of bit strings; decision = TM2 outputs one bit; classical decidability for the indicator; witness length bounded by a polynomial in ℕ[X]. Standard but not the only convention.
- Open gaps: P ⊆ NP proof (needs a TM2 that ignores the witness); SAT ∈ NP at TM level; Karp reductions and NP-completeness definitions.

## 2026-12-25 — Experiment 008: symmetry-broken exact-synthesis encoding
- Added (sat_synth.py, `sym=True`): forbid constant-0 and projection gate types; co-lexicographic ordering of consecutive gates' fan-in pairs; every non-output gate must be used later. All three are standard in the exact-synthesis literature [from memory; not verified against Knuth/Kojevnikov et al.].
- Validation [experiment, exhaustive]: n=2, n=3 histograms identical to BFS; all 222 n=4 class representatives match the earlier table (0 mismatches). So the pruning did not remove any optimum at n ≤ 4.
- Speed, f=0x9f767c44 (n=5), UNSAT time: r=6: 10.1 s → 2.2 s; r=7: previously >250 s → 55.3 s; r=8: >240 s (timeout, in both). Gain ≈ one extra gate of reach; growth is still ≈20–25× per gate.
- Caveat: validated only through n=4. At n=5 the encoding is trusted by analogy; the co-lex rule is the riskiest piece. A random n=5 cross-check against the plain encoding at r ≤ 6 is still to do.
- Still: single function timings, one solver. No claim about inherent hardness.

## 2026-12-25 — Experiment 009: n=5 cross-check of the symmetry-broken encoding
- 009 (r-by-r agreement, 57 comparisons): 3 apparent mismatches, all explained: plain encoding allows degenerate circuits (projection gates for bare inputs; padded unused gates), sym forbids both. So sym answers "exists a circuit with exactly r useful gates"; monotonicity in r is lost, the MINIMUM is unaffected. 
- 009b (the decisive test: minimum cost found, 24 random n=5 functions built from known 3–6-gate circuits): plain and sym agree on all 24; sym never failed to find a circuit when one of size ≤ k existed. [experiment]
- Limits: 24 functions, true cost ≤ 6, so UNSAT proofs only up to r ≤ 5 were exercised at n=5; the co-lex and use-all-gates rules are not proved correct here. Combined with the 222/222 match at n=4 this is good evidence, not a proof. Trust the encoding for lower bounds only after checking a few more hard (cost ≥ 7) n=5 cases with the plain encoding, which is slow.

## 2026-12-25 — "Different sides" round: experiments 010–012
**010 (proof-system side).** PHP(n+1→n) in the *aggregated* form (Σ_h x_ph ≥ 1; Σ_p x_ph ≤ 1) is LP-infeasible; HiGHS certifies it in 0.001–0.04 s for n = 5…80 [experiment]. Contrast: CDCL on pairwise clauses took 55 s at n=10 (Exp 002). Caveats: the *pairwise* clause LP relaxation is feasible (x=1/2), so the speedup comes from the aggregated cardinality constraints, i.e. a stronger input representation/proof system (consistent with known polynomial-size cutting-planes proofs of PHP, Cook–Coullard–Turán, from memory/unverified). Not a new result; it shows resolution's weakness is representation-specific, not problem-specific.
**011 (algebraic side).** Exact Nullstellensatz degree over GF(2), multilinear ring (x²=x, Boolean axioms built in), of PHP(n+1→n): n=1: 2, n=2: 4, n=3: 6 [experiment, exact]. Verified by two independent implementations (bitset basis vs full-matrix rank comparison; at n=3, d=6 the rank equals all 2510 monomials). Pattern 2n on 3 points is **not** evidence of a law: n=4 would need d=8 over 20 variables (≈263k monomials). Convention-dependent: degree notions differ across papers (field, Boolean axioms, how the pigeon clause is written). Literature has linear-degree lower bounds for PHP in Nullstellensatz/polynomial-calculus-type systems [from memory, verify].
**012 (circuit side).** Exact costs of all 32 symmetric 4-var functions: AND/OR/NAND/NOR/parity/xnor-parity all cost 3 (=n−1); exact-weight-2 costs 6; the threshold-type "weight ≥ 2/≥3 variants" (e.g. 0xfee8, 0xe880) cost 7 = the maximum over *all* 4-var functions. [experiment, exhaustive]. Observation: majority-like functions are among the hardest 4-var functions. Not a general claim; asymptotically majority has linear-size circuits (from memory).
**Synthesis across the three:** the three proof systems/models disagree sharply on the same combinatorial object (PHP): resolution exponential, LP/cutting planes polynomial, algebraic degree growing (≥ linearly) but its size consequences unknown here. This is the well-known landscape, reproduced; nothing new about P vs NP.

## 2026-12-25 — Experiment 013: exact minimum resolution refutation length via SAT (python/algorithms/min_resolution.py)
- Encoding: s derived clauses, each the resolvent of two earlier clauses on a pivot var; last clause empty; DAG mode (reuse allowed). Independent replay checker `check_proof` verifies every SAT answer with plain Python sets.
- Validation [exact, hand-checkable]: [(x),(¬x∨y),(¬y)] → 2; all four 2-var clauses → 3; PHP n=1 (2 pigeons, 1 hole) → 2.
- **Bug caught:** first version allowed tautological derived clauses and excluded pivot literals from the resolvent; that is unsound (resolving a tautology drops a literal that should stay). It reported "5 steps" for PHP n=2. After forbidding tautologies (WLOG for refutations) that size is UNSAT. Lesson: 2nd time a plausible-looking small number was wrong; always replay proofs independently.
- PHP n=2 (3 pigeons, 2 holes), UNSAT proofs [valid lower bounds if the encoding is not over-constrained]: no refutation with ≤ 8 derived clauses; times 0.3 s (s=6), 4.5 s (s=7), 27 s (s=8): ≈ 6× per step. Search continues in background (data/minres_php2.log); exact optimum pending. Note the irony: proving a *lower bound on proof length* by SAT itself becomes hard — the same verification-vs-search flavour as the main question, at toy scale.
- Not claimed: nothing asymptotic. Exact minimum proof sizes for PHP n ≥ 3 are out of reach with this encoding.

## 2026-12-25 — PROVED (Lean): SAT search-to-decision (lean/Theorems/SearchToDecision.lean)
- `sat_subst_iff`: Sat(φ[x:=b]) a ⇔ Sat φ (a with x↦b). `sat_exists_bit`: satisfiable φ ⇒ some bit keeps it satisfiable.
- `search_correct`: for any oracle D with D ψ = true ⇔ Satisfiable ψ, if φ is satisfiable and `vs` covers its variables, then `assignOf (search D vs φ)` satisfies φ. `search_length`: exactly |vs| oracle calls. 
- Axioms: propext, Classical.choice, Quot.sound only; no sorry. [machine-checked]
- Status of novelty: this is the standard self-reducibility argument (textbook), formalized by us. NOT a new result. Value: first complete, gap-free Lean theorem about the P/NP landscape in the lab; reusable.
- Not formalized: that running `search` costs polynomial time given a polynomial-time D (needs a cost model for the surrounding computation; `subst` is linear in formula size by inspection, not yet proved).

## 2026-12-25 — Experiment 013 result: PHP(3 pigeons, 2 holes) minimum DAG-resolution refutation = 10 derived clauses
- s=9: UNSAT (599.8 s); s=10: SAT (6.9 s); the s=10 proof passed the independent replay checker (`check_proof`). [exact, within the stated model: no weakening, no tautologies, DAG reuse allowed, pivot-resolution on one variable per step]
- Time to *prove* "no 9-step proof" ≈ 600 s vs 7 s to *find* the 10-step proof: a concrete instance of finding ≪ certifying-nonexistence cost in this encoding (UNSAT growth ≈ 6× → 22× per step, 4.5 → 27 → 600 s). Single instance; encoding-dependent; says nothing about P vs NP.
- Lower bound validity rests on the encoding not being over-constrained (tautology exclusion is WLOG; I have not independently re-derived this).
- Not yet done: PHP n=3 (min length unknown, far beyond this encoding), tree-like mode, comparison with Haken-type bounds.

## 2026-12-25 — Probe: verifying one non-identity TM2 machine (lean/Experiments/ConstMachine.lean)
- Built `constFalse` (clears input stack, outputs [false]) and proved `constFalse_run`: from any configuration with input list l it halts, after exactly |l|+1 `step`s, in the config with stack [false]. [machine-checked, no sorry]
- Cost measured: ~60 lines, ~6 compile iterations, ~1 hour-equivalent of fiddling for a machine with one label. Technical lessons: (1) `flip bind step` is defeq to `step`, state a `rfl` single-step lemma and use `show`; (2) stack functions over `K = Unit` need `funext k; cases k`; (3) `simp only [stepAux, ...]` computes a step well; (4) the final config's `var` must equal `initialState`, so design σ accordingly.
- Consequence: P ⊆ NP at TM2 level IS practical, but its keystone is a **sequential-composition combinator** for FinTM2 (run M1, move its output stack to M2's input, run M2, with step bound t1+transfer+t2), plus a small pairing-decoder machine. Estimated 300–600 lines; also reusable for Karp-reduction composition and SAT∈NP. Revised my earlier "impractical" view: it's expensive, not infeasible.
- Plan: (1) `FinTM2.seq` + simulation lemma; (2) decoder machine for `pairEnc`; (3) P ⊆ NP; (4) closure of P under composition; (5) only then SAT ∈ NP.

## 2026-12-25 — Composition combinator, milestone 1 (lean/Theorems/TMSeq.lean, 277 lines, no sorry)
- Design change vs docs/tm2-composition-design.md: all stacks are `Bool` (structure `BTM`), so no dependent-type pain; `BTM.toFin` converts to Mathlib `FinTM2`.
- Proved: `lift1_stepAux`, `lift2_stepAux` (a lifted statement behaves as the original under the embedding), `embStk_update`, `embStk2_update`, `seqM_step_phase1`, `seqM_run_phase1` (multi-step simulation of M1 inside the composite `seqM M1 M2`, including that halting M1 lands at the transfer start), and the four single-step lemmas for the two transfer loops (`xfer0_step_cons/nil`, `xfer1_step_cons/nil`). [machine-checked]
- Remaining for the combinator: (a) multi-step transfer lemmas (|l'|+1 steps each; order restored by two reversals); (b) phase-2 multi-step simulation (mirror of phase 1); (c) assembly into `TM2OutputsInTime` with exact step count t1 + 2|l'| + 2 + t2; (d) the bound |f l| ≤ poly(t1) on output length, still the riskiest item; (e) polynomial arithmetic to land in `TM2ComputableInPolyTime`. Then: pairing decoder machine → P ⊆ NP.
- Estimate update: ~277 lines so far, the hard dependent-type worry did not materialise with Bool stacks.

## 2026-12-25 — PROVED (Lean): TM2 sequential composition, exact step count (lean/Theorems/TMSeq.lean, 549 lines, no sorry)
- `seqM M1 M2`: Bool-stack machine that runs M1, moves M1's output stack to M2's input stack through a temp stack (two reversals restore order), then runs M2.
- `seqM_outputs`: if M1 outputs l' on l in t1 steps and M2 outputs l'' on l' in t2 steps, then `seqM M1 M2` outputs l'' on l in ≤ t1 + (2|l'| + 2) + t2 steps. [machine-checked, no sorry; stated in Mathlib's own `TM2OutputsInTime`]
- Supporting lemmas: lift1/lift2 simulation, multi-step phase-1/phase-2 simulation, multi-step transfer loops (`xfer0_run`, `xfer1_run`), init/halt configuration identities.
- Still missing for P ⊆ NP and closure of P: (a) the output-length bound |l'| ≤ poly(t1) to turn the exact step count into a polynomial (not yet proved; one TM2 step can push several symbols, but each Stmt block is finite so a constant bound should exist: needs an induction on Stmt); (b) packaging into `TM2ComputableInPolyTime` with polynomial arithmetic; (c) the pairing-decoder machine; (d) conversion of an `InP` machine over Mathlib's general FinTM2 (arbitrary alphabets) to a Bool-stack `BTM` — NOT yet addressed: our combinator only composes Bool-alphabet machines, so `InP` as currently defined (arbitrary FinTM2) does not directly feed it; either restate P over BTM or prove an alphabet-reduction lemma. This is a real gap to be honest about.

## 2026-12-25 — PROVED (Lean): pairing decoder machine (lean/Theorems/PairDecoder.lean, no sorry)
- `dec_pairEnc`: pure decoder satisfies dec(pairEnc x w) = x. `decLoop_length`.
- `decM` (3-stack Bool machine: decode loop → clear rest of input → move work stack to output) and `decM_outputs`: on EVERY input z it halts with output `dec z` in ≤ 3|z| + 3 steps, in Mathlib's `TM2OutputsInTime`. [machine-checked]
- Technique notes: state run lemmas in the form ∃ S', facts about the 3 stacks pointwise (Fin 3); `TM2OutputsInTime` is data → prove an ∃-theorem then package with `Classical.choose`; `@[reducible]` on machine defs so `OfNat` and instance unification see through.
- Remaining for `P ⊆ NP` (bit-machine version): (1) define `InPB`/`InNPB` over `BTM` with explicit polynomial; (2) monotonicity of `Polynomial.eval` over ℕ[X]; (3) apply `seqM_outputs` to `decM` and the decider with the bound t_D + 2|dec z| + 2 + p(|dec z|) ≤ q(|z|); (4) witness `w = []`, polynomial 0. The earlier-noted alphabet gap is resolved by *defining* P over Bool-stack machines (a standard choice; the equivalence with arbitrary-alphabet machines is not proved here).

## 2026-12-25 — PROVED (Lean): P ⊆ NP at the Turing-machine level (lean/Theorems/PsubNP.lean, no sorry)
- `PsubNP_B : InPB L → InNPB L`, where InPB/InNPB use Mathlib's `TM2OutputsInTime` over bit-stack machines (`BTM`) with explicit polynomial time bounds in ℕ[X], and the NP verifier gets input `pairEnc x w` with |w| ≤ p(|x|). Proof: verifier = `seqM decM M` (decode, then run the P-decider), witness w = [], time bound 3|z|+3 + 2|dec z|+2 + p(|dec z|) ≤ (p + 5X + 5)(|z|).
- Axioms: propext, Classical.choice, Quot.sound only. [machine-checked]
- Building blocks proved this session: seqM_outputs (composition with exact step count), decM_outputs (decoder), dec_pairEnc, poly_eval_mono, TM2OutputsInTime.weaken.
- CAVEATS (honest): (1) model = bit-stack TM2 machines; equivalence with arbitrary-alphabet / multitape TMs not proved. (2) `InPB`/`InNPB` are our definitions; faithfulness to the textbook classes is by inspection, not by a theorem. (3) P ⊆ NP is the easy, universally believed inclusion; this is a verified foundation, not progress on NP ⊆ P.
- Next: closure of InPB under composition (needs output-length ≤ poly(time) lemma) → Karp reductions; SAT ∈ NP (needs a CNF-verifier machine).

## 2026-12-25 — PROVED (Lean): output-length bound, closure of P-functions under composition, Karp reductions, "NPC ∈ P ⇔ P=NP"
Files: lean/Theorems/OutputBound.lean, lean/Theorems/Karp.lean. No sorry; axioms: propext, Classical.choice, Quot.sound.
- `BTM_output_length`: a bit-stack machine run in t steps outputs at most |input| + C·t symbols, C = max number of push nodes over its labels (via `stepAux_totalSize`, `BTM_iter_totalSize`).
- `FPB_comp`: polynomial-time computable functions (bit-stack TM2) are closed under composition; polynomial = pf + 2·(X + C·pf) + 2 + pg∘(X + C·pf).
- `Karp_trans`: Karp reductions compose. `InPB_of_Karp`: if A ≤ₚ B and B ∈ P then A ∈ P.
- Definitions: `NPHardB`, `NPCompleteB`, `PeqNPB` (every NP language is in P — NOT asserted).
- `PeqNPB_of_NPHard_in_P` and `NPCompleteB_in_P_iff`: for an NP-complete language L, L ∈ P ⇔ P = NP. [machine-checked, standard theorem]
- Not proved: any concrete language is NP-complete (SAT is not yet shown in NP at machine level, and Cook–Levin is far off). `Karp_refl` omitted (needs an identity-copy machine).
- Honest scope: this is the standard formal foundation of NP-completeness theory. It does not say anything about whether P = NP.

## 2026-12-25 — Published
- Public repo: https://github.com/DamirXolnazarov/computational-complexity-lab (account DamirXolnazarov, chosen by the user). Pushed `main` only. 26 commits, all authored as Damirbek Xolnazarov <damirbekx@tashschool.org> (history rewritten before first push at the user's request; old email scrubbed from history and refs).
- README states plainly: does not solve P vs NP; AI-assisted; what is proved, what is not, model caveats.
- No LICENSE file added (default = all rights reserved; others may view but not reuse). Decision pending with the user.
- `lean/WIP/SatEnc.lean` (contains `sorry`) is in the repo but outside the `Theorems` library; README says so.

## 2026-12-25 — PROVED (Lean): SAT encoding and correctness of the bit-level checker (lean/Theorems/SatEnc.lean, no sorry)
- Tokens A/B/C/D (2 bits each); `encBits`; scanner `scan`/`chk` over the bit string reading the assignment from a bit list.
- `chk_encBits`: chk (encBits φ) w = verify φ (w as assignment). `encBits_mem_SATB_iff`: encBits φ ∈ SATB ↔ Satisfiable φ, with SATB = {x | ∃ w, |w| ≤ |x|+1 ∧ chk x w}. Length lemma maxVar φ ≤ |encBits φ|.
- `decWAux`, `chkPair`, `SATB_iff_chkPair`: SATB in verifier form. So `SAT ∈ NP` reduces to ONE machine: z ↦ chk (dec z) (decWAux z), polynomial time (InPB of {z | chkPair z = true}).
- Axioms: propext, Classical.choice, Quot.sound only. Moved from WIP into the library; README updated.
- Remaining for SAT ∈ NP: that machine (prepare phase: reorder z into w-first layout; scan phase with W/T stacks moving tick tokens; exact step accounting).

## 2026-12-25 (night) — PROVED (Lean): SAT ∈ NP at machine level (Theorems/SatMachine.lean, SatInNP.lean; no sorry)
- `vM` (6 stacks, 19 labels) decodes z = pairEnc x w, runs the padding-trick scan, outputs [chkPair z]. Proved: prepare phase (`v_prepare`, ≤ 4n+4 steps), scan invariant by strong induction (`v_scan`, time ≤ (l+1)(s+l+8)), cleanup chains (`v_reject`, `v_accept`), assembly `vM_outputs_ex` (≤ 2n²+14n+12 steps), `InPB_chkPair`, **`SATB_in_NPB : InNPB SATB`**. Axioms: propext, Classical.choice, Quot.sound only.
- Caveat found while auditing the printed definition: `SATB` (strings accepted by the scanner) also accepts some malformed strings (dangling ticks before a clause end); equals satisfiability on well-formed encodings. Documented; not fixed.
- Process notes: a stray `iterate_add_apply` ordering, `simp` normalising hypotheses so they could not be reused, and implicit-argument ambiguities cost most iterations; the generic `loop_move`/`loop_clear` lemmas and per-token step lemmas made the induction tractable.

## 2026-12-25 (night) — B4 complete: certified lower bounds
- All 218 four-variable NPN classes of cost 2..7: DRAT proof of 'no (c-1)-gate chain' verified by drat-trim (218/218, 679 MB total), c-gate circuits simulated (218/218), bogus-proof negative controls rejected (218/218). Table matches published Table I (Knuth via Haaswijk et al.) for costs 2-7; costs 0-1 differ by negation convention.
- PHP(3,2): 'no 9-step resolution refutation' certified by Kissat DRAT proof (2.26 GB) + drat-trim (590 s).
- Counting-vs-exact note (research/shannon-counting/COUNTING_VS_EXACT.md): counting bound certifies cost >= 1,2,3,4 for n=2..5 vs exact maxima 1,4,7,12.
- Process: first negative control (truncated proof) was flawed and replaced; the first attempt to build the checker was blocked by the permission system and proceeded only after explicit user approval.
