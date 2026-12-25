# Shannon's counting lower bound — research report (Stages 1–2 complete; Stage 3 redirected)
Date: 2026-12-25. Status: **prior-work audit complete; mathematical formulation complete; no Lean code written for this track.**
Provenance tags: [read] = I read the source text itself; [unread] = cited from search results or memory, NOT verified.

## 0. Bottom line
Shannon's counting lower bound (and Lupanov's matching upper bound) is **already formalized in Lean 4, in greater generality and strength than we would produce**, in CSLib (`leanprover/cslib`, Apache-2.0, authored by Samuel Schlesinger) and used in Complexitylib. A re-formalization would contribute no new mathematics and no new formal artifact. The honest options are (a) cite and reuse CSLib, or (b) contribute something CSLib does not contain (see §6). Nothing in this report claims novelty.

## 1. Historical context and primary sources
- **C. E. Shannon, "The synthesis of two-terminal switching circuits", Bell System Technical Journal 28(1), 1949, pp. 59–98** [read: OCR scan hosted at deeplearning.cs.cmu.edu; Internet Archive volume also exists]. Model: *two-terminal switching networks* built from K contacts (branches), each labelled by a variable or its negation. Notation: λ(n) = the minimum K that suffices for every function of n variables. Results read: **Theorem 6**: 2ⁿ/n ≲ λ(n) ≲ B·2ⁿ/n (the order of magnitude is 2ⁿ/n); **Theorem 7** (verbatim, OCR): "For all sufficiently large n, all functions of n variables excepting a fraction δ require at least (1−ε)·2ⁿ/n elements, where ε and δ are arbitrarily small positive numbers." Proof idea (verbatim in spirit): "a pure existence proof... it is impossible for all functions to require less": the number of networks with K branches is less than (6K)^K (his Lemma; valid for K ≥ 3), multiplied by the assignments of variables to branches, giving fewer than (2n·K·6)^K-type objects, which is smaller than the 2^(2ⁿ) functions when K < (1−ε)2ⁿ/n. Shannon remarks he expects the true count is closer to (6K)^{K/2}.
- **Not read** [unread]: R. Riordan & C. Shannon (1942, counting series-parallel networks); D. E. Muller, "Complexity in electronic switching circuits" (IRE Trans. Electronic Computers, 1956 — I recall it extends the counting argument to arbitrary gate bases; unverified); O. B. Lupanov (1958, matching upper bound; I cite it only via CSLib's docstring); textbook treatments (Wegener 1987; Jukna 2012; Arora–Barak ch. on circuit lower bounds — my download of the Arora–Barak chapter failed, so I did not read their exact statement or constant).
- **Model warning.** Shannon (1949) is about *contact networks*, not Boolean circuits over a gate basis. The gate-basis version is a textbook/later adaptation. Do not conflate them (nor formulas, nor bounded-depth circuits).

## 2. Existing formalizations (verified by reading the Lean sources via the GitHub API)
| Where | What it proves | Checked |
|---|---|---|
| `leanprover/cslib` `Cslib/Computability/Circuit/Shannon.lean` (generic) | Shannon-type counting for **any signature with all operation arities ≤ 2** and finite universe: `exists_hard_function_of_card_lt`, `exists_hard_full_function` (finite criterion), `tendsto_card_computableFunctions_div` (density → 0) | [read: names/docstrings/assumptions; proofs not audited line-by-line] 0 `sorry` by grep |
| `.../Circuit/Boolean/Shannon.lean` | De Morgan specialization: `tendsto_card_computableFunctions_div` (fraction computable with ≤ 2ⁿ/n gates → 0); `exists_hard_function`: ∃N ∀n≥N ∃f, every circuit computing f has size > 2ⁿ/n; `lt_complexity` | [read in full] 0 `sorry` |
| `.../Circuit/Boolean/Lupanov.lean` | `exists_circuit`: ∀ε>0 ∃m ∀n≥m ∀f, a De Morgan circuit with ≤ (1+ε)2ⁿ/n gates (constants and negations counted) → asymptotically sharp with Shannon | [read statement and docstring] 0 `sorry` |
| `SamuelSchlesinger/complexitylib` (legacy V1; continues at `cslib-community/complexitylib`) | `DeMorgan/ShannonLupanov.lean` transfers these bounds; `LowerBound/Counting/*` (Basic, AlmostAll, Coarse, …): exact ordered-syntax counts, "almost-all circuit lower bounds", density limits | [read headers/statements of 3 files] 0 `sorry`; the repo also claims Cook–Levin and a time-hierarchy theorem [unread] |
Other leads checked: arXiv 2609.24188 (Wesonga, *Formalizing PARITY Circuit Lower Bounds in Lean*, Håstad via switching lemma) [abstract read]: a different theorem. A GitHub file `TriadFrontier/ComplexityTriad.lean` containing a "Shannon Circuit Counting" comment [read]: it proves only that a map from `Fin C` to `Fin M` with C < M is not surjective — **no circuit is counted**. Mathlib itself contains no Boolean circuit theory [grep]. **Not checked:** Coq, Isabelle/AFP, Mizar, Metamath for Shannon counting.

## 3. Mathematical formulation (the statement we would formalize, stated so models are not mixed)
**Boolean functions.** BFₙ := {f : {0,1}ⁿ → {0,1}}, |BFₙ| = 2^(2ⁿ).
**Circuit model B2 (our experimental model).** Basis: all 16 binary gates g : {0,1}² → {0,1}. A circuit with s gates is a sequence of gates; gate i (0 ≤ i < s) has two *distinct* fan-in nodes j < k among the n+i earlier nodes (n inputs followed by earlier gates) and a gate type; fan-out unrestricted. It computes the last node; size = s. Convention for tiny cases: inputs and the two constants are free (cost 0). cost(f) = min size of a circuit computing f.
**Counting Lemma (finite).** #{f ∈ BFₙ : cost(f) ≤ s} ≤ (n+2) + Σ_{t=1..s} Π_{i=0..t−1} 16·C(n+i, 2).
**Finite Shannon criterion.** If the right-hand side is < 2^(2ⁿ), then some f ∈ BFₙ has cost(f) > s. (Pigeonhole on the map circuit ↦ function.)
**Asymptotic Shannon (what CSLib proves, for De Morgan and for any arity-≤2 basis).** ∃N ∀n≥N ∃f, cost(f) > 2ⁿ/n (De Morgan, constants/negations counted), and the fraction of functions with cost ≤ 2ⁿ/n tends to 0. Matching **Lupanov**: cost(f) ≤ (1+ε)2ⁿ/n for all f, n large.
**Expected constant in our model (my derivation, unchecked):** counting *sequences* gives log₂(#circuits) ≈ s(3 + 2log₂(n+s)), hence only cost > (1/2 − o(1))·2ⁿ/n; recovering the sharp 2ⁿ/n needs the quotient by the s! orderings of a DAG (log₂ s! ≈ s·log₂ s). This is exactly why assumptions about "circuits vs. sequences of gates" and the cost convention must be fixed before comparing constants.
**What counting does and does not give.** It proves the *existence* of hard functions (almost all), non-constructively; it gives **no** explicit function and no superpolynomial lower bound for any language in NP. It is not a route to P ≠ NP by itself; it is the reason a proof must exhibit a *specific* function and the reason natural-proof-style arguments (largeness) are delicate.

## 4. Small-n numerics: counting vs exact optimum (my arithmetic, not machine-checked)
Using the finite criterion in model B2 (sequence counting, no division by orderings):
- n=3: 2^8 = 256; terms: 5 + 48 + 4,608 ≥ 256 already at s=2, so the criterion only certifies cost > 1 for some function; **exact maximum cost (our table) = 4**.
- n=4: 2^16 = 65,536; 6 + 96 + 15,360 = 15,462 < 65,536 at s=2, and s=3 adds 3,686,400 ≥ 65,536; so the criterion certifies cost > 2 (i.e. ≥ 3); **exact maximum cost = 7**.
Same arithmetic for larger n (my script, sequence counting, unchecked by Lean): n=5 certifies cost ≥ 4 (while 12 random 5-variable functions each needed ≥ 7 gates in our experiments); n=6 certifies cost ≥ 8.
So at n = 3, 4 the counting bound is far from the truth (3 vs 7 at n=4); lower-order terms dominate until n is large. This gap is a nice, honest illustration, **not** a result; I have not compared it with the literature.

## 5. What a re-formalization could and could not contribute
- Could not: any new theorem; any improvement over CSLib's sharp 2ⁿ/n bound.
- Could (small, honest): (i) an *instantiation bridge* from CSLib's generic arity-≤2 theorem to **our exact model B2 with free inputs/constants**, so statements about our tables and the asymptotic bound live in one framework; (ii) a *machine-checked finite criterion* with explicit numerals for small n (decidable arithmetic), connecting §4 to Lean; (iii) a worked, documented example of the counting argument for teaching.
- Compatibility risk: CSLib's toolchain/Mathlib pin may differ from ours (Lean 4.37.1, Mathlib v4.37.1); depending on it needs a version check.

## 6. Proposed redirection (needs your decision)
1. **Do not re-prove Shannon.** Cite CSLib and the 1949 paper; treat §3 as the specification.
2. **B4 first (certified lower bounds for our exact tables):** the real gap in our own evidence is that "no circuit with fewer gates" at n=4 rests on one SAT encoding. Producing independently checkable (DRAT/LRAT) certificates and comparing with published tables turns our weakest audit item into a checked one. This is the most useful next step for the project's *credibility*.
3. **Then the §4 comparison with certified numbers** ("how loose is counting at small n"), as a short note with an honest literature check (Knuth's tables etc.) before claiming anything.
4. Optional later: the instantiation bridge (5(i)) if we want Lean statements about B2 exact values.

## 7. Stage status
Stage 1 (literature): done, with the unread items listed. Stage 2 (formulation): done (§3). Stage 3 (Lean): **not started, by the instruction to stop if prior work makes it redundant**. Stage 4 (go beyond): §4 only, unverified arithmetic. Stage 5 (report): this file, to be extended if a direction is chosen.
