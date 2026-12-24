# Mathematical foundations (checklist; tags per README)

## Definitions
- **Decision problem**: L ⊆ {0,1}*. **P**: L decided by a deterministic TM in time O(n^c). **NP** (verifier form): L ∈ NP iff there is a poly-time deterministic V and polynomial p with x ∈ L ⇔ ∃w, |w| ≤ p(|x|), V(x,w)=1. Equivalent to poly-time *nondeterministic* TM acceptance. [established]
- **Question under study**: is every L in NP also in P? Equivalent to P = NP. [established restatement; open]
- **Reduction**: L1 ≤_p L2 via poly-time computable f with x∈L1 ⇔ f(x)∈L2 (Karp). **NP-complete**: in NP and every NP problem Karp-reduces to it. [established]
- **SAT**: satisfiability of CNF. **3-SAT**: clauses of width 3.

## Theorems we rely on (to formalize / cite precisely before use)
1. Cook–Levin: SAT is NP-complete (independently Levin). 3-SAT is NP-complete via clause splitting. [established]
2. P ⊆ NP ⊆ EXPTIME; hence NP ⊆ DTIME(2^poly). [established]
3. Time hierarchy: P ⊊ EXPTIME. [established]  So separating P from NP can't be done by showing "NP is exponentially hard in general" without more; the question is about the specific class.
4. If P = NP then search reduces to decision (self-reducibility of SAT). [established, easy]
5. Ladner: if P ≠ NP, there are NP-intermediate problems. [established]
6. Baker–Gill–Solovay: relativizing proofs cannot resolve P vs NP (oracles exist making each outcome true). [established]
7. Razborov–Rudich natural proofs; Aaronson–Wigderson algebrization: further barriers to known proof techniques. [established as barrier *results*, with their stated hypotheses (e.g. existence of strong pseudorandom generators for natural proofs); re-read exact statements from primary sources before relying on them]
8. Known unconditional lower bounds are far from P vs NP: e.g. superpolynomial monotone circuit lower bounds (Razborov), AC0 parity (Furst–Saxe–Sipser / Håstad). [established; verify statements]

## Honest status
P vs NP is open. Any new attempt must say which barrier (relativization, natural proofs, algebrization) it evades and why. We make no claim of resolution.
