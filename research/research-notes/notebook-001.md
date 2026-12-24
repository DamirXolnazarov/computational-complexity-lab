# Notebook 001: hypotheses, questions, experiments

## Candidate independent subproblems
1. **Verification vs search on structured SAT**: for which families does CDCL provably need exponential time (resolution lower bounds: pigeonhole, Tseitin)? Known results exist; replicate empirically, then formalize the pigeonhole principle statement in Lean. [literature check needed]
2. **Proof-complexity of small cases**: compute minimum resolution refutation size for tiny unsatisfiable formulas by exhaustive/SAT-based search; look for patterns. Experiment-only.
3. **Formalize Cook–Levin pieces in Lean**: certificate verifier for CNF, poly-time evaluation, SAT ∈ NP in a model of computation. Mathlib has computability/TM basics; complexity-class formalization is thin, so this is partly new engineering.
4. **Backdoor/structure measures**: relation between treewidth / backdoor size and solver effort on random vs structured instances (NetworkX).
5. **Small-n circuit complexity**: exact minimum circuit size of all Boolean functions on n ≤ 4 inputs via SAT encoding (known research direction; check literature before claiming novelty).

## Hypotheses (all untested)
- H1: Median CDCL conflicts at fixed n peak at ratio within ±0.3 of the SAT/UNSAT 50% point. Test: Exp 001 at n = 50..200.
- H2: Conflicts at threshold grow exponentially in n for n ≤ ~250. Test: fit log(conflicts) vs n. Caveat: finite range cannot distinguish exponential from high-degree polynomial.

## Warnings to self
Experiments on finite n never establish asymptotic claims.
