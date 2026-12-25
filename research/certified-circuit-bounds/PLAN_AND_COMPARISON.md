# B4: certified circuit lower bounds — literature comparison and plan
Date: 2026-12-25. Provenance: [read] = text read; [secondary] = a table read in a paper that reproduces another source.

## 1. Comparison with the published 4-variable table (DONE)
Source: Haaswijk, Testa, Soeken, De Micheli, "Classifying Functions with Exact Synthesis", ISMVL 2017 [read: author PDF, 5 pp.], **Table I**, which reproduces Knuth's computation (TAOCP vol. 4A, 2011, §7.1.2) of the combinational complexity of all 4-input functions using all 2-input operators [secondary: I have not read Knuth's book]. The paper states that Knuth computed all 4- and 5-input functions this way, and that NPN-equivalent functions have equal complexity.

| C(f) | published classes / functions | ours classes / functions |
|---|---|---|
| 0 | 2 / 10 | 1 / 6 |
| 1 | 2 / 60 | 3 / 64 |
| 2 | 5 / 456 | 5 / 456 |
| 3 | 20 / 2474 | 20 / 2474 |
| 4 | 34 / 10624 | 34 / 10624 |
| 5 | 75 / 24184 | 75 / 24184 |
| 6 | 72 / 25008 | 72 / 25008 |
| 7 | 12 / 2720 | 12 / 2720 |
| total | 222 / 65536 | 222 / 65536 |

**Result:** costs 2–7 agree exactly (classes and functions); the only difference is at costs 0–1 and is exactly the negation convention. Published cost 0 = 10 functions = 2 constants + 4 inputs + 4 negated inputs (literals free); ours charges one gate for ¬xᵢ, so those 4 functions sit at cost 1 (10 − 4 = 6; 60 + 4 = 64; class of a literal moves from cost 0 to cost 1). So **our exact 4-variable table reproduces the published one** up to a stated convention. This is a reproduction, not a new result.
Also available [secondary, same paper's Table II]: 5-input functions, 2-input operators: classes by cost 0..12 = 2, 2, 5, 20, 93, 389, 1988, 11382, 60713, 221541, 293455, 26535, 1 (total 616,126); functions: 12, 100, 1140, 11570, 109826, 995240, 8430800, 63401728, 383877392, 1519125536, 2123645248, 195366784, 1920. These are targets for any future n=5 work (our current encoding cannot reach n=5 in full).

## 2. What is still unverified in our own n=4 table
Costs are now matched against a published source (secondary). What remains uncertified independently of SAT: the **lower-bound side** ("no circuit with fewer gates") rests on UNSAT answers of our encoding. Independent evidence so far: BFS agrees for n ≤ 3; two encodings agree on all 222 n=4 classes; extracted circuits (upper bounds) simulate correctly; and now the published table agrees. A certificate would still make each UNSAT claim *checkable by an independent tool*.

## 3. Certificate plan
- Use the **plain** encoding (no symmetry breaking): "exactly r gates, unused gates allowed" is monotone in r (a circuit with fewer gates can be padded), so one UNSAT at r = c − 1 certifies cost ≥ c. (The symmetry-broken encoding is not monotone and is not suitable for single-instance certificates.)
- For each of the 222 classes with cost c ≥ 2 [the cost-0/1 cases are trivial and convention-dependent]: dump the CNF for r = c − 1 to DIMACS, solve with CaDiCaL writing a **DRAT** proof (PySAT `cadical195` with `with_proof=True` works — tested; or CaDiCaL ≥ 1.7 from Homebrew for LRAT), and have an **independent checker** verify the proof against the CNF. Class invariance for cost ≥ 2 (input/output negation and permutation are free in the basis) covers all 65,536 functions; this argument is standard but not formalized here.
- What a certificate does NOT prove: that the CNF encodes "exists an r-gate circuit computing f". That link is argued and cross-validated (items above), not certified.
- Checker options: (a) **drat-trim** (marijnheule/drat-trim; not in Homebrew; must be built from source); (b) a verified LRAT checker such as cake_lpr (heavy to build); (c) our own small RUP/RAT checker (more work, less trusted; CaDiCaL's inprocessing emits RAT steps unless disabled).

## 4. Status / blocker
Literature comparison: **done**. Certificate pipeline: **blocked on the checker choice.** An attempt to download and compile the drat-trim source from GitHub was denied by the environment's permission classifier (reason given: "Undermining Oversight"); I did not retry. Decision needed from the user (see chat).
