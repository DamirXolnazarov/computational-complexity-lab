# How loose is Shannon-style counting at small n? (exact values vs the counting bound)
Date: 2026-12-25. Reproduction/illustration, **not a new result**; the comparison is elementary and very likely known.
Script: `python/experiments/counting_vs_exact.py` (pure arithmetic; output `data/audit/counting_vs_exact.txt`).

Model B2: all 16 binary gates, two distinct fan-ins, inputs/constants free, output = last gate. Counting bound (sequences of gates, no quotient by orderings): #functions of cost <= s is at most (n+2) + sum_{t<=s} prod_{i<t} 16*C(n+i,2); if that is < 2^(2^n), some function needs more than s gates.

| n | functions | counting: some function needs ≥ | exact max cost | 2^n / n |
|---|---|---|---|---|
| 2 | 2^4 | 1 | 1 (our exhaustive table) | 2.00 |
| 3 | 2^8 | 2 | 4 (our table; BFS = SAT) | 2.67 |
| 4 | 2^16 | 3 | **7** (our table; **218/218 classes DRAT-certified**; matches published Table I) | 4.00 |
| 5 | 2^32 | 4 | 12 (published Table II, secondary source, not reproduced by us) | 6.40 |
| 6 | 2^64 | 8 | unknown to us | 10.67 |
| 7 | 2^128 | 13 | unknown to us | 18.29 |
| 8 | 2^256 | 23 | unknown to us | 32.00 |

Reading: at n = 2 counting is exact; at n = 3, 4, 5 it is off by factors ≈ 2, 2.3, 3 (4 vs 2, 7 vs 3, 12 vs 4). The exact maximum cost divided by 2^n/n is 1.75 at n = 4 and 1.875 at n = 5 (published). So at small n the true worst case sits **above** the asymptotic 2^n/n scale while the plain counting bound sits **below** it: lower-order terms dominate until n is large. Shannon's theorem (formalized in Lean in CSLib) is an asymptotic statement; these numbers say nothing about its proof, only about how little it certifies for tiny n.
Caveats: (1) sequence counting is the loose variant (it loses a factor of about 2 in the leading constant versus the quotient by gate orderings that gives the sharp 2^n/n; my analysis, not checked); (2) the n=5 value is from a paper that reproduces Knuth's table; (3) cost conventions (literals free vs one gate) change the lowest costs only.
