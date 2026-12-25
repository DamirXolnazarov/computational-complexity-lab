"""Counting (Shannon-style) lower bound vs exact maximum circuit cost, model B2 (all 16 binary gates, two distinct fan-ins,
inputs/constants free, output = last gate). Pure arithmetic, deterministic.
count(n, s) = (n + 2) + sum_{t=1..s} prod_{i=0..t-1} 16 * C(n + i, 2)  >=  number of functions with cost <= s.
If count(n, s) < 2^(2^n) then some function needs > s gates."""
from math import comb
published_max = {2: None, 3: None, 4: 7, 5: 12}     # n=4: our certified table (= published Table I); n=5: published Table II
ours_exact_max = {2: 1, 3: 4, 4: 7}                 # from our exhaustive/SAT tables
print("n | #functions | counting => some function needs >= | exact max cost | 2^n/n")
for n in range(2, 9):
    total, prod, target = n + 2, 1, 2 ** (2 ** n)
    s = 0
    while True:
        s += 1; prod *= 16 * comb(n + s - 1, 2); total += prod
        if total >= target: break
    # at s gates the count first reaches #functions, so only cost > s-1 is certified: some function needs >= s gates
    ex = ours_exact_max.get(n) or published_max.get(n)
    src = "ours (certified)" if n in ours_exact_max and n >= 4 else ("ours" if n in ours_exact_max else ("published T.II" if n in published_max else "unknown"))
    print(f"{n} | 2^{2**n} | {s} | {ex if ex else '?'} ({src if ex else ''}) | {2**n/n:.2f}")
