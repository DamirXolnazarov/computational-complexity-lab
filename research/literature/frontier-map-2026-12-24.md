> **SUPERSEDED / PARTLY INCORRECT.** This file was written from search snippets. See `docs/LITERATURE_VERIFIED.md` for what was verified from primary text. In particular §1 is wrong to suggest the 3.1n bound concerns an NP function (it concerns affine dispersers, in P), and the MS26 3.5n claim is unverified.

# Frontier map: what has been tried against P vs NP (and its neighbours)

Provenance: web-search summaries on 2026-12-24. NOT read from primary papers. Tag [search-summary]. Re-verify theorem statements before relying on any of them.

## 1. General circuit lower bounds (the "easier cousin": explicit f needs superlinear circuits?)
- Best established explicit lower bound for full binary basis B2: **3.1n − o(n)**, Li & Yang (STOC 2022, ECCC 2021/023), improving (3+1/86)n by Find–Golovnev–Hirsch–Kulikov (FOCS 2016), improving 3n − o(n) by Blum (1984). Method: gate elimination on affine dispersers. [search-summary]
- A search result cited a 2026 preprint "[MS26] Mishra–Santhanam" claiming 3.5n − o(n). **Single unvetted mention; unverified.** Check before citing.
- Still LINEAR. No superlinear bound for any explicit function in NP is known. This is the real wall.

## 2. Algorithmic method (Williams)
- NEXP ⊄ ACC⁰ (Williams); NQP ⊄ ACC⁰ (Murray–Williams); idea: a slightly-better-than-brute-force SAT algorithm for a circuit class yields a lower bound against that class. Lower bounds are worst-case; almost-everywhere versions by Chen–Lyu–Williams. [search-summary]
- Relevance: it is the only recent technique that has produced new *unconditional* lower bounds from algorithms. It is known to give nothing near P vs NP (classes are tiny, bounds are for NEXP-ish classes).

## 3. Geometric Complexity Theory (Mulmuley–Sohoni)
- Targets permanent vs determinant (VP vs VNP flavour), not P vs NP directly. Occurrence obstructions proven insufficient (Bürgisser–Ikenmeyer–Panova, JAMS 2019); homogeneous variant also (Gesmundo–Ikenmeyer–Panova). Multiplicity obstructions NOT ruled out but poorly understood; multiplicities often #P-hard to compute. [search-summary]

## 4. Proof complexity (Cook–Reckhow)
- NP = coNP iff a polynomially bounded propositional proof system exists (Cook–Reckhow 1979). [search-summary]
- Resolution lower bounds since Haken 1985. No superpolynomial lower bounds for Frege known; considered possibly harder than circuit lower bounds. Extended Frege lower bounds would not by themselves give NP≠coNP. [search-summary]
- Entry points: Pitassi–Tzameret algebraic proof complexity survey; de Rezende "Some Open Problems in Proof Complexity" slides; Oliveira 2025 SIGACT column on meta-mathematics of complexity (URLs in LOG).

## 5. Barriers (from foundations.md, still from memory): relativization (BGS), natural proofs (Razborov–Rudich), algebrization (Aaronson–Wigderson). Any new approach must say which it evades.

## Assessment (my judgement, not a theorem)
Every approach above is stuck well short of P vs NP: best general circuit bound is linear; Frege has no superpolynomial lower bound; GCT obstruction type is partly refuted. No approach we found is "nearly there". Sources: see links in research/LOG.md.
