# Plan: SAT ∈ NP at machine level (bit-stack TM2), honest scope

Goal: define `SATB : Set (List Bool)` (bit encodings of satisfiable CNFs) and prove `InNPB SATB`.

## Encoding (design decision, to be defended)
- 4 tokens A (unary tick), B (positive literal ends), C (negative literal ends), D (clause ends); each token = 2 bits.
- literal on variable v: A^v then B (positive) or C (negative); clause: literals then D; formula: clauses concatenated.
- Certificate w: raw bit string, w[v] = value of variable v (false beyond |w|). Length bound: |w| ≤ |x| suffices (variable index ≤ number of A tokens ≤ |x|/2).
- Language: SATB = { x | ∃ φ, x = encBits φ ∧ Satisfiable φ }  (strings that are not encodings are NOT in SATB).

## What must be built
1. Pure semantics: `parse : List Bool → Option CNF` (inverse of encBits), `parse (encBits φ) = some φ`, and `verifyBits x w := match parse x with | some φ => verify φ (fun v => w.getD v false) | none => false` — reuse `SatVerifier2.verify_iff` and `satisfiable_iff_finite_cert`.
2. Second decoder `decW` (extract the witness part of pairEnc x w) analogous to `decM` (≈250 lines).
3. The verifier machine: scan x token by token; for each A-run count v, then random-access w[v] by popping v symbols of a copy of w onto a stack and restoring (O(|w|) per literal ⇒ O(|φ|·|w|) total, polynomial). Must also reject malformed x (state machine for the token grammar). Estimated 600–1000 lines of Lean with exact step counts; the accounting is the hard part.
4. Assembly with `seqM`, `PsubNP`-style polynomial bound.

## Realistic estimate: several more focused sessions. No shortcuts found.
## After that: Cook–Levin (SAT is NP-hard) requires simulating arbitrary polynomial-time machines by formulas: a research-grade formalization project on its own, not attempted yet.
## What this does NOT do: decide P vs NP. It would give the first concrete NP-complete-candidate language in the formal foundation (membership only; hardness needs Cook–Levin).
