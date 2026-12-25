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

---
## Update 2026-12-25: refined design (after SatEnc and LoopLemmas)
Done: `SatEnc` (encoding, `chk`, `encBits φ ∈ SATB ↔ Satisfiable φ`, `SATB_iff_chkPair`) and `LoopLemmas` (generic `loop_move`, `loop_clear` for any machine whose state has a register holding the last popped symbol).
Remaining: ONE machine computing `chkPair z = chk (dec z) (decWAux z)` in polynomial time.

Design decisions:
1. State `σ = Option Bool × β` (first component = register). Every loop is an instance of `loop_move`/`loop_clear`.
2. **Padding trick**: while scanning a tick token, move one element W→T, pushing a dummy `false` if W is empty. Then `T.length = idx` always, and restoring T→W keeps `T.reverse ++ W = w ++ (falses)`, which is semantically the same assignment (`getD` is `false` beyond |w|). This removes the need to pad `w` explicitly.
3. Phases: (1) prepare: decode `x` (reuse the decM loop pattern) and `w`, arrange stacks X (token bits, head first) and W (w, head first), T empty; (2) scan token pairs: A → move one W→T; B/C → read top of W, update `sat`, restore T→W; D → restore T→W, then reject if `!sat` else reset `sat`; end-of-input → accept iff T empty and `!sat`; odd leftover bit → reject; (3) output a single bit after clearing all stacks.
4. Proof architecture: an invariant "stacks represent `scan`'s state `(idx, sat, remaining bits)`" proved by induction on the remaining bit string, mirroring the clauses of `scan`; time bound O(|x|·(|x|+|w|)).
Honest estimate: 800–1500 lines of Lean; several focused sessions. Value: first concrete language in NP in the formal foundation; not a step toward NP ⊆ P.
