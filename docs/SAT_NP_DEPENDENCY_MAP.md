# SAT ∈ NP: what is proved, what is not, and the remaining proof obligations (Task 1)
Date 2026-12-25. Four distinct levels (the review asked to keep them separate):

| Level | Statement | Status | Where |
|---|---|---|---|
| 1. Abstract verifier | `verify φ a = true ↔ Sat φ a`; satisfiable ⇔ ∃ finite certificate | **PROVED** | SatVerifier, SatVerifier2 |
| 1b. Bit-level checker | `chk (encBits φ) w = verify φ (w as assignment)`; `encBits φ ∈ SATB ↔ Satisfiable φ`; `SATB_iff_chkPair` | **PROVED** | SatEnc |
| 2. Concrete machine | the 6-stack, 19-label bit-stack machine `vM` | **DEFINED, compiles** (no theorem about it yet) | SatMachine |
| 3. Machine correctness | for every `z`, `vM` halts with output `[chkPair z]` | **NOT PROVED** | — |
| 4. SAT ∈ NP (our model) | `InNPB SATB`: needs (3) + polynomial time bound + witness bound | **NOT PROVED** | — |

So the earlier statement "SAT verifier correctness is proved" refers to levels 1/1b; level 3 and 4 are the open obligations.

## Remaining proof obligations (dependency order)
- **P0** Generic loops (`loop_move`, `loop_clear`) — DONE (LoopLemmas). Instances for labels 1,2,3,9 — DONE (def-instantiations in SatMachine).
- **P1** Decode loop (label 0): reads doubled pairs, pushes to Xr; ends with I = `decWAux z`, Xr = `decLoop z []`. (Analogue of `decode_run`; ~60 lines.)
- **P2** Prepare phase: P1 + three move loops ⇒ config at label 4 with X = `dec z`, W = `decWAux z`, T = Xr = I = O = [], sat = false, in ≤ ~3|z|+6 steps.
- **P3** Scan step lemmas for labels 4–12 (single steps; mechanical).
- **P4** Cleanup chains: reject (labels 13→14→15→16), accept (17→18): exact step counts; final stacks = `[bit]` on O, all others empty, state = init.
- **P5** Scan invariant by strong induction on the remaining bits: stacks represent `scan`'s state `(idx = |T|, sat, xs)` where `T.reverse ++ W` equals the witness up to trailing `false`s (padding trick); result bit = `scan w |T| sat xs`; time ≤ (len+1)(s+len+8), s = |T|+|W|.
- **P6** Assembly: output `[chkPair z]` in ≤ q(|z|), q a polynomial; then `InPB {z | chkPair z = true}`; then `SATB ∈ InNPB` via `SATB_iff_chkPair` with witness bound p = X + 1.
Estimated size: P1–P4 ≈ 250 lines, P5 ≈ 250 lines, P6 ≈ 80 lines. No new machine components will be added.
