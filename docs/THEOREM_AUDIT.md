# Theorem audit (Task 2) — generated from the Lean compiler on 2026-12-25
Method: `#print axioms` / `#check` run in a file importing every `Theorems.*` module (lean/ + Mathlib at tag v4.37.1,
Lean 4.37.1). 46 theorems/defs checked (refreshed after SAT ∈ NP): **0 use `sorryAx`**; 38 depend on exactly {propext, Classical.choice, Quot.sound},
4 on {propext, Quot.sound}, 4 on {propext}. No `axiom`, `sorry`, `admit`, `native_decide` or `unsafe` anywhere in
`lean/Theorems`, `lean/Experiments`, `lean/Basic` (grep verified). `lake build Theorems` succeeds (18.4k jobs).
"Compiles" means the kernel accepted the proof; it does not mean the *statement* is the one we intended. Faithfulness of
definitions is argued in the "model caveat" column.

| File | Theorem (exact name) | Statement (informal, matches `#check`) | Standard or new | Model caveat |
|---|---|---|---|---|
| SatVerifier | `verify_iff` | boolean CNF verifier accepts ⇔ declarative `Sat` | standard | pure functional model, no TM |
| SatVerifier | `steps_linear` | `steps φ ≤ φ.size` | **VACUOUS**: `steps` is defined as `size` | do not cite as a cost theorem |
| SatVerifier2 | `evalCNF_fst`, `evalCNF_snd_le` | instrumented evaluator = `verify`; inspects ≤ `size φ` literals | standard | RAM-style literal count, not TM steps |
| SatVerifier2 | `satisfiable_iff_finite_cert` | satisfiable ⇔ ∃ Bool list of length `maxVar φ + 1` accepted | standard | length poly only after variable renaming |
| SearchToDecision | `sat_subst_iff`, `sat_exists_bit`, `search_length`, `search_correct` | search-to-decision for SAT with one oracle call per variable | standard | counts oracle calls only; runtime not formalized |
| Classes | `pairEnc_inj`; defs `InP`, `InNP`, `PeqNP`, `PsubNP` | pairing injective; **`InP/InNP/PeqNP/PsubNP` are definitions only (arbitrary-alphabet Mathlib `TM2ComputableInPolyTime`), nothing proved about them** | standard / defs | **Not the model used by the main theorems** (those use `InPB`/`InNPB`) |
| TMSeq | `lift1_stepAux`, `lift2_stepAux`, `seqM_run_phase1/2`, `xfer0_run`, `xfer1_run`, **`seqM_outputs`** | composition of bit-stack TM2 machines with exact step count `t₁ + (2\|l'\|+2) + t₂` | standard technique, our construction | bit-stack machines only |
| PairDecoder | `dec_pairEnc`, `decLoop_length`, `decM_outputs_ex`, `decM_outputs` | decoder machine returns `dec z` on every input in ≤ 3\|z\|+3 steps; `dec (pairEnc x w) = x` | standard | |
| PsubNP | **`PsubNP_B`** | `InPB L → InNPB L` | standard (P ⊆ NP) | defs `InPB`, `InNPB`: bit-stack TM2 with `ℕ[X]` time bound; equivalence with other TM models not proved |
| OutputBound | `stepAux_totalSize`, `BTM_iter_totalSize`, `BTM_output_length` | output length ≤ input length + C·time | standard | C = max push count over labels |
| LoopLemmas | `loop_move`, `loop_clear` | generic move/clear loops, exact step count | standard technique | requires register interface |
| Karp | `FPB_comp`, `Karp_trans`, `InPB_of_Karp`, `PeqNPB_of_NPHard_in_P`, **`NPCompleteB_in_P_iff`** | poly-time functions compose; Karp composes; P closed under Karp; for NP-complete L: `InPB L ↔ PeqNPB` | standard | `NPCompleteB` is vacuous until a concrete NP-complete language is exhibited (none yet) |
| SatEnc | `chk_encBits`, **`encBits_mem_SATB_iff`**, `SATB_iff_chkPair`, `chkPair_pairEnc` | bit-level scanner agrees with `verify`; `encBits φ ∈ SATB ↔ Satisfiable φ` | standard content, our encoding | `SATB` is a language of bit strings; strings that are not encodings are not members |
| NonVacuity | `InPB_empty` | the empty language is in `InPB`, witnessed by a concrete machine | trivial | shows `InPB` is satisfiable, not a vacuous definition |
| SatMachine | `v_decode`, `v_prepare`, `v_scan`, `v_reject`, `v_accept`, `decWAux_length_le`, step lemmas | the 6-stack machine `vM` decodes its input, scans tokens with the padding trick, and halts with output `[chk (dec z) (decWAux z)]`; scan time ≤ (l+1)(s+l+8) | our construction | bit-stack TM2 |
| SatInNP | `vM_outputs_ex`, `vM_outputs`, `InPB_chkPair`, **`SATB_in_NPB`** | `vM` outputs `[chkPair z]` in ≤ 2n²+14n+12 steps; **`InNPB SATB`** | standard statement (SAT ∈ NP), our proof | `SATB` = strings accepted by the scanner: it also accepts some malformed strings (dangling ticks before a clause end); on well-formed encodings it equals satisfiability (`encBits_mem_SATB_iff`) |

New results: **none**. Every theorem is standard mathematics or a standard technique formalized here.
(Audit re-run after SAT ∈ NP: library builds, 0 sorry; `SATB_in_NPB`, `InPB_chkPair`, `vM_outputs_ex`, `v_scan`, `v_prepare` depend only on propext, Classical.choice, Quot.sound.)
