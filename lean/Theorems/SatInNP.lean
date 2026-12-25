import Mathlib
import Theorems.SatMachine
import Theorems.PsubNP
open Turing Turing.TM2 Turing.TM2.Stmt
open scoped Classical

/-! # SAT ∈ NP at the Turing-machine level (bit-stack TM2 model, `InNPB`).

`vM` computes `chkPair z = chk (dec z) (decWAux z)` on every input in at most `2n² + 14n + 12` steps
(n = |z|). With the witness bound `|w| ≤ |x| + 1` this gives `SATB ∈ InNPB`.
Together with `encBits_mem_SATB_iff` (SatEnc) this is the formal statement "SAT is in NP" for our
bit encoding of CNF formulas. It says nothing about SAT being NP-hard. -/

theorem SB_le {l l' s s' : ℕ} (hl : l ≤ l') (hs : s ≤ s') : SB l s ≤ SB l' s' := by
  unfold SB; exact Nat.mul_le_mul (by omega) (by omega)

theorem vM_outputs_ex (z : List Bool) :
    ∃ k, k ≤ 2 * z.length ^ 2 + 14 * z.length + 12 ∧
      VF^[k] (some (initList vM.toFin z)) = some (haltList vM.toFin [chkPair z]) := by
  obtain ⟨kp, v4, S4, hkp, p0, p1, p2, p3, p4, p5, pv, prun⟩ := v_prepare z
  obtain ⟨ks, hks, hrun⟩ := v_scan (decWAux z) (dec z).length (dec z) [] (decWAux z) false v4 S4 rfl
    p0 p1 p2 p3 p4 p5 pv (by intro i; simp)
  have hdz := dec_length_le z
  have hW := decWAux_length_le z
  have hSB : SB (dec z).length (([] : List Bool).length + (decWAux z).length) ≤ SB z.length z.length :=
    SB_le hdz (by simp; omega)
  have hfinal : (⟨none, (none, none, false),
      fin (scan (decWAux z) ([] : List Bool).length false (dec z))⟩ : VCfg) =
      haltList vM.toFin [chkPair z] := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      refine Eq.trans ?_ (btm_halt_stk vM [chkPair z] k).symm
      rfl
  refine ⟨ks + kp, ?_, ?_⟩
  · have : SB z.length z.length = 2 * z.length ^ 2 + 10 * z.length + 8 := by
      unfold SB; ring
    nlinarith
  · have := v_trans prun hrun
    rw [hfinal] at this
    exact this

/-- The machine run, packaged as Mathlib's `TM2OutputsInTime`. -/
noncomputable def vM_outputs (z : List Bool) :
    TM2OutputsInTime vM.toFin z (some [chkPair z])
      ((Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 12 :
        Polynomial ℕ).eval z.length) :=
  ⟨⟨Classical.choose (vM_outputs_ex z), (Classical.choose_spec (vM_outputs_ex z)).2⟩,
    by
      have h := (Classical.choose_spec (vM_outputs_ex z)).1
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X] using h⟩

/-- The checking relation is polynomial-time decidable by a bit-stack machine. -/
theorem InPB_chkPair : InPB {z : List Bool | chkPair z = true} := by
  refine ⟨vM, Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 12, ?_⟩
  intro z
  have heq : @decide (z ∈ {z : List Bool | chkPair z = true}) (Classical.propDecidable _) = chkPair z := by
    cases h : chkPair z <;> simp [h]
  rw [heq]
  exact ⟨vM_outputs z⟩

/-- **SAT ∈ NP** (our bit encoding, bit-stack TM2 model). -/
theorem SATB_in_NPB : InNPB SATB := by
  refine ⟨{z : List Bool | chkPair z = true}, Polynomial.X + 1, InPB_chkPair, ?_⟩
  intro x
  rw [SATB_iff_chkPair]
  simp [Polynomial.eval_add]
