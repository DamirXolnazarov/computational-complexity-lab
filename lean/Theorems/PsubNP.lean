import Mathlib
import Theorems.PairDecoder
open Turing Turing.TM2 Turing.TM2.Stmt
open scoped Classical

/-! # P ⊆ NP at the Turing-machine level (bit-stack TM2 machines, Mathlib's `TM2OutputsInTime`)

`InPB L`: some bit-stack machine, on every input x, halts with output `[decide (x ∈ L)]` in at most
`p.eval |x|` steps for a polynomial `p ∈ ℕ[X]`.
`InNPB L`: polynomial-time verifier `R` and polynomial witness-length bound.
CAVEAT: the model is bit-stack TM2 machines (all stacks hold `Bool`), a standard but not the only
convention; equivalence with arbitrary-alphabet machines is not proved here. -/

def InPB (L : Set (List Bool)) : Prop :=
  ∃ (M : BTM) (p : Polynomial ℕ), ∀ x : List Bool,
    Nonempty (TM2OutputsInTime M.toFin x (some [decide (x ∈ L)]) (p.eval x.length))

def InNPB (L : Set (List Bool)) : Prop :=
  ∃ (R : Set (List Bool)) (p : Polynomial ℕ), InPB R ∧
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ pairEnc x w ∈ R

/-- `Polynomial.eval` over ℕ is monotone. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem dec_length_le (z : List Bool) : (dec z).length ≤ z.length := by
  have := decLoop_length z []
  simp [dec] at this ⊢
  exact this

/-- Weaken the time bound of a machine run. -/
def TM2OutputsInTime.weaken {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {l' : Option (List (tm.Γ tm.k₁))}
    {m m' : ℕ} (h : TM2OutputsInTime tm l l' m) (hle : m ≤ m') : TM2OutputsInTime tm l l' m' :=
  ⟨⟨h.steps, h.evals_in_steps⟩, le_trans h.steps_le_m hle⟩

/-- **P ⊆ NP** (bit-stack TM2 model). -/
theorem PsubNP_B (L : Set (List Bool)) (hL : InPB L) : InNPB L := by
  obtain ⟨M, p, hM⟩ := hL
  refine ⟨{z | dec z ∈ L}, 0, ?_, ?_⟩
  · refine ⟨seqM decM M, p + Polynomial.C 5 * Polynomial.X + Polynomial.C 5, ?_⟩
    intro z
    obtain ⟨hM'⟩ := hM (dec z)
    have hcomp := seqM_outputs decM M z (dec z) [decide (dec z ∈ L)] (3 * z.length + 3)
      (p.eval (dec z).length) (decM_outputs z) hM'
    have hle : 3 * z.length + 3 + (2 * (dec z).length + 2) + p.eval (dec z).length ≤
        (p + Polynomial.C 5 * Polynomial.X + Polynomial.C 5).eval z.length := by
      have h1 := dec_length_le z
      have h2 := poly_eval_mono p h1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    exact ⟨TM2OutputsInTime.weaken hcomp hle⟩
  · intro x
    constructor
    · intro hx
      exact ⟨[], by simp, by simpa [dec_pairEnc] using hx⟩
    · rintro ⟨w, -, hw⟩
      simpa [dec_pairEnc] using hw
