import Mathlib
import Theorems.TMSeq
open Turing Turing.TM2 Turing.TM2.Stmt

/-! # Output length ≤ input length + C · time, for bit-stack TM2 machines.
`pushCount q` = number of `push` nodes in the statement tree (a safe over-count of pushes in one run
of the block). `totalSize S` = total number of symbols on all stacks. -/

section
variable {K : Type} [DecidableEq K] [Fintype K] {Λ σ : Type}

/-- Number of push nodes in a statement tree. -/
def pushCount : Stmt (fun _ : K => Bool) Λ σ → ℕ
  | push _ _ q => pushCount q + 1
  | peek _ _ q => pushCount q
  | pop _ _ q => pushCount q
  | load _ q => pushCount q
  | branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | goto _ => 0
  | halt => 0

/-- Total number of symbols on all stacks. -/
def totalSize (S : K → List Bool) : ℕ := ∑ k, (S k).length

theorem totalSize_update (S : K → List Bool) (k : K) (l : List Bool) :
    totalSize (Function.update S k l) + (S k).length = totalSize S + l.length := by
  unfold totalSize
  have h1 := Finset.sum_update_of_mem (Finset.mem_univ k) (fun j => (S j).length) l.length
  have h2 : ∀ j, (Function.update S k l j).length = Function.update (fun j => (S j).length) k l.length j := by
    intro j; by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp only [h2]
  rw [h1]
  have h3 := Finset.add_sum_erase Finset.univ (fun j => (S j).length) (Finset.mem_univ k)
  have h4 : (Finset.univ \ {k} : Finset K) = Finset.univ.erase k := by
    ext j; simp
  rw [h4]
  omega

theorem stepAux_totalSize (q : Stmt (fun _ : K => Bool) Λ σ) :
    ∀ (v : σ) (S : K → List Bool), totalSize (stepAux q v S).stk ≤ totalSize S + pushCount q := by
  induction q with
  | push k f q ih =>
    intro v S
    have h := ih v (Function.update S k (f v :: S k))
    have h2 := totalSize_update S k (f v :: S k)
    simp only [stepAux, pushCount]
    simp at h2
    omega
  | peek k f q ih => intro v S; simpa [stepAux, pushCount] using ih _ S
  | pop k f q ih =>
    intro v S
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := totalSize_update S k (S k).tail
    simp only [stepAux, pushCount]
    simp at h2
    omega
  | load a q ih => intro v S; simpa [stepAux, pushCount] using ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [stepAux, pushCount]
    cases p v
    · simpa using le_trans (ih₂ v S) (by omega)
    · simpa using le_trans (ih₁ v S) (by omega)
  | goto f => intro v S; simp [stepAux, pushCount]
  | halt => intro v S; simp [stepAux, pushCount]
end

/-- Maximum push count over all labels of a bit-stack machine. -/
def BTM.C (M : BTM) : ℕ := Finset.univ.sup fun l : M.Λ => pushCount (M.m l)

theorem BTM_step_totalSize (M : BTM) (c c' : Cfg (fun _ : M.K => Bool) M.Λ M.σ)
    (h : M.toFin.step c = some c') : totalSize c'.stk ≤ totalSize c.stk + M.C := by
  obtain ⟨cl, cv, cs⟩ := c
  cases cl with
  | none => simp [BTM.toFin, Turing.TM2.step] at h
  | some l =>
    have h' : some (stepAux (M.m l) cv cs) = some c' := h
    have := Option.some.inj h'
    subst this
    refine le_trans (stepAux_totalSize (M.m l) cv cs) ?_
    have : pushCount (M.m l) ≤ M.C := Finset.le_sup (f := fun l : M.Λ => pushCount (M.m l)) (Finset.mem_univ l)
    simp only
    omega

theorem BTM_iter_totalSize (M : BTM) : ∀ (n : ℕ) (c c' : Cfg (fun _ : M.K => Bool) M.Λ M.σ),
    (flip bind M.toFin.step)^[n] (some c) = some c' → totalSize c'.stk ≤ totalSize c.stk + M.C * n := by
  intro n
  induction n with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero, id_eq] at h
    have := Option.some.inj h
    subst this
    simp
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h
    cases hc : M.toFin.step c with
    | none =>
      have h2 : (flip bind M.toFin.step) (some c) = none := hc
      rw [h2] at h
      have hfix : ∀ k, (flip bind M.toFin.step)^[k] (none : Option _) = none :=
        fun k => Function.iterate_fixed rfl k
      rw [hfix] at h
      cases h
    | some c1 =>
      have h2 : (flip bind M.toFin.step) (some c) = some c1 := hc
      rw [h2] at h
      have h3 := ih c1 c' h
      have h4 := BTM_step_totalSize M c c1 hc
      rw [Nat.mul_succ]
      omega

theorem totalSize_init (M : BTM) (x : List Bool) : totalSize (initList M.toFin x).stk = x.length := by
  unfold totalSize
  simp only [btm_init_stk, apply_ite List.length, List.length_nil]
  simp

theorem totalSize_halt (M : BTM) (y : List Bool) : totalSize (haltList M.toFin y).stk = y.length := by
  unfold totalSize
  simp only [btm_halt_stk, apply_ite List.length, List.length_nil]
  simp

/-- Output length ≤ input length + C · time. -/
theorem BTM_output_length (M : BTM) (x y : List Bool) (t : ℕ)
    (h : TM2OutputsInTime M.toFin x (some y) t) : y.length ≤ x.length + M.C * t := by
  have e : (flip bind M.toFin.step)^[h.steps] (some (initList M.toFin x)) = some (haltList M.toFin y) :=
    h.evals_in_steps
  have h1 := BTM_iter_totalSize M h.steps _ _ e
  rw [totalSize_init, totalSize_halt] at h1
  have h2 : M.C * h.steps ≤ M.C * t := Nat.mul_le_mul_left _ h.steps_le_m
  omega
