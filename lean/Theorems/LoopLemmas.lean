import Mathlib
import Theorems.TMSeq
open Turing Turing.TM2 Turing.TM2.Stmt

/-! # Generic loop lemmas for bit-stack TM2 machines.
A machine state `σ` carries a *register* (`reg`/`set`) holding the last popped symbol.
`loop_move`: a label that pops stack `a` into the register and pushes it on stack `b`, until `a` is
empty, runs for `|a| + 1` steps, moves the contents of `a` onto `b` (reversing), and leaves the
register `none`. `loop_clear`: same without the push (discards `a`). -/

section
variable (M : BTM) (l n : M.Λ) (a b : M.K)
  (reg : M.σ → Option Bool) (set : M.σ → Option Bool → M.σ)

theorem loop_move (hab : a ≠ b)
    (h2 : ∀ v o o', set (set v o) o' = set v o') (h1 : ∀ v o, reg (set v o) = o)
    (hm : M.m l = pop a (fun v o => set v o)
      (branch (fun v => (reg v).isNone) (goto fun _ => n)
        (push b (fun v => (reg v).getD false) (goto fun _ => l)))) :
    ∀ (xs : List Bool) (v : M.σ) (S : M.K → List Bool), S a = xs →
      ∃ S' : M.K → List Bool, S' a = [] ∧ S' b = xs.reverse ++ S b ∧
        (∀ k, k ≠ a → k ≠ b → S' k = S k) ∧
        (flip bind M.toFin.step)^[xs.length + 1] (some ⟨some l, v, S⟩) =
          some ⟨some n, set v none, S'⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro v S hS
    refine ⟨Function.update S a [], by simp, by simp [Function.update_of_ne hab.symm], ?_, ?_⟩
    · intro k hk _; simp [Function.update_of_ne hk]
    · rw [List.length_nil, zero_add, Function.iterate_one]
      show some (stepAux (M.m l) v S) = _
      rw [hm]
      simp [stepAux, hS, h1]
      rfl
  | cons x r ih =>
    intro v S hS
    have hstep : (flip bind M.toFin.step) (some ⟨some l, v, S⟩) =
        some ⟨some l, set v (some x), Function.update (Function.update S a r) b (x :: S b)⟩ := by
      have hb : Function.update S a r b = S b := Function.update_of_ne hab.symm _ _
      show some (stepAux (M.m l) v S) = _
      rw [hm]
      simp [stepAux, hS, h1, hb]
      rfl
    obtain ⟨S', e1, e2, e3, hrun⟩ := ih (set v (some x))
      (Function.update (Function.update S a r) b (x :: S b)) (by simp [Function.update_of_ne hab])
    refine ⟨S', e1, ?_, ?_, ?_⟩
    · rw [e2]; simp [Function.update_of_ne hab.symm, List.reverse_cons, List.append_assoc]
    · intro k hk1 hk2
      rw [e3 k hk1 hk2]; simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
    · rw [List.length_cons, Function.iterate_succ_apply, hstep]
      rw [h2] at hrun
      exact hrun

theorem loop_clear
    (h2 : ∀ v o o', set (set v o) o' = set v o') (h1 : ∀ v o, reg (set v o) = o)
    (hm : M.m l = pop a (fun v o => set v o)
      (branch (fun v => (reg v).isNone) (goto fun _ => n) (goto fun _ => l))) :
    ∀ (xs : List Bool) (v : M.σ) (S : M.K → List Bool), S a = xs →
      ∃ S' : M.K → List Bool, S' a = [] ∧ (∀ k, k ≠ a → S' k = S k) ∧
        (flip bind M.toFin.step)^[xs.length + 1] (some ⟨some l, v, S⟩) =
          some ⟨some n, set v none, S'⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro v S hS
    refine ⟨Function.update S a [], by simp, ?_, ?_⟩
    · intro k hk; simp [Function.update_of_ne hk]
    · rw [List.length_nil, zero_add, Function.iterate_one]
      show some (stepAux (M.m l) v S) = _
      rw [hm]
      simp [stepAux, hS, h1]
      rfl
  | cons x r ih =>
    intro v S hS
    have hstep : (flip bind M.toFin.step) (some ⟨some l, v, S⟩) =
        some ⟨some l, set v (some x), Function.update S a r⟩ := by
      show some (stepAux (M.m l) v S) = _
      rw [hm]
      simp [stepAux, hS, h1]
      rfl
    obtain ⟨S', e1, e3, hrun⟩ := ih (set v (some x)) (Function.update S a r) (by simp)
    refine ⟨S', e1, ?_, ?_⟩
    · intro k hk; rw [e3 k hk]; simp [Function.update_of_ne hk]
    · rw [List.length_cons, Function.iterate_succ_apply, hstep]
      rw [h2] at hrun
      exact hrun
end
