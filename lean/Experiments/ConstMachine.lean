import Mathlib
open Turing Turing.TM2.Stmt

/-! Probe: how hard is it to build and verify ONE non-identity TM2 machine in Mathlib's model?
Machine: clears the input stack, then outputs the single bit `false`. -/

def constFalse : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := pop () (fun _ o => o) (branch (fun v => v.isNone) (push () (fun _ => false) halt) (goto fun _ => ()))

theorem constFalse_step (v : Option Bool) (S : ∀ k : Unit, List Bool) :
    constFalse.step ⟨some (), v, S⟩ =
      some (Turing.TM2.stepAux (constFalse.m ()) v S) := rfl

theorem constFalse_run : ∀ (l : List Bool) (v : Option Bool) (S : ∀ k : Unit, List Bool), S () = l →
    (flip bind constFalse.step)^[l.length + 1] (some ⟨some (), v, S⟩) =
      some (⟨none, none, fun _ => [false]⟩ : constFalse.Cfg) := by
  intro l
  induction l with
  | nil =>
    intro v S hS
    show constFalse.step ⟨some (), v, S⟩ = _
    rw [constFalse_step]
    congr 1
    simp only [constFalse, Turing.TM2.stepAux, hS, List.head?_nil, Option.isNone_none,
      Bool.cond_true, List.tail_nil]
    all_goals (try congr 1)
    all_goals (funext k; cases k; simp)
  | cons b l ih =>
    intro v S hS
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : (flip bind constFalse.step) (some ⟨some (), v, S⟩) =
        some (⟨some (), some b, fun _ => l⟩ : constFalse.Cfg) := by
      show constFalse.step ⟨some (), v, S⟩ = _
      rw [constFalse_step]
      congr 1
      simp only [constFalse, Turing.TM2.stepAux, hS, List.head?_cons, Option.isNone_some,
        Bool.cond_false, List.tail_cons]
      congr 2
      funext k; cases k; simp
    rw [h1]
    exact ih _ _ rfl
