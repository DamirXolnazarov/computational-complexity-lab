import Mathlib
import Theorems.PsubNP
open Turing Turing.TM2 Turing.TM2.Stmt
open scoped Classical

/-! # Non-vacuity check for `InPB`: the empty language is in `InPB`, witnessed by a concrete machine
that clears its input stack and outputs `false`. (Shows the definition is satisfiable, not just a
tautology-in-disguise.) -/

@[reducible] def bcf : BTM where
  K := Unit
  k0 := ()
  k1 := ()
  Λ := Unit
  main := ()
  σ := Option Bool
  init := none
  m _ := pop () (fun _ o => o) (branch (fun v => v.isNone) (push () (fun _ => false) halt) (goto fun _ => ()))

theorem bcf_run : ∀ (l : List Bool) (v : Option Bool) (S : Unit → List Bool), S () = l →
    (flip bind bcf.toFin.step)^[l.length + 1] (some ⟨some (), v, S⟩) =
      some (⟨none, none, fun _ => [false]⟩ : Cfg (fun _ : Unit => Bool) Unit (Option Bool)) := by
  intro l
  induction l with
  | nil =>
    intro v S hS
    rw [List.length_nil, zero_add, Function.iterate_one]
    show some (stepAux (bcf.m ()) v S) = _
    simp [bcf, stepAux, hS]
    all_goals (try congr 1)
    all_goals (funext k; cases k; simp)
  | cons b l ih =>
    intro v S hS
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : (flip bind bcf.toFin.step) (some ⟨some (), v, S⟩) =
        some (⟨some (), some b, fun _ => l⟩ : Cfg (fun _ : Unit => Bool) Unit (Option Bool)) := by
      show some (stepAux (bcf.m ()) v S) = _
      simp [bcf, stepAux, hS]
      congr 2
      funext k; cases k; simp
    rw [h1]
    exact ih _ _ rfl

theorem InPB_empty : InPB (∅ : Set (List Bool)) := by
  refine ⟨bcf, Polynomial.X + 1, ?_⟩
  intro x
  refine ⟨⟨⟨x.length + 1, ?_⟩, by simp⟩⟩
  have hinit : initList bcf.toFin x = (⟨some (), none, (initList bcf.toFin x).stk⟩ :
      Cfg (fun _ : Unit => Bool) Unit (Option Bool)) := rfl
  have hS : (initList bcf.toFin x).stk () = x := by simp [btm_init_stk]
  have hd : @decide (x ∈ (∅ : Set (List Bool))) (Classical.propDecidable _) = false := by
    simp
  rw [hd, Option.map_some, hinit, bcf_run x none _ hS]
  all_goals (try congr 1)
  all_goals (apply cfg_ext <;> first | rfl | (intro k; cases k; simp [btm_halt_stk, bcf]))
