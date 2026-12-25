import Mathlib
import Theorems.PsubNP
import Theorems.OutputBound
open Turing Turing.TM2 Turing.TM2.Stmt
open scoped Classical

/-! # Polynomial-time functions, their composition, and Karp reductions (bit-stack TM2 model). -/

/-- `f` is computable in polynomial time by a bit-stack machine. -/
def FPB (f : List Bool → List Bool) : Prop :=
  ∃ (M : BTM) (p : Polynomial ℕ), ∀ x : List Bool,
    Nonempty (TM2OutputsInTime M.toFin x (some (f x)) (p.eval x.length))

theorem InPB_iff_FPB (L : Set (List Bool)) : InPB L ↔ FPB (fun x => [decide (x ∈ L)]) := Iff.rfl

/-- Polynomial-time functions are closed under composition. -/
theorem FPB_comp {f g : List Bool → List Bool} (hf : FPB f) (hg : FPB g) : FPB (g ∘ f) := by
  obtain ⟨Mf, pf, hf⟩ := hf
  obtain ⟨Mg, pg, hg⟩ := hg
  let qf : Polynomial ℕ := Polynomial.X + Polynomial.C Mf.C * pf
  refine ⟨seqM Mf Mg,
    pf + Polynomial.C 2 * qf + Polynomial.C 2 + pg.comp qf, ?_⟩
  intro x
  obtain ⟨h1⟩ := hf x
  obtain ⟨h2⟩ := hg (f x)
  have hlen : (f x).length ≤ qf.eval x.length := by
    have := BTM_output_length Mf x (f x) _ h1
    simp only [qf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact this
  have hcomp := seqM_outputs Mf Mg x (f x) (g (f x)) (pf.eval x.length) (pg.eval (f x).length) h1 h2
  have hmono := poly_eval_mono pg hlen
  have hle : pf.eval x.length + (2 * (f x).length + 2) + pg.eval (f x).length ≤
      (pf + Polynomial.C 2 * qf + Polynomial.C 2 + pg.comp qf).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
    omega
  exact ⟨TM2OutputsInTime.weaken hcomp hle⟩

/-- Karp (many-one polynomial-time) reduction. -/
def Karp (L₁ L₂ : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, FPB f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

theorem Karp_trans {A B C : Set (List Bool)} (h₁ : Karp A B) (h₂ : Karp B C) : Karp A C := by
  obtain ⟨f, hf, hfA⟩ := h₁
  obtain ⟨g, hg, hgB⟩ := h₂
  exact ⟨g ∘ f, FPB_comp hf hg, fun x => (hfA x).trans (hgB (f x))⟩

/-- P is closed under Karp reductions (downward). -/
theorem InPB_of_Karp {A B : Set (List Bool)} (h : Karp A B) (hB : InPB B) : InPB A := by
  obtain ⟨f, hf, hAB⟩ := h
  have := FPB_comp hf ((InPB_iff_FPB B).mp hB)
  rw [InPB_iff_FPB]
  convert this using 1
  funext x
  simp only [Function.comp]
  have : (x ∈ A) ↔ (f x ∈ B) := hAB x
  simp [this]

/-- `L` is NP-hard: every NP language Karp-reduces to it. -/
def NPHardB (L : Set (List Bool)) : Prop := ∀ L' : Set (List Bool), InNPB L' → Karp L' L

/-- `L` is NP-complete (bit-stack TM2 model). -/
def NPCompleteB (L : Set (List Bool)) : Prop := InNPB L ∧ NPHardB L

/-- The question, in this model: every NP language is in P. We assert nothing about its truth. -/
def PeqNPB : Prop := ∀ L : Set (List Bool), InNPB L → InPB L

/-- **If some NP-hard language is in P, then P = NP.** (Standard; here machine-checked.) -/
theorem PeqNPB_of_NPHard_in_P {L : Set (List Bool)} (hL : NPHardB L) (hP : InPB L) : PeqNPB :=
  fun L' hL' => InPB_of_Karp (hL L' hL') hP

/-- Combined with `P ⊆ NP`: for an NP-complete language, being in P is equivalent to `P = NP`. -/
theorem NPCompleteB_in_P_iff {L : Set (List Bool)} (hL : NPCompleteB L) :
    InPB L ↔ PeqNPB :=
  ⟨PeqNPB_of_NPHard_in_P hL.2, fun h => h L hL.1⟩
