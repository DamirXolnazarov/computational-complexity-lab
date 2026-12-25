import Mathlib
open Turing Turing.TM2 Turing.TM2.Stmt

/-! # Sequential composition of Bool-stack TM2 machines — phase-1 lifting.
Stack index of the composite: `K1 ⊕ K2 ⊕ Unit` (M1's stacks, M2's stacks, one temp stack).
State of the composite: `σ1 × σ2 × Option Bool` (the last component carries a popped symbol during transfer).
Labels: `Λ1 ⊕ Λ2 ⊕ Fin 2` (the `Fin 2` labels are the transfer loops). -/

section
variable {K1 Λ1 σ1 K2 Λ2 σ2 : Type} [DecidableEq K1] [DecidableEq K2]

/-- Composite stack index type. -/
abbrev SK (K1 K2 : Type) := K1 ⊕ K2 ⊕ Unit
/-- Composite label type. -/
abbrev SΛ (Λ1 Λ2 : Type) := Λ1 ⊕ Λ2 ⊕ Fin 2
/-- Composite state type. -/
abbrev Sσ (σ1 σ2 : Type) := σ1 × σ2 × Option Bool

/-- Lift an M1 statement into the composite: stacks `inl`, state first component, `halt ↦ goto xfer0`. -/
def lift1 :
    Stmt (fun _ : K1 => Bool) Λ1 σ1 → Stmt (fun _ : SK K1 K2 => Bool) (SΛ Λ1 Λ2) (Sσ σ1 σ2)
  | push k f q => push (Sum.inl k) (fun v => f v.1) (lift1 q)
  | peek k f q => peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | pop k f q => pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | load a q => load (fun v => (a v.1, v.2)) (lift1 q)
  | branch p q₁ q₂ => branch (fun v => p v.1) (lift1 q₁) (lift1 q₂)
  | goto f => goto (fun v => Sum.inl (f v.1))
  | halt => goto (fun _ => Sum.inr (Sum.inr 0))

/-- Embed M1's stacks into the composite (M2 and temp stacks empty). -/
def embStk (S : K1 → List Bool) : SK K1 K2 → List Bool
  | Sum.inl k => S k
  | Sum.inr _ => []

/-- Embed an M1 configuration; a halted M1 (`l = none`) becomes "at transfer start". -/
def embCfg (v2 : σ2) (o : Option Bool) (c : Cfg (fun _ : K1 => Bool) Λ1 σ1) :
    Cfg (fun _ : SK K1 K2 => Bool) (SΛ Λ1 Λ2) (Sσ σ1 σ2) :=
  ⟨match c.l with
    | some l => some (Sum.inl l)
    | none => some (Sum.inr (Sum.inr 0)),
   (c.var, v2, o), embStk c.stk⟩

theorem embStk_update (S : K1 → List Bool) (k : K1) (a : List Bool) :
    embStk (K2 := K2) (Function.update S k a) = Function.update (embStk S) (Sum.inl k) a := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = k
    · subst h; simp [embStk]
    · simp [embStk, Function.update_of_ne h, Function.update_of_ne (show (Sum.inl j : SK K1 K2) ≠ Sum.inl k by simpa using h)]
  | inr j => simp [embStk, Function.update_of_ne (show (Sum.inr j : SK K1 K2) ≠ Sum.inl k by simp)]

/-- Key simulation lemma: running a lifted statement = running the original, then embedding. -/
theorem lift1_stepAux (q : Stmt (fun _ : K1 => Bool) Λ1 σ1) (v : σ1) (v2 : σ2)
    (o : Option Bool) (S : K1 → List Bool) :
    stepAux (lift1 (K2 := K2) (Λ2 := Λ2) (σ2 := σ2) q) (v, v2, o) (embStk S) =
      embCfg v2 o (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [lift1, stepAux]; rw [← embStk_update]; exact ih _ _
  | peek k f q ih => simp only [lift1, stepAux, embStk]; exact ih _ _
  | pop k f q ih =>
    simp only [lift1, stepAux, embStk]
    rw [← embStk_update]; exact ih _ _
  | load a q ih => simp only [lift1, stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ => cases h : p v <;> simp [lift1, stepAux, h, ih₁, ih₂]
  | goto f => simp [lift1, stepAux, embCfg, embStk]
  | halt => simp [lift1, stepAux, embCfg, embStk]

/-! ## Phase 2: M2 inside the composite -/

/-- Lift an M2 statement: stacks `inr (inl _)`, state second component; `halt` stays `halt`. -/
def lift2 :
    Stmt (fun _ : K2 => Bool) Λ2 σ2 → Stmt (fun _ : SK K1 K2 => Bool) (SΛ Λ1 Λ2) (Sσ σ1 σ2)
  | push k f q => push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (lift2 q)
  | peek k f q => peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | pop k f q => pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | load a q => load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | branch p q₁ q₂ => branch (fun v => p v.2.1) (lift2 q₁) (lift2 q₂)
  | goto f => goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | halt => halt

/-- Embed M2's stacks (M1 and temp stacks empty). -/
def embStk2 (S : K2 → List Bool) : SK K1 K2 → List Bool
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) => S k
  | Sum.inr (Sum.inr _) => []

/-- Embed an M2 configuration. -/
def embCfg2 (v1 : σ1) (o : Option Bool) (c : Cfg (fun _ : K2 => Bool) Λ2 σ2) :
    Cfg (fun _ : SK K1 K2 => Bool) (SΛ Λ1 Λ2) (Sσ σ1 σ2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (v1, c.var, o), embStk2 c.stk⟩

theorem embStk2_update (S : K2 → List Bool) (k : K2) (a : List Bool) :
    embStk2 (K1 := K1) (Function.update S k a) =
      Function.update (embStk2 S) (Sum.inr (Sum.inl k)) a := by
  funext j
  rcases j with j | j | j
  · simp [embStk2, Function.update_of_ne (show (Sum.inl j : SK K1 K2) ≠ Sum.inr (Sum.inl k) by simp)]
  · by_cases h : j = k
    · subst h; simp [embStk2]
    · simp [embStk2, Function.update_of_ne h,
        Function.update_of_ne (show (Sum.inr (Sum.inl j) : SK K1 K2) ≠ Sum.inr (Sum.inl k) by simpa using h)]
  · simp [embStk2, Function.update_of_ne (show (Sum.inr (Sum.inr j) : SK K1 K2) ≠ Sum.inr (Sum.inl k) by simp)]

theorem lift2_stepAux (q : Stmt (fun _ : K2 => Bool) Λ2 σ2) (v1 : σ1) (v : σ2)
    (o : Option Bool) (S : K2 → List Bool) :
    stepAux (lift2 (K1 := K1) (Λ1 := Λ1) (σ1 := σ1) q) (v1, v, o) (embStk2 S) =
      embCfg2 v1 o (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [lift2, stepAux]; rw [← embStk2_update]; exact ih _ _
  | peek k f q ih => simp only [lift2, stepAux, embStk2]; exact ih _ _
  | pop k f q ih =>
    simp only [lift2, stepAux, embStk2]
    rw [← embStk2_update]; exact ih _ _
  | load a q ih => simp only [lift2, stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ => cases h : p v <;> simp [lift2, stepAux, h, ih₁, ih₂]
  | goto f => simp [lift2, stepAux, embCfg2, embStk2]
  | halt => simp [lift2, stepAux, embCfg2, embStk2]
end

/-! ## Bool-stack machines and the composite -/

/-- A TM2 machine all of whose stacks hold `Bool` (enough for bit-string P/NP). -/
structure BTM where
  K : Type
  [dK : DecidableEq K]
  [fK : Fintype K]
  k0 : K
  k1 : K
  Λ : Type
  [fΛ : Fintype Λ]
  main : Λ
  σ : Type
  [fσ : Fintype σ]
  init : σ
  m : Λ → Stmt (fun _ : K => Bool) Λ σ

attribute [instance] BTM.dK BTM.fK BTM.fΛ BTM.fσ

/-- Forget to Mathlib's `FinTM2`. -/
@[reducible] def BTM.toFin (M : BTM) : FinTM2 where
  K := M.K
  k₀ := M.k0
  k₁ := M.k1
  Γ _ := Bool
  Λ := M.Λ
  main := M.main
  σ := M.σ
  initialState := M.init
  m := M.m

section
variable (M1 M2 : BTM)

/-- Transfer loop 1: move M1's output stack onto the temp stack (reverses order). -/
def xfer0 : Stmt (fun _ : SK M1.K M2.K => Bool) (SΛ M1.Λ M2.Λ) (Sσ M1.σ M2.σ) :=
  pop (Sum.inl M1.k1) (fun v o => (v.1, v.2.1, o))
    (branch (fun v => v.2.2.isNone)
      (goto fun _ => Sum.inr (Sum.inr 1))
      (push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false)
        (goto fun _ => Sum.inr (Sum.inr 0))))

/-- Transfer loop 2: move the temp stack onto M2's input stack (restores order), then start M2. -/
def xfer1 : Stmt (fun _ : SK M1.K M2.K => Bool) (SΛ M1.Λ M2.Λ) (Sσ M1.σ M2.σ) :=
  pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o))
    (branch (fun v => v.2.2.isNone)
      (goto fun _ => Sum.inr (Sum.inl M2.main))
      (push (Sum.inr (Sum.inl M2.k0)) (fun v => v.2.2.getD false)
        (goto fun _ => Sum.inr (Sum.inr 1))))

/-- Sequential composition: run M1, move its output to M2's input, run M2. -/
@[reducible] def seqM : BTM where
  K := SK M1.K M2.K
  k0 := Sum.inl M1.k0
  k1 := Sum.inr (Sum.inl M2.k1)
  Λ := SΛ M1.Λ M2.Λ
  main := Sum.inl M1.main
  σ := Sσ M1.σ M2.σ
  init := (M1.init, M2.init, none)
  m
    | Sum.inl l => lift1 (M1.m l)
    | Sum.inr (Sum.inl l) => lift2 (M2.m l)
    | Sum.inr (Sum.inr 0) => xfer0 M1 M2
    | Sum.inr (Sum.inr 1) => xfer1 M1 M2

/-- One step of the composite from an embedded running M1 configuration. -/
theorem seqM_step_phase1 (v2 : M2.σ) (o : Option Bool) (c : Cfg (fun _ : M1.K => Bool) M1.Λ M1.σ)
    (l : M1.Λ) (hl : c.l = some l) :
    (seqM M1 M2).toFin.step (embCfg v2 o c) = some (embCfg v2 o (stepAux (M1.m l) c.var c.stk)) := by
  obtain ⟨cl, cv, cs⟩ := c
  simp only at hl; subst hl
  show some (stepAux (lift1 (M1.m l)) (cv, v2, o) (embStk cs)) = _
  exact congrArg some (lift1_stepAux (K2 := M2.K) (Λ2 := M2.Λ) (σ2 := M2.σ) (M1.m l) cv v2 o cs)

/-- Multi-step phase-1 simulation. -/
theorem seqM_run_phase1 (v2 : M2.σ) (o : Option Bool) :
    ∀ (n : ℕ) (c c' : Cfg (fun _ : M1.K => Bool) M1.Λ M1.σ),
      (flip bind M1.toFin.step)^[n] (some c) = some c' →
      (flip bind (seqM M1 M2).toFin.step)^[n] (some (embCfg v2 o c)) = some (embCfg v2 o c') := by
  intro n
  induction n with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero, id_eq] at h ⊢
    have := Option.some.inj h
    subst this
    rfl
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    cases hl : c.l with
    | none =>
      have : M1.toFin.step c = none := by
        obtain ⟨cl, cv, cs⟩ := c; simp only at hl; subst hl; rfl
      have h2 : (flip bind M1.toFin.step) (some c) = none := this
      rw [h2] at h
      have hfix : ∀ k, (flip bind M1.toFin.step)^[k] (none : Option _) = none :=
        fun k => Function.iterate_fixed rfl k
      rw [hfix] at h
      cases h
    | some l =>
      have h1 : M1.toFin.step c = some (stepAux (M1.m l) c.var c.stk) := by
        obtain ⟨cl, cv, cs⟩ := c; simp only at hl; subst hl; rfl
      have h2 : (flip bind M1.toFin.step) (some c) = some (stepAux (M1.m l) c.var c.stk) := h1
      rw [h2] at h
      have h3 : (flip bind (seqM M1 M2).toFin.step) (some (embCfg v2 o c)) =
          some (embCfg v2 o (stepAux (M1.m l) c.var c.stk)) := seqM_step_phase1 M1 M2 v2 o c l hl
      rw [h3]
      exact ih _ _ h

/-! ## Transfer loops: single steps -/

abbrev XS (M1 M2 : BTM) := SK M1.K M2.K → List Bool
abbrev tmpIdx (M1 M2 : BTM) : SK M1.K M2.K := Sum.inr (Sum.inr ())

theorem xfer0_step_cons (v1 : M1.σ) (v2 : M2.σ) (o : Option Bool) (S : XS M1 M2) (b : Bool)
    (l : List Bool) (hS : S (Sum.inl M1.k1) = b :: l) :
    (seqM M1 M2).toFin.step ⟨some (Sum.inr (Sum.inr 0)), (v1, v2, o), S⟩ =
      some ⟨some (Sum.inr (Sum.inr 0)), (v1, v2, some b),
        Function.update (Function.update S (Sum.inl M1.k1) l) (tmpIdx M1 M2) (b :: S (tmpIdx M1 M2))⟩ := by
  show some (stepAux (xfer0 M1 M2) (v1, v2, o) S) = _
  simp [xfer0, stepAux, hS, Function.update_of_ne]
  rfl

theorem xfer0_step_nil (v1 : M1.σ) (v2 : M2.σ) (o : Option Bool) (S : XS M1 M2)
    (hS : S (Sum.inl M1.k1) = []) :
    (seqM M1 M2).toFin.step ⟨some (Sum.inr (Sum.inr 0)), (v1, v2, o), S⟩ =
      some ⟨some (Sum.inr (Sum.inr 1)), (v1, v2, none), S⟩ := by
  show some (stepAux (xfer0 M1 M2) (v1, v2, o) S) = _
  simp [xfer0, stepAux, hS]
  have h := Function.update_eq_self (Sum.inl M1.k1 : SK M1.K M2.K) S
  rw [hS] at h
  rw [h]
  rfl

theorem xfer1_step_cons (v1 : M1.σ) (v2 : M2.σ) (o : Option Bool) (S : XS M1 M2) (b : Bool)
    (l : List Bool) (hS : S (tmpIdx M1 M2) = b :: l) :
    (seqM M1 M2).toFin.step ⟨some (Sum.inr (Sum.inr 1)), (v1, v2, o), S⟩ =
      some ⟨some (Sum.inr (Sum.inr 1)), (v1, v2, some b),
        Function.update (Function.update S (tmpIdx M1 M2) l) (Sum.inr (Sum.inl M2.k0))
          (b :: S (Sum.inr (Sum.inl M2.k0)))⟩ := by
  show some (stepAux (xfer1 M1 M2) (v1, v2, o) S) = _
  simp [xfer1, stepAux, hS, tmpIdx, Function.update_of_ne]
  rfl

theorem xfer1_step_nil (v1 : M1.σ) (v2 : M2.σ) (o : Option Bool) (S : XS M1 M2)
    (hS : S (tmpIdx M1 M2) = []) :
    (seqM M1 M2).toFin.step ⟨some (Sum.inr (Sum.inr 1)), (v1, v2, o), S⟩ =
      some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), S⟩ := by
  show some (stepAux (xfer1 M1 M2) (v1, v2, o) S) = _
  simp [xfer1, stepAux, hS, tmpIdx]
  have h := Function.update_eq_self (Sum.inr (Sum.inr ()) : SK M1.K M2.K) S
  rw [show S (Sum.inr (Sum.inr ())) = [] from hS] at h
  rw [h]
  rfl

/-! ## Transfer loops: multi-step -/

theorem xfer0_run (v1 : M1.σ) (v2 : M2.σ) :
    ∀ (l : List Bool) (o : Option Bool) (S : XS M1 M2), S (Sum.inl M1.k1) = l →
      (flip bind (seqM M1 M2).toFin.step)^[l.length + 1]
          (some ⟨some (Sum.inr (Sum.inr 0)), (v1, v2, o), S⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)), (v1, v2, none),
          Function.update (Function.update S (Sum.inl M1.k1) []) (tmpIdx M1 M2)
            (l.reverse ++ S (tmpIdx M1 M2))⟩ := by
  intro l
  induction l with
  | nil =>
    intro o S hS
    rw [List.length_nil, zero_add, Function.iterate_one]
    refine (xfer0_step_nil M1 M2 v1 v2 o S hS).trans ?_
    congr 2
    funext j
    by_cases h1 : j = Sum.inl M1.k1
    · subst h1; simp [hS, Function.update_apply]
    · by_cases h2 : j = tmpIdx M1 M2
      · subst h2; simp [Function.update_apply]
      · simp [Function.update_apply, h1, h2]
  | cons b l ih =>
    intro o S hS
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : (flip bind (seqM M1 M2).toFin.step) (some ⟨some (Sum.inr (Sum.inr 0)), (v1, v2, o), S⟩) =
        some ⟨some (Sum.inr (Sum.inr 0)), (v1, v2, some b),
          Function.update (Function.update S (Sum.inl M1.k1) l) (tmpIdx M1 M2)
            (b :: S (tmpIdx M1 M2))⟩ := xfer0_step_cons M1 M2 v1 v2 o S b l hS
    rw [h1]
    have hne : (Sum.inl M1.k1 : SK M1.K M2.K) ≠ tmpIdx M1 M2 := by simp [tmpIdx]
    refine (ih (some b) _ (by
      show (Function.update (Function.update S (Sum.inl M1.k1) l) (tmpIdx M1 M2)
        (b :: S (tmpIdx M1 M2)) : XS M1 M2) (Sum.inl M1.k1) = l
      simp [Function.update_apply, hne])).trans ?_
    congr 2
    funext j
    by_cases h1 : j = Sum.inl M1.k1
    · subst h1; simp [Function.update_apply, hne]
    · by_cases h2 : j = tmpIdx M1 M2
      · subst h2; simp [Function.update_apply, hne.symm, List.reverse_cons, List.append_assoc]
      · simp [Function.update_apply, h1, h2]

theorem xfer1_run (v1 : M1.σ) (v2 : M2.σ) :
    ∀ (t : List Bool) (o : Option Bool) (S : XS M1 M2), S (tmpIdx M1 M2) = t →
      (flip bind (seqM M1 M2).toFin.step)^[t.length + 1]
          (some ⟨some (Sum.inr (Sum.inr 1)), (v1, v2, o), S⟩) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none),
          Function.update (Function.update S (tmpIdx M1 M2) []) (Sum.inr (Sum.inl M2.k0))
            (t.reverse ++ S (Sum.inr (Sum.inl M2.k0)))⟩ := by
  intro t
  induction t with
  | nil =>
    intro o S hS
    rw [List.length_nil, zero_add, Function.iterate_one]
    refine (xfer1_step_nil M1 M2 v1 v2 o S hS).trans ?_
    congr 2
    funext j
    by_cases h1 : j = tmpIdx M1 M2
    · subst h1; simp [hS, Function.update_apply]
    · by_cases h2 : j = Sum.inr (Sum.inl M2.k0)
      · subst h2; simp [Function.update_apply]
      · simp [Function.update_apply, h1, h2]
  | cons b t ih =>
    intro o S hS
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : (flip bind (seqM M1 M2).toFin.step) (some ⟨some (Sum.inr (Sum.inr 1)), (v1, v2, o), S⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)), (v1, v2, some b),
          Function.update (Function.update S (tmpIdx M1 M2) t) (Sum.inr (Sum.inl M2.k0))
            (b :: S (Sum.inr (Sum.inl M2.k0)))⟩ := xfer1_step_cons M1 M2 v1 v2 o S b t hS
    rw [h1]
    have hne : (tmpIdx M1 M2 : SK M1.K M2.K) ≠ Sum.inr (Sum.inl M2.k0) := by simp [tmpIdx]
    refine (ih (some b) _ (by
      show (Function.update (Function.update S (tmpIdx M1 M2) t) (Sum.inr (Sum.inl M2.k0))
        (b :: S (Sum.inr (Sum.inl M2.k0))) : XS M1 M2) (tmpIdx M1 M2) = t
      simp [Function.update_apply, hne])).trans ?_
    congr 2
    funext j
    by_cases h1 : j = tmpIdx M1 M2
    · subst h1; simp [Function.update_apply, hne]
    · by_cases h2 : j = Sum.inr (Sum.inl M2.k0)
      · subst h2; simp [Function.update_apply, hne.symm, List.reverse_cons, List.append_assoc]
      · simp [Function.update_apply, h1, h2]

/-! ## Phase 2 simulation (M2 inside the composite) -/

theorem seqM_step_phase2 (v1 : M1.σ) (o : Option Bool) (c : Cfg (fun _ : M2.K => Bool) M2.Λ M2.σ)
    (l : M2.Λ) (hl : c.l = some l) :
    (seqM M1 M2).toFin.step (embCfg2 v1 o c) = some (embCfg2 v1 o (stepAux (M2.m l) c.var c.stk)) := by
  obtain ⟨cl, cv, cs⟩ := c
  simp only at hl; subst hl
  show some (stepAux (lift2 (M2.m l)) (v1, cv, o) (embStk2 cs)) = _
  exact congrArg some (lift2_stepAux (K1 := M1.K) (Λ1 := M1.Λ) (σ1 := M1.σ) (M2.m l) v1 cv o cs)

theorem seqM_run_phase2 (v1 : M1.σ) (o : Option Bool) :
    ∀ (n : ℕ) (c c' : Cfg (fun _ : M2.K => Bool) M2.Λ M2.σ),
      (flip bind M2.toFin.step)^[n] (some c) = some c' →
      (flip bind (seqM M1 M2).toFin.step)^[n] (some (embCfg2 v1 o c)) = some (embCfg2 v1 o c') := by
  intro n
  induction n with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero, id_eq] at h ⊢
    have := Option.some.inj h
    subst this
    rfl
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    cases hl : c.l with
    | none =>
      have : M2.toFin.step c = none := by
        obtain ⟨cl, cv, cs⟩ := c; simp only at hl; subst hl; rfl
      have h2 : (flip bind M2.toFin.step) (some c) = none := this
      rw [h2] at h
      have hfix : ∀ k, (flip bind M2.toFin.step)^[k] (none : Option _) = none :=
        fun k => Function.iterate_fixed rfl k
      rw [hfix] at h
      cases h
    | some l =>
      have h1 : M2.toFin.step c = some (stepAux (M2.m l) c.var c.stk) := by
        obtain ⟨cl, cv, cs⟩ := c; simp only at hl; subst hl; rfl
      have h2 : (flip bind M2.toFin.step) (some c) = some (stepAux (M2.m l) c.var c.stk) := h1
      rw [h2] at h
      have h3 : (flip bind (seqM M1 M2).toFin.step) (some (embCfg2 v1 o c)) =
          some (embCfg2 v1 o (stepAux (M2.m l) c.var c.stk)) := seqM_step_phase2 M1 M2 v1 o c l hl
      rw [h3]
      exact ih _ _ h
end


/-! ## Assembly: initial and final configurations -/

theorem btm_init_stk (M : BTM) (l : List Bool) (k : M.K) :
    (initList M.toFin l).stk k = if k = M.k0 then l else [] := by
  by_cases h : k = M.k0
  · subst h; simp [initList, BTM.toFin]
  · simp [initList, BTM.toFin, h]

theorem btm_halt_stk (M : BTM) (l : List Bool) (k : M.K) :
    (haltList M.toFin l).stk k = if k = M.k1 then l else [] := by
  by_cases h : k = M.k1
  · subst h; simp [haltList, BTM.toFin]
  · simp [haltList, BTM.toFin, h]

section Assembly
variable (M1 M2 : BTM)

/-- Extensionality for TM2 configurations. -/
theorem cfg_ext {K Λ σ : Type} {Γ : K → Type} (A B : Cfg Γ Λ σ) (h1 : A.l = B.l)
    (h2 : A.var = B.var) (h3 : ∀ k, A.stk k = B.stk k) : A = B := by
  obtain ⟨a1, a2, a3⟩ := A
  obtain ⟨b1, b2, b3⟩ := B
  simp only at h1 h2 h3
  subst h1 h2
  congr
  funext k
  exact h3 k

/-- Step A: the composite's initial configuration is M1's initial configuration, embedded. -/
theorem embCfg_init (l : List Bool) :
    embCfg M2.init none (initList M1.toFin l) = initList (seqM M1 M2).toFin l := by
  apply cfg_ext
  · rfl
  · rfl
  · intro k
    refine Eq.trans ?_ (btm_init_stk (seqM M1 M2) l k).symm
    rcases k with k | k | k
    · show (initList M1.toFin l).stk k = _
      rw [btm_init_stk M1 l k]; simp [seqM]
    · simp [embCfg, embStk, seqM]
    · simp [embCfg, embStk, seqM]

/-- Step E: after the transfer, the composite is in M2's embedded initial configuration. -/
theorem embCfg2_init (l' : List Bool) :
    embCfg2 (K1 := M1.K) (Λ1 := M1.Λ) M1.init none (initList M2.toFin l') =
      ⟨some (Sum.inr (Sum.inl M2.main)), (M1.init, M2.init, none),
        fun k : SK M1.K M2.K => if k = Sum.inr (Sum.inl M2.k0) then l' else []⟩ := by
  apply cfg_ext
  · rfl
  · rfl
  · intro k
    rcases k with k | k | k
    · simp [embCfg2, embStk2]
    · show embStk2 (K1 := M1.K) (initList M2.toFin l').stk (Sum.inr (Sum.inl k)) = _
      simp only [embStk2]; rw [btm_init_stk M2 l' k]; simp
    · simp [embCfg2, embStk2]

/-- Step F: M2's embedded halted configuration is the composite's halted configuration. -/
theorem embCfg2_halt (l'' : List Bool) :
    embCfg2 (K1 := M1.K) (Λ1 := M1.Λ) M1.init none (haltList M2.toFin l'') = haltList (seqM M1 M2).toFin l'' := by
  apply cfg_ext
  · rfl
  · rfl
  · intro k
    refine Eq.trans ?_ (btm_halt_stk (seqM M1 M2) l'' k).symm
    rcases k with k | k | k
    · simp [embCfg2, embStk2, seqM]
    · show embStk2 (K1 := M1.K) (haltList M2.toFin l'').stk (Sum.inr (Sum.inl k)) = _
      simp only [embStk2]; rw [btm_halt_stk M2 l'' k]; simp [seqM]
    · simp [embCfg2, embStk2, seqM]
end Assembly

section Main
variable (M1 M2 : BTM)

/-- If M1 outputs `l'` on `l` in `t1` steps and M2 outputs `l''` on `l'` in `t2` steps, the composite
outputs `l''` on `l` in at most `t1 + (2|l'| + 2) + t2` steps. (A `def`: the output proof is data.) -/
def seqM_outputs (l l' l'' : List Bool) (t1 t2 : ℕ)
    (h1 : TM2OutputsInTime M1.toFin l (some l') t1)
    (h2 : TM2OutputsInTime M2.toFin l' (some l'') t2) :
    TM2OutputsInTime (seqM M1 M2).toFin l (some l'') (t1 + (2 * l'.length + 2) + t2) := by
  let F := flip bind (seqM M1 M2).toFin.step
  have h1' : StateTransition.EvalsToInTime M1.toFin.step (initList M1.toFin l)
      (some (haltList M1.toFin l')) t1 := h1
  have h2' : StateTransition.EvalsToInTime M2.toFin.step (initList M2.toFin l')
      (some (haltList M2.toFin l'')) t2 := h2
  have e1 : (flip bind M1.toFin.step)^[h1'.steps] (some (initList M1.toFin l)) =
      some (haltList M1.toFin l') := h1'.evals_in_steps
  have e2 : (flip bind M2.toFin.step)^[h2'.steps] (some (initList M2.toFin l')) =
      some (haltList M2.toFin l'') := h2'.evals_in_steps
  have p1 := seqM_run_phase1 M1 M2 M2.init none h1'.steps _ _ e1
  rw [embCfg_init] at p1
  have hS : (embStk (K2 := M2.K) (haltList M1.toFin l').stk) (Sum.inl M1.k1) = l' := by
    simp [embStk, btm_halt_stk]
  have p2 := xfer0_run M1 M2 M1.init M2.init l' none _ hS
  have hS2 : (Function.update (Function.update (embStk (K2 := M2.K) (haltList M1.toFin l').stk)
        (Sum.inl M1.k1) []) (tmpIdx M1 M2)
        (l'.reverse ++ (embStk (K2 := M2.K) (haltList M1.toFin l').stk) (tmpIdx M1 M2)) : XS M1 M2)
        (tmpIdx M1 M2) = l'.reverse := by
    simp [Function.update_apply, embStk, tmpIdx]
  have p3 := xfer1_run M1 M2 M1.init M2.init l'.reverse none _ hS2
  have p4 := seqM_run_phase2 M1 M2 M1.init none h2'.steps _ _ e2
  rw [embCfg2_halt] at p4
  rw [List.length_reverse] at p3
  refine ⟨⟨h2'.steps + ((l'.length + 1) + ((l'.length + 1) + h1'.steps)), ?_⟩, ?_⟩
  · have hC3 : (⟨some (Sum.inr (Sum.inl M2.main)), (M1.init, M2.init, none),
        Function.update (Function.update (Function.update (Function.update
          (embStk (K2 := M2.K) (haltList M1.toFin l').stk) (Sum.inl M1.k1) []) (tmpIdx M1 M2)
          (l'.reverse ++ (embStk (K2 := M2.K) (haltList M1.toFin l').stk) (tmpIdx M1 M2)))
          (tmpIdx M1 M2) []) (Sum.inr (Sum.inl M2.k0))
          (l'.reverse.reverse ++ (Function.update (Function.update
            (embStk (K2 := M2.K) (haltList M1.toFin l').stk) (Sum.inl M1.k1) []) (tmpIdx M1 M2)
            (l'.reverse ++ (embStk (K2 := M2.K) (haltList M1.toFin l').stk) (tmpIdx M1 M2)))
            (Sum.inr (Sum.inl M2.k0)))⟩ : Cfg (fun _ : SK M1.K M2.K => Bool) (SΛ M1.Λ M2.Λ) (Sσ M1.σ M2.σ)) =
        embCfg2 (K1 := M1.K) (Λ1 := M1.Λ) M1.init none (initList M2.toFin l') := by
      rw [embCfg2_init]
      apply cfg_ext
      · rfl
      · rfl
      · intro k
        rcases k with k | k | k
        · simp [Function.update_apply, embStk, btm_halt_stk, tmpIdx]
          intro h h'; exact absurd h' h
        · by_cases hk : k = M2.k0
          · subst hk; simp [Function.update_apply, embStk, tmpIdx]
          · simp [Function.update_apply, embStk, tmpIdx, hk]
        · simp [Function.update_apply, embStk, tmpIdx]
    show F^[h2'.steps + ((l'.length + 1) + ((l'.length + 1) + h1'.steps))] (some (initList (seqM M1 M2).toFin l)) =
      some (haltList (seqM M1 M2).toFin l'')
    rw [Function.iterate_add_apply F h2'.steps _ _, Function.iterate_add_apply F (l'.length + 1) _ _,
      Function.iterate_add_apply F (l'.length + 1) h1'.steps _]
    have p1' : F^[h1'.steps] (some (initList (seqM M1 M2).toFin l)) =
        some (⟨some (Sum.inr (Sum.inr 0)), (M1.init, M2.init, none),
          embStk (K2 := M2.K) (haltList M1.toFin l').stk⟩ :
          Cfg (fun _ : SK M1.K M2.K => Bool) (SΛ M1.Λ M2.Λ) (Sσ M1.σ M2.σ)) := p1
    rw [p1']
    refine Eq.trans (congrArg (fun x => F^[h2'.steps] (F^[l'.length + 1] x)) p2) ?_
    refine Eq.trans (congrArg (fun x => F^[h2'.steps] x) p3) ?_
    refine Eq.trans (congrArg (fun x => F^[h2'.steps] (some x)) hC3) ?_
    exact p4
  · have := h1'.steps_le_m; have := h2'.steps_le_m; simp only [List.length_reverse] at *; omega
end Main
