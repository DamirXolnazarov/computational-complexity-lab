import Mathlib
import Theorems.TMSeq
import Theorems.Classes
open Turing Turing.TM2 Turing.TM2.Stmt

/-! # Decoder machine for `pairEnc`: reads `pairEnc x w` (or any string), outputs `x`, discards `w`.
Pure semantics first: `decLoop`/`dec`. Then a 3-stack machine `decM` (input / work / output). -/

/-- Read doubled bits `b b` from the front, accumulating on `W`; stop at the first non-double. -/
def decLoop : List Bool → List Bool → List Bool
  | b1 :: b2 :: rest, W => if b1 = b2 then decLoop rest (b1 :: W) else W
  | _, W => W
termination_by z => z.length

/-- Decoder function. -/
def dec (z : List Bool) : List Bool := (decLoop z []).reverse

theorem decLoop_pairEnc (x w W : List Bool) :
    decLoop (x.flatMap (fun b => [b, b]) ++ (true :: false :: w)) W = x.reverse ++ W := by
  induction x generalizing W with
  | nil => simp [decLoop]
  | cons b x ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [decLoop]
    simp only [if_true]
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

theorem dec_pairEnc (x w : List Bool) : dec (pairEnc x w) = x := by
  unfold dec pairEnc
  rw [List.append_assoc]
  show (decLoop (x.flatMap (fun b => [b, b]) ++ (true :: false :: w)) []).reverse = x
  rw [decLoop_pairEnc]
  simp

theorem decLoop_length (z W : List Bool) : (decLoop z W).length ≤ W.length + z.length := by
  induction' h : z.length using Nat.strong_induction_on with n ih generalizing z W
  subst h
  match z with
  | [] => simp [decLoop]
  | [b] => simp [decLoop]
  | b1 :: b2 :: rest =>
    rw [decLoop]
    split_ifs
    · have := ih rest.length (by simp) rest (b1 :: W) rfl
      simp at this ⊢; omega
    · simp

/-- The decoder machine: stack 0 = input, 1 = work, 2 = output. -/
@[reducible] def decM : BTM where
  K := Fin 3
  k0 := 0
  k1 := 2
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool
  init := (none, none)
  m
    | 0 => pop 0 (fun v o => (o, v.2)) (pop 0 (fun v o => (v.1, o))
            (branch (fun v => v.1.isSome && v.1 == v.2)
              (push 1 (fun v => v.1.getD false) (goto fun _ => 0))
              (goto fun _ => 1)))
    | 1 => pop 0 (fun v o => (o, v.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 2) (goto fun _ => 1))
    | 2 => pop 1 (fun v o => (o, v.2))
            (branch (fun v => v.1.isNone)
              (load (fun _ => (none, none)) halt)
              (push 2 (fun v => v.1.getD false) (goto fun _ => 2)))

/-! ## Machine run lemmas (stacks indexed by `Fin 3`) -/

abbrev DS := Fin 3 → List Bool
abbrev DV := Option Bool × Option Bool
abbrev DCfg := Cfg (fun _ : Fin 3 => Bool) (Fin 3) DV
abbrev DF := flip bind decM.toFin.step

theorem decM_step_1_cons (v : DV) (S : DS) (b : Bool) (r : List Bool) (hS : S 0 = b :: r) :
    decM.toFin.step ⟨some 1, v, S⟩ = some ⟨some 1, (some b, v.2), Function.update S 0 r⟩ := by
  show some (stepAux (decM.m 1) v S) = _
  simp [decM, stepAux, hS]
  rfl

theorem decM_step_1_nil (v : DV) (S : DS) (hS : S 0 = []) :
    decM.toFin.step ⟨some 1, v, S⟩ = some ⟨some 2, (none, v.2), Function.update S 0 []⟩ := by
  show some (stepAux (decM.m 1) v S) = _
  simp [decM, stepAux, hS]
  rfl

/-- Clear loop: pops the rest of the input stack. -/
theorem clear_run (v : DV) : ∀ (rest : List Bool) (S : DS), S 0 = rest →
    ∃ S' : DS, S' 0 = [] ∧ S' 1 = S 1 ∧ S' 2 = S 2 ∧
      DF^[rest.length + 1] (some ⟨some 1, v, S⟩) = some ⟨some 2, (none, v.2), S'⟩ := by
  intro rest
  induction rest generalizing v with
  | nil =>
    intro S hS
    refine ⟨Function.update S 0 [], by simp, by simp [Function.update_of_ne], by simp [Function.update_of_ne], ?_⟩
    rw [List.length_nil, zero_add, Function.iterate_one]
    exact decM_step_1_nil v S hS
  | cons b r ih =>
    intro S hS
    obtain ⟨S', h0, h1, h2, hrun⟩ := ih (some b, v.2) (Function.update S 0 r) (by simp)
    refine ⟨S', h0, ?_, ?_, ?_⟩
    · rw [h1]; simp [Function.update_of_ne]
    · rw [h2]; simp [Function.update_of_ne]
    · rw [List.length_cons, Function.iterate_succ_apply]
      have := decM_step_1_cons v S b r hS
      refine Eq.trans (congrArg (fun x => DF^[r.length + 1] x) (show DF (some ⟨some 1, v, S⟩) = _ from this)) ?_
      exact hrun

theorem decM_step_2_cons (v : DV) (S : DS) (b : Bool) (r : List Bool) (hS : S 1 = b :: r) :
    decM.toFin.step ⟨some 2, v, S⟩ =
      some ⟨some 2, (some b, v.2), Function.update (Function.update S 1 r) 2 (b :: S 2)⟩ := by
  show some (stepAux (decM.m 2) v S) = _
  simp [decM, stepAux, hS]
  rfl

theorem decM_step_2_nil (v : DV) (S : DS) (hS : S 1 = []) :
    decM.toFin.step ⟨some 2, v, S⟩ = some ⟨none, (none, none), Function.update S 1 []⟩ := by
  show some (stepAux (decM.m 2) v S) = _
  simp [decM, stepAux, hS]
  rfl

/-- Move loop: pops the work stack, pushing onto the output (reverses; restores original order). -/
theorem move_run (v : DV) : ∀ (W : List Bool) (S : DS), S 1 = W →
    ∃ S' : DS, S' 0 = S 0 ∧ S' 1 = [] ∧ S' 2 = W.reverse ++ S 2 ∧
      DF^[W.length + 1] (some ⟨some 2, v, S⟩) = some ⟨none, (none, none), S'⟩ := by
  intro W
  induction W generalizing v with
  | nil =>
    intro S hS
    refine ⟨Function.update S 1 [], by simp [Function.update_of_ne], by simp, by simp [Function.update_of_ne], ?_⟩
    rw [List.length_nil, zero_add, Function.iterate_one]
    exact decM_step_2_nil v S hS
  | cons b r ih =>
    intro S hS
    obtain ⟨S', h0, h1, h2, hrun⟩ := ih (some b, v.2)
      (Function.update (Function.update S 1 r) 2 (b :: S 2)) (by simp [Function.update_of_ne])
    refine ⟨S', ?_, h1, ?_, ?_⟩
    · rw [h0]; simp [Function.update_of_ne]
    · rw [h2]; simp [Function.update_of_ne, List.reverse_cons, List.append_assoc]
    · rw [List.length_cons, Function.iterate_succ_apply]
      have := decM_step_2_cons v S b r hS
      refine Eq.trans (congrArg (fun x => DF^[r.length + 1] x) (show DF (some ⟨some 2, v, S⟩) = _ from this)) ?_
      exact hrun

theorem decM_step_0_dbl (v : DV) (S : DS) (b : Bool) (r : List Bool) (hS : S 0 = b :: b :: r) :
    decM.toFin.step ⟨some 0, v, S⟩ =
      some ⟨some 0, (some b, some b), Function.update (Function.update S 0 r) 1 (b :: S 1)⟩ := by
  show some (stepAux (decM.m 0) v S) = _
  simp [decM, stepAux, hS]
  rfl

theorem decM_step_0_ne (v : DV) (S : DS) (b1 b2 : Bool) (r : List Bool) (hne : b1 ≠ b2)
    (hS : S 0 = b1 :: b2 :: r) :
    decM.toFin.step ⟨some 0, v, S⟩ = some ⟨some 1, (some b1, some b2), Function.update S 0 r⟩ := by
  show some (stepAux (decM.m 0) v S) = _
  simp [decM, stepAux, hS, hne]
  rfl

theorem decM_step_0_one (v : DV) (S : DS) (b : Bool) (hS : S 0 = [b]) :
    decM.toFin.step ⟨some 0, v, S⟩ = some ⟨some 1, (some b, none), Function.update S 0 []⟩ := by
  show some (stepAux (decM.m 0) v S) = _
  simp [decM, stepAux, hS]
  rfl

theorem decM_step_0_nil (v : DV) (S : DS) (hS : S 0 = []) :
    decM.toFin.step ⟨some 0, v, S⟩ = some ⟨some 1, (none, none), Function.update S 0 []⟩ := by
  show some (stepAux (decM.m 0) v S) = _
  simp [decM, stepAux, hS]
  rfl

/-- Decode loop: consumes doubled-bit pairs, accumulating on the work stack. -/
theorem decode_run : ∀ (n : ℕ) (z W : List Bool) (v : DV) (S : DS), z.length = n → S 0 = z → S 1 = W →
    ∃ (k : ℕ) (rest : List Bool) (v' : DV) (S' : DS), k ≤ z.length + 1 ∧ rest.length ≤ z.length ∧
      S' 0 = rest ∧ S' 1 = decLoop z W ∧ S' 2 = S 2 ∧
      DF^[k] (some ⟨some 0, v, S⟩) = some ⟨some 1, v', S'⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z W v S hn h0 h1
    match z, hn, h0 with
    | [], hn, h0 =>
      refine ⟨1, [], (none, none), Function.update S 0 [], by simp, by simp, by simp,
        by simp [decLoop, Function.update_of_ne, h1], by simp [Function.update_of_ne], ?_⟩
      rw [Function.iterate_one]
      exact congrArg id (decM_step_0_nil v S h0)
    | [b], hn, h0 =>
      refine ⟨1, [], (some b, none), Function.update S 0 [], by simp, by simp, by simp,
        by simp [decLoop, Function.update_of_ne, h1], by simp [Function.update_of_ne], ?_⟩
      rw [Function.iterate_one]
      exact congrArg id (decM_step_0_one v S b h0)
    | b1 :: b2 :: r, hn, h0 =>
      by_cases hb : b1 = b2
      · subst hb
        have hstep := decM_step_0_dbl v S b1 r h0
        obtain ⟨k, rest, v', S', hk, hrest, e0, e1, e2, hrun⟩ := ih r.length (by simp at hn; omega) r (b1 :: W)
          (some b1, some b1) (Function.update (Function.update S 0 r) 1 (b1 :: S 1)) rfl (by simp)
          (by simp [h1])
        refine ⟨k + 1, rest, v', S', by simp at hk ⊢; omega, by simp at hrest ⊢; omega, e0, ?_, ?_, ?_⟩
        · rw [e1]; simp [decLoop]
        · rw [e2]; simp [Function.update_of_ne]
        · rw [Function.iterate_succ_apply]
          refine Eq.trans (congrArg (fun x => DF^[k] x) (show DF (some ⟨some 0, v, S⟩) = _ from hstep)) ?_
          exact hrun
      · refine ⟨1, r, (some b1, some b2), Function.update S 0 r, by simp, by simp only [List.length_cons]; omega, by simp,
          by simp [decLoop, hb, Function.update_of_ne, h1], by simp [Function.update_of_ne], ?_⟩
        rw [Function.iterate_one]
        exact congrArg id (decM_step_0_ne v S b1 b2 r hb h0)

/-- The decoder machine outputs `dec z` on every input `z` within `3|z| + 3` steps. -/
theorem decM_outputs_ex (z : List Bool) :
    ∃ s, s ≤ 3 * z.length + 3 ∧
      DF^[s] (some (initList decM.toFin z)) = some (haltList decM.toFin (dec z)) := by
  let S0 : DS := (initList decM.toFin z).stk
  have a0 : S0 0 = z := by simp [S0, btm_init_stk]
  have a1 : S0 1 = [] := by simp [S0, btm_init_stk]
  have a2 : S0 2 = [] := by simp [S0, btm_init_stk]
  obtain ⟨k1, rest, v1, S1, hk1, hrest, e10, e11, e12, run1⟩ :=
    decode_run z.length z [] (none, none) S0 rfl a0 a1
  obtain ⟨S2, f0, f1, f2, run2⟩ := clear_run v1 rest S1 e10
  obtain ⟨S3, g0, g1, g2, run3⟩ := move_run (none, v1.2) (decLoop z []) S2 (by rw [f1, e11])
  have hinit : initList decM.toFin z = (⟨some 0, (none, none), S0⟩ : DCfg) := rfl
  have hfinal : (⟨none, (none, none), S3⟩ : DCfg) = haltList decM.toFin (dec z) := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      refine Eq.trans ?_ (btm_halt_stk decM (dec z) k).symm
      fin_cases k
      · simp [g0, f0]
      · simp [g1]
      · simp [g2, f2, e12, a2, dec]
  have hlen := decLoop_length z []
  refine ⟨(decLoop z []).length + 1 + ((rest.length + 1) + k1), ?_, ?_⟩
  · simp only [List.length_nil, zero_add] at hlen
    omega
  · rw [Function.iterate_add_apply DF ((decLoop z []).length + 1) _ _,
      Function.iterate_add_apply DF (rest.length + 1) k1 _, hinit]
    refine Eq.trans (congrArg (fun x => DF^[(decLoop z []).length + 1] (DF^[rest.length + 1] x)) run1) ?_
    refine Eq.trans (congrArg (fun x => DF^[(decLoop z []).length + 1] x) run2) ?_
    refine Eq.trans run3 ?_
    rw [hfinal]

/-- Packaged as Mathlib's `TM2OutputsInTime` (data), choosing the step count classically. -/
noncomputable def decM_outputs (z : List Bool) :
    TM2OutputsInTime decM.toFin z (some (dec z)) (3 * z.length + 3) :=
  ⟨⟨Classical.choose (decM_outputs_ex z), (Classical.choose_spec (decM_outputs_ex z)).2⟩,
    (Classical.choose_spec (decM_outputs_ex z)).1⟩
