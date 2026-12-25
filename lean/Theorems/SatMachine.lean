import Mathlib
import Theorems.SatEnc
import Theorems.LoopLemmas
import Theorems.OutputBound
open Turing Turing.TM2 Turing.TM2.Stmt

/-! # The SAT verifier machine `vM`: computes `chkPair z` on every input `z`.
Stacks (Fin 6): 0 = I (input), 1 = Xr (decoded x, reversed), 2 = X (x, head first), 3 = T, 4 = W (witness), 5 = O.
State: (register, register2, sat).
Labels (Fin 19): 0 decode loop; 1 move I→T; 2 move T→W; 3 move Xr→X; 4 scan main; 5 tick; 6 lit B; 7 lit C;
8 lit D; 9 restore T→W (next 4); 10 restore T→W (next 11); 11 D-check; 12 end-check; 13 reject: clear X;
14 clear W; 15 clear T; 16 output false; 17 accept: clear W; 18 output true. -/

abbrev VS := Option Bool × Option Bool × Bool

@[reducible] def vM : BTM where
  K := Fin 6
  k0 := 0
  k1 := 5
  Λ := Fin 19
  main := 0
  σ := VS
  init := (none, none, false)
  m
    | 0 => pop 0 (fun v o => (o, v.2.1, v.2.2)) (pop 0 (fun v o => (v.1, o, v.2.2))
            (branch (fun v => v.1.isSome && v.1 == v.2.1)
              (push 1 (fun v => v.1.getD false) (goto fun _ => 0)) (goto fun _ => 1)))
    | 1 => pop 0 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 2)
              (push 3 (fun v => v.1.getD false) (goto fun _ => 1)))
    | 2 => pop 3 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 3)
              (push 4 (fun v => v.1.getD false) (goto fun _ => 2)))
    | 3 => pop 1 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 4)
              (push 2 (fun v => v.1.getD false) (goto fun _ => 3)))
    | 4 => pop 2 (fun v o => (o, v.2.1, v.2.2)) (pop 2 (fun v o => (v.1, o, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 12)
              (branch (fun v => v.2.1.isNone) (goto fun _ => 13)
                (branch (fun v => v.1 == some false && v.2.1 == some false) (goto fun _ => 5)
                  (branch (fun v => v.1 == some false) (goto fun _ => 6)
                    (branch (fun v => v.2.1 == some false) (goto fun _ => 7) (goto fun _ => 8)))))))
    | 5 => pop 4 (fun v o => (o, v.2.1, v.2.2))
            (push 3 (fun v => v.1.getD false) (goto fun _ => 4))
    | 6 => peek 4 (fun v o => (o, v.2.1, v.2.2 || o.getD false)) (goto fun _ => 9)
    | 7 => peek 4 (fun v o => (o, v.2.1, v.2.2 || !(o.getD false))) (goto fun _ => 9)
    | 8 => goto fun _ => 10
    | 9 => pop 3 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 4)
              (push 4 (fun v => v.1.getD false) (goto fun _ => 9)))
    | 10 => pop 3 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 11)
              (push 4 (fun v => v.1.getD false) (goto fun _ => 10)))
    | 11 => branch (fun v => v.2.2) (load (fun v => (v.1, v.2.1, false)) (goto fun _ => 4))
              (goto fun _ => 13)
    | 12 => peek 3 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone && !v.2.2) (goto fun _ => 17) (goto fun _ => 13))
    | 13 => pop 2 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 14) (goto fun _ => 13))
    | 14 => pop 4 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 15) (goto fun _ => 14))
    | 15 => pop 3 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 16) (goto fun _ => 15))
    | 16 => push 5 (fun _ => false) (load (fun _ => (none, none, false)) halt)
    | 17 => pop 4 (fun v o => (o, v.2.1, v.2.2))
            (branch (fun v => v.1.isNone) (goto fun _ => 18) (goto fun _ => 17))
    | 18 => push 5 (fun _ => true) (load (fun _ => (none, none, false)) halt)
    | _ => halt

/-- Register accessors for the generic loop lemmas. -/
def vreg (v : VS) : Option Bool := v.1
def vset (v : VS) (o : Option Bool) : VS := (o, v.2.1, v.2.2)

theorem vset_vreg (v : VS) (o : Option Bool) : vreg (vset v o) = o := rfl
theorem vset_vset (v : VS) (o o' : Option Bool) : vset (vset v o) o' = vset v o' := rfl

/-- The three move loops, the restore loops, as instances of `loop_move`. -/
def vM_move_I_T := loop_move vM 1 2 0 3 vreg vset (by decide) vset_vset vset_vreg rfl
def vM_move_T_W := loop_move vM 2 3 3 4 vreg vset (by decide) vset_vset vset_vreg rfl
def vM_move_Xr_X := loop_move vM 3 4 1 2 vreg vset (by decide) vset_vset vset_vreg rfl
def vM_restoreA := loop_move vM 9 4 3 4 vreg vset (by decide) vset_vset vset_vreg rfl

/-! ## P3: single-step lemmas for the scan phase -/

abbrev VStk := Fin 6 → List Bool
abbrev VCfg := Cfg (fun _ : Fin 6 => Bool) (Fin 19) VS
abbrev VF := flip bind vM.toFin.step

/-- Target label of the token dispatch at label 4. -/
def tgt (b1 b2 : Bool) : Fin 19 :=
  match b1, b2 with
  | false, false => 5
  | false, true => 6
  | true, false => 7
  | true, true => 8

theorem v4_pair (v : VS) (S : VStk) (b1 b2 : Bool) (r : List Bool) (hS : S 2 = b1 :: b2 :: r) :
    vM.toFin.step ⟨some 4, v, S⟩ =
      some ⟨some (tgt b1 b2), (some b1, some b2, v.2.2), Function.update S 2 r⟩ := by
  show some (stepAux (vM.m 4) v S) = _
  cases b1 <;> cases b2 <;> simp [vM, stepAux, hS, tgt] <;> rfl

theorem v4_one (v : VS) (S : VStk) (b : Bool) (hS : S 2 = [b]) :
    vM.toFin.step ⟨some 4, v, S⟩ =
      some ⟨some 13, (some b, none, v.2.2), Function.update S 2 []⟩ := by
  show some (stepAux (vM.m 4) v S) = _
  simp [vM, stepAux, hS]
  rfl

theorem v4_nil (v : VS) (S : VStk) (hS : S 2 = []) :
    vM.toFin.step ⟨some 4, v, S⟩ =
      some ⟨some 12, (none, none, v.2.2), Function.update S 2 []⟩ := by
  show some (stepAux (vM.m 4) v S) = _
  simp [vM, stepAux, hS]
  rfl

theorem v5_cons (v : VS) (S : VStk) (h : Bool) (t : List Bool) (hS : S 4 = h :: t) :
    vM.toFin.step ⟨some 5, v, S⟩ =
      some ⟨some 4, (some h, v.2.1, v.2.2), Function.update (Function.update S 4 t) 3 (h :: S 3)⟩ := by
  show some (stepAux (vM.m 5) v S) = _
  simp [vM, stepAux, hS]
  rfl

theorem v5_nil (v : VS) (S : VStk) (hS : S 4 = []) :
    vM.toFin.step ⟨some 5, v, S⟩ =
      some ⟨some 4, (none, v.2.1, v.2.2), Function.update (Function.update S 4 []) 3 (false :: S 3)⟩ := by
  show some (stepAux (vM.m 5) v S) = _
  simp [vM, stepAux, hS]
  rfl

theorem v6_step (v : VS) (S : VStk) :
    vM.toFin.step ⟨some 6, v, S⟩ =
      some ⟨some 9, ((S 4).head?, v.2.1, v.2.2 || ((S 4).head?).getD false), S⟩ := by
  show some (stepAux (vM.m 6) v S) = _
  simp [vM, stepAux]
  rfl

theorem v7_step (v : VS) (S : VStk) :
    vM.toFin.step ⟨some 7, v, S⟩ =
      some ⟨some 9, ((S 4).head?, v.2.1, v.2.2 || !(((S 4).head?).getD false)), S⟩ := by
  show some (stepAux (vM.m 7) v S) = _
  simp [vM, stepAux]
  rfl

theorem v8_step (v : VS) (S : VStk) :
    vM.toFin.step ⟨some 8, v, S⟩ = some ⟨some 10, v, S⟩ := by
  show some (stepAux (vM.m 8) v S) = _
  simp [vM, stepAux]
  rfl

theorem v11_sat (v : VS) (S : VStk) (hv : v.2.2 = true) :
    vM.toFin.step ⟨some 11, v, S⟩ = some ⟨some 4, (v.1, v.2.1, false), S⟩ := by
  show some (stepAux (vM.m 11) v S) = _
  simp [vM, stepAux, hv]
  rfl

theorem v11_unsat (v : VS) (S : VStk) (hv : v.2.2 = false) :
    vM.toFin.step ⟨some 11, v, S⟩ = some ⟨some 13, v, S⟩ := by
  show some (stepAux (vM.m 11) v S) = _
  simp [vM, stepAux, hv]
  rfl

theorem v12_step (v : VS) (S : VStk) :
    vM.toFin.step ⟨some 12, v, S⟩ =
      some ⟨some (if (S 3).head?.isNone && !v.2.2 then 17 else 13),
        ((S 3).head?, v.2.1, v.2.2), S⟩ := by
  show some (stepAux (vM.m 12) v S) = _
  simp [vM, stepAux]
  split_ifs <;> rfl

/-! ## P4: cleanup chains -/

/-- Final stacks: output stack holds `[b]`, everything else empty. -/
def fin (b : Bool) : VStk := fun k => if k = 5 then [b] else []

def vM_clear13 := loop_clear vM 13 14 2 vreg vset vset_vset vset_vreg rfl
def vM_clear14 := loop_clear vM 14 15 4 vreg vset vset_vset vset_vreg rfl
def vM_clear15 := loop_clear vM 15 16 3 vreg vset vset_vset vset_vreg rfl
def vM_clear17 := loop_clear vM 17 18 4 vreg vset vset_vset vset_vreg rfl

theorem v16_step (v : VS) (S : VStk) :
    vM.toFin.step ⟨some 16, v, S⟩ =
      some ⟨none, (none, none, false), Function.update S 5 (false :: S 5)⟩ := by
  show some (stepAux (vM.m 16) v S) = _
  simp [vM, stepAux]
  rfl

theorem v18_step (v : VS) (S : VStk) :
    vM.toFin.step ⟨some 18, v, S⟩ =
      some ⟨none, (none, none, false), Function.update S 5 (true :: S 5)⟩ := by
  show some (stepAux (vM.m 18) v S) = _
  simp [vM, stepAux]
  rfl

/-- Reject chain from label 13: clears X, W, T, outputs `false`. Exact step count
(written last-stage-first because `iterate_add_apply` applies its first summand last). -/
theorem v_reject (v : VS) (S : VStk) (h0 : S 0 = []) (h1 : S 1 = []) (h5 : S 5 = []) :
    VF^[1 + (((S 3).length + 1) + (((S 4).length + 1) + ((S 2).length + 1)))]
        (some ⟨some 13, v, S⟩) =
      some ⟨none, (none, none, false), fin false⟩ := by
  obtain ⟨S1, a0, a1, run1⟩ := vM_clear13 (S 2) v S rfl
  have b4 : S1 4 = S 4 := a1 4 (by decide)
  have b3 : S1 3 = S 3 := a1 3 (by decide)
  obtain ⟨S2, c0, c1, run2⟩ := vM_clear14 (S1 4) (vset v none) S1 rfl
  have d3 : S2 3 = S 3 := by rw [c1 3 (by decide), b3]
  obtain ⟨S3, e0, e1, run3⟩ := vM_clear15 (S2 3) (vset (vset v none) none) S2 rfl
  rw [b4] at run2
  rw [d3] at run3
  rw [Function.iterate_add_apply VF 1 _ _, Function.iterate_add_apply VF ((S 3).length + 1) _ _,
    Function.iterate_add_apply VF ((S 4).length + 1) ((S 2).length + 1) _]
  refine Eq.trans (congrArg (fun x => VF^[1] (VF^[(S 3).length + 1] (VF^[(S 4).length + 1] x))) run1) ?_
  refine Eq.trans (congrArg (fun x => VF^[1] (VF^[(S 3).length + 1] x)) run2) ?_
  refine Eq.trans (congrArg (fun x => VF^[1] x) run3) ?_
  rw [Function.iterate_one]
  refine Eq.trans (v16_step _ _) ?_
  have hS3_5 : S3 5 = [] := by rw [e1 5 (by decide), c1 5 (by decide), a1 5 (by decide), h5]
  congr 1
  apply cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k
    · simp [fin, Function.update_apply, e1 0 (by decide), c1 0 (by decide), a1 0 (by decide), h0]
    · simp [fin, Function.update_apply, e1 1 (by decide), c1 1 (by decide), a1 1 (by decide), h1]
    · simp [fin, Function.update_apply, e1 2 (by decide), c1 2 (by decide), a0]
    · simp [fin, Function.update_apply, e0]
    · simp [fin, Function.update_apply, e1 4 (by decide), c0]
    · simp [fin, Function.update_apply, hS3_5]

/-- Accept chain from label 17: clears W, outputs `true`. -/
theorem v_accept (v : VS) (S : VStk) (h0 : S 0 = []) (h1 : S 1 = []) (h2 : S 2 = []) (h3 : S 3 = [])
    (h5 : S 5 = []) :
    VF^[1 + ((S 4).length + 1)] (some ⟨some 17, v, S⟩) =
      some ⟨none, (none, none, false), fin true⟩ := by
  obtain ⟨S1, a0, a1, run1⟩ := vM_clear17 (S 4) v S rfl
  rw [Function.iterate_add_apply VF 1 _ _]
  refine Eq.trans (congrArg (fun x => VF^[1] x) run1) ?_
  rw [Function.iterate_one]
  refine Eq.trans (v18_step _ _) ?_
  have hS1_5 : S1 5 = [] := by rw [a1 5 (by decide), h5]
  congr 1
  apply cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k
    · simp [fin, Function.update_apply, a1 0 (by decide), h0]
    · simp [fin, Function.update_apply, a1 1 (by decide), h1]
    · simp [fin, Function.update_apply, a1 2 (by decide), h2]
    · simp [fin, Function.update_apply, a1 3 (by decide), h3]
    · simp [fin, Function.update_apply, a0]
    · simp [fin, Function.update_apply, hS1_5]

/-! ## P1: decode loop (label 0) -/

theorem v0_dbl (v : VS) (S : VStk) (b : Bool) (r : List Bool) (hS : S 0 = b :: b :: r) :
    vM.toFin.step ⟨some 0, v, S⟩ =
      some ⟨some 0, (some b, some b, v.2.2), Function.update (Function.update S 0 r) 1 (b :: S 1)⟩ := by
  show some (stepAux (vM.m 0) v S) = _
  simp [vM, stepAux, hS]
  rfl

theorem v0_ne (v : VS) (S : VStk) (b1 b2 : Bool) (r : List Bool) (hne : b1 ≠ b2)
    (hS : S 0 = b1 :: b2 :: r) :
    vM.toFin.step ⟨some 0, v, S⟩ =
      some ⟨some 1, (some b1, some b2, v.2.2), Function.update S 0 r⟩ := by
  show some (stepAux (vM.m 0) v S) = _
  simp [vM, stepAux, hS, hne]
  rfl

theorem v0_one (v : VS) (S : VStk) (b : Bool) (hS : S 0 = [b]) :
    vM.toFin.step ⟨some 0, v, S⟩ =
      some ⟨some 1, (some b, none, v.2.2), Function.update S 0 []⟩ := by
  show some (stepAux (vM.m 0) v S) = _
  simp [vM, stepAux, hS]
  rfl

theorem v0_nil (v : VS) (S : VStk) (hS : S 0 = []) :
    vM.toFin.step ⟨some 0, v, S⟩ =
      some ⟨some 1, (none, none, v.2.2), Function.update S 0 []⟩ := by
  show some (stepAux (vM.m 0) v S) = _
  simp [vM, stepAux, hS]
  rfl

/-- Decode loop: consumes doubled-bit pairs from I, accumulating on Xr; stops at the first non-double.
The leftover input is exactly `decWAux z`. -/
theorem v_decode : ∀ (n : ℕ) (z W : List Bool) (v : VS) (S : VStk), z.length = n → S 0 = z → S 1 = W →
    ∃ (k : ℕ) (rest : List Bool) (v' : VS) (S' : VStk), k ≤ z.length + 1 ∧ rest.length ≤ z.length ∧
      rest = decWAux z ∧ S' 0 = rest ∧ S' 1 = decLoop z W ∧ (∀ j, j ≠ 0 → j ≠ 1 → S' j = S j) ∧
      v'.2.2 = v.2.2 ∧ VF^[k] (some ⟨some 0, v, S⟩) = some ⟨some 1, v', S'⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z W v S hn h0 h1
    match z, hn, h0 with
    | [], hn, h0 =>
      refine ⟨1, [], (none, none, v.2.2), Function.update S 0 [], by simp, by simp, by simp [decWAux],
        by simp, by simp [decLoop, Function.update_of_ne, h1], ?_, rfl, ?_⟩
      · intro j hj _; simp [Function.update_of_ne hj]
      · rw [Function.iterate_one]; exact congrArg id (v0_nil v S h0)
    | [b], hn, h0 =>
      refine ⟨1, [], (some b, none, v.2.2), Function.update S 0 [], by simp, by simp, by simp [decWAux],
        by simp, by simp [decLoop, Function.update_of_ne, h1], ?_, rfl, ?_⟩
      · intro j hj _; simp [Function.update_of_ne hj]
      · rw [Function.iterate_one]; exact congrArg id (v0_one v S b h0)
    | b1 :: b2 :: r, hn, h0 =>
      by_cases hb : b1 = b2
      · subst hb
        have hstep := v0_dbl v S b1 r h0
        obtain ⟨k, rest, v', S', hk, hrest, e5, e0, e1, e3, e4, hrun⟩ :=
          ih r.length (by simp at hn; omega) r (b1 :: W) (some b1, some b1, v.2.2)
            (Function.update (Function.update S 0 r) 1 (b1 :: S 1)) rfl (by simp) (by simp [h1])
        refine ⟨k + 1, rest, v', S', by simp at hk ⊢; omega, by simp at hrest ⊢; omega,
          by rw [e5]; simp [decWAux], e0, ?_, ?_, e4, ?_⟩
        · rw [e1]; simp [decLoop]
        · intro j hj0 hj1
          rw [e3 j hj0 hj1]; simp [Function.update_of_ne hj0, Function.update_of_ne hj1]
        · rw [Function.iterate_succ_apply]
          refine Eq.trans (congrArg (fun x => VF^[k] x) (show VF (some ⟨some 0, v, S⟩) = _ from hstep)) ?_
          exact hrun
      · refine ⟨1, r, (some b1, some b2, v.2.2), Function.update S 0 r, by simp,
          by simp only [List.length_cons]; omega, by simp [decWAux, hb], by simp,
          by simp [decLoop, hb, Function.update_of_ne, h1], ?_, rfl, ?_⟩
        · intro j hj _; simp [Function.update_of_ne hj]
        · rw [Function.iterate_one]; exact congrArg id (v0_ne v S b1 b2 r hb h0)

/-! ## P2: prepare phase -/

theorem decWAux_length_le (z : List Bool) : (decWAux z).length ≤ z.length := by
  induction' h : z.length using Nat.strong_induction_on with n ih generalizing z
  subst h
  match z with
  | [] => simp [decWAux]
  | [b] => simp [decWAux]
  | b1 :: b2 :: r =>
    rw [decWAux]
    split_ifs
    · have := ih r.length (by simp) r rfl
      simp; omega
    · simp; omega

theorem v_prepare (z : List Bool) :
    ∃ (k : ℕ) (v4 : VS) (S4 : VStk), k ≤ 4 * z.length + 4 ∧ S4 0 = [] ∧ S4 1 = [] ∧ S4 2 = dec z ∧
      S4 3 = [] ∧ S4 4 = decWAux z ∧ S4 5 = [] ∧ v4.2.2 = false ∧
      VF^[k] (some (initList vM.toFin z)) = some ⟨some 4, v4, S4⟩ := by
  let S0 : VStk := (initList vM.toFin z).stk
  have a0 : S0 0 = z := by simp [S0, btm_init_stk]
  have a1 : S0 1 = [] := by simp [S0, btm_init_stk]
  have a2 : S0 2 = [] := by simp [S0, btm_init_stk]
  have a3 : S0 3 = [] := by simp [S0, btm_init_stk]
  have a4 : S0 4 = [] := by simp [S0, btm_init_stk]
  have a5 : S0 5 = [] := by simp [S0, btm_init_stk]
  have hinit : initList vM.toFin z = (⟨some 0, (none, none, false), S0⟩ : VCfg) := rfl
  obtain ⟨k0, rest, v1, S1, hk0, hrest, hreq, e0, e1, e3, e4, run1⟩ :=
    v_decode z.length z [] (none, none, false) S0 rfl a0 a1
  have hl := decLoop_length z []
  simp only [List.length_nil, zero_add] at hl
  have s1_2 : S1 2 = [] := by rw [e3 2 (by decide) (by decide), a2]
  have s1_3 : S1 3 = [] := by rw [e3 3 (by decide) (by decide), a3]
  have s1_4 : S1 4 = [] := by rw [e3 4 (by decide) (by decide), a4]
  have s1_5 : S1 5 = [] := by rw [e3 5 (by decide) (by decide), a5]
  -- move I -> T
  obtain ⟨S2, f0, f3, f4, run2⟩ := vM_move_I_T (S1 0) v1 S1 rfl
  have s2_3 : S2 3 = rest.reverse := by rw [f3, e0, s1_3]; simp
  have s2_1 : S2 1 = decLoop z [] := by rw [f4 1 (by decide) (by decide), e1]
  have s2_2 : S2 2 = [] := by rw [f4 2 (by decide) (by decide), s1_2]
  have s2_4 : S2 4 = [] := by rw [f4 4 (by decide) (by decide), s1_4]
  have s2_5 : S2 5 = [] := by rw [f4 5 (by decide) (by decide), s1_5]
  -- move T -> W
  obtain ⟨S3, g0, g3, g4, run3⟩ := vM_move_T_W (S2 3) (vset v1 none) S2 rfl
  have s3_4 : S3 4 = decWAux z := by rw [g3, s2_3, s2_4]; simp [hreq]
  have s3_1 : S3 1 = decLoop z [] := by rw [g4 1 (by decide) (by decide), s2_1]
  have s3_2 : S3 2 = [] := by rw [g4 2 (by decide) (by decide), s2_2]
  have s3_0 : S3 0 = [] := by rw [g4 0 (by decide) (by decide), f0]
  have s3_5 : S3 5 = [] := by rw [g4 5 (by decide) (by decide), s2_5]
  -- move Xr -> X
  obtain ⟨S4, h1, h2, h4, run4⟩ := vM_move_Xr_X (S3 1) (vset (vset v1 none) none) S3 rfl
  have s4_2 : S4 2 = dec z := by rw [h2, s3_1, s3_2]; simp [dec]
  have s4_0 : S4 0 = [] := by rw [h4 0 (by decide) (by decide), s3_0]
  have s4_3 : S4 3 = [] := by rw [h4 3 (by decide) (by decide), g0]
  have s4_4 : S4 4 = decWAux z := by rw [h4 4 (by decide) (by decide), s3_4]
  have s4_5 : S4 5 = [] := by rw [h4 5 (by decide) (by decide), s3_5]
  have hsat : (vset (vset (vset v1 none) none) none).2.2 = false := by simp [vset, e4]
  have hr1 : (S1 0).length ≤ z.length := by rw [e0]; exact hrest
  have hr3 : (S2 3).length ≤ z.length := by rw [s2_3]; simpa using hrest
  have hr4 : (S3 1).length ≤ z.length := by rw [s3_1]; exact hl
  refine ⟨((S3 1).length + 1) + (((S2 3).length + 1) + (((S1 0).length + 1) + k0)),
    vset (vset (vset v1 none) none) none, S4, by omega, s4_0, h1, s4_2, s4_3, s4_4, s4_5, hsat, ?_⟩
  rw [hinit, Function.iterate_add_apply VF ((S3 1).length + 1) _ _,
    Function.iterate_add_apply VF ((S2 3).length + 1) _ _,
    Function.iterate_add_apply VF ((S1 0).length + 1) k0 _]
  refine Eq.trans (congrArg (fun x => VF^[(S3 1).length + 1] (VF^[(S2 3).length + 1]
    (VF^[(S1 0).length + 1] x))) run1) ?_
  refine Eq.trans (congrArg (fun x => VF^[(S3 1).length + 1] (VF^[(S2 3).length + 1] x)) run2) ?_
  refine Eq.trans (congrArg (fun x => VF^[(S3 1).length + 1] x) run3) ?_
  exact run4

/-! ## P5 helpers: run composition and the assignment-equivalence (padding trick) -/

theorem v_trans {c1 c2 c3 : VCfg} {a b : ℕ} (h1 : VF^[a] (some c1) = some c2)
    (h2 : VF^[b] (some c2) = some c3) : VF^[b + a] (some c1) = some c3 := by
  rw [Function.iterate_add_apply]
  exact (congrArg (fun x => VF^[b] x) h1).trans h2

theorem v_one {c1 c2 : VCfg} (h : vM.toFin.step c1 = some c2) : VF^[1] (some c1) = some c2 := by
  rw [Function.iterate_one]; exact h

/-- Stacks `T` (reversed prefix) and `W` (suffix) represent the witness `w` up to trailing `false`s. -/
def AsgEq (w T W : List Bool) : Prop := ∀ i, (T.reverse ++ W).getD i false = w.getD i false

theorem getD_append_false (L : List Bool) (i : ℕ) : (L ++ [false]).getD i false = L.getD i false := by
  by_cases h : i < L.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have h : L.length ≤ i := not_lt.mp h
    have h1 : L.getD i false = false := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    rw [h1]
    by_cases h2 : i = L.length
    · subst h2; simp
    · have : L.length + 1 ≤ i := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none, this]

theorem AsgEq_tick_cons {w T t : List Bool} (h : Bool) (hA : AsgEq w T (h :: t)) :
    AsgEq w (h :: T) t := by
  intro i
  have := hA i
  simpa [List.reverse_cons, List.append_assoc] using this

theorem AsgEq_tick_nil {w T : List Bool} (hA : AsgEq w T []) : AsgEq w (false :: T) [] := by
  intro i
  have := hA i
  simp only [List.append_nil] at this ⊢
  rw [List.reverse_cons, getD_append_false]
  exact this

theorem AsgEq_head {w T W : List Bool} (hA : AsgEq w T W) :
    W.head?.getD false = w.getD T.length false := by
  have := hA T.length
  rw [← this]
  cases W with
  | nil => simp [List.getD_eq_getElem?_getD]
  | cons a W => simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem AsgEq_restore {w T W : List Bool} (hA : AsgEq w T W) : AsgEq w [] (T.reverse ++ W) := by
  intro i; simpa using hA i

def vM_restoreD := loop_move vM 10 11 3 4 vreg vset (by decide) vset_vset vset_vreg rfl

/-! ## P5a: end-of-input cases -/

theorem scan_nil_eq (w : List Bool) (idx : ℕ) (sat : Bool) : scan w idx sat [] = ((idx == 0) && !sat) := by
  rw [scan]

theorem scan_one_eq (w : List Bool) (idx : ℕ) (sat b : Bool) : scan w idx sat [b] = false := by
  rw [scan]

theorem v_scan_nil (w T W : List Bool) (sat : Bool) (v : VS) (S : VStk)
    (h0 : S 0 = []) (h1 : S 1 = []) (h2 : S 2 = []) (h3 : S 3 = T) (h4 : S 4 = W) (h5 : S 5 = [])
    (hv : v.2.2 = sat) :
    ∃ k, k ≤ T.length + W.length + 8 ∧
      VF^[k] (some ⟨some 4, v, S⟩) = some ⟨none, (none, none, false), fin (scan w T.length sat [])⟩ := by
  have step1 := v4_nil v S h2
  set S1 : VStk := Function.update S 2 [] with hS1
  have s1_0 : S1 0 = [] := by simp [hS1, Function.update_of_ne, h0]
  have s1_1 : S1 1 = [] := by simp [hS1, Function.update_of_ne, h1]
  have s1_2 : S1 2 = [] := by simp [hS1]
  have s1_3 : S1 3 = T := by simp [hS1, Function.update_of_ne, h3]
  have s1_4 : S1 4 = W := by simp [hS1, Function.update_of_ne, h4]
  have s1_5 : S1 5 = [] := by simp [hS1, Function.update_of_ne, h5]
  have step2 := v12_step ((none : Option Bool), (none : Option Bool), v.2.2) S1
  by_cases hc : T = [] ∧ sat = false
  · obtain ⟨hT, hsat⟩ := hc
    subst hT; subst hsat
    have hlab : (if (S1 3).head?.isNone && !((none : Option Bool), (none : Option Bool), v.2.2).2.2 then (17 : Fin 19) else 13) = 17 := by
      simp [s1_3, hv]
    rw [hlab] at step2
    have acc := v_accept ((S1 3).head?, (none : Option Bool), v.2.2) S1 s1_0 s1_1 s1_2 s1_3 s1_5
    have hs : scan w ([] : List Bool).length false [] = true := by simp [scan_nil_eq]
    rw [hs]
    exact ⟨(1 + ((S1 4).length + 1)) + 1 + 1, by simp [s1_4]; omega,
      v_trans (v_one step1) (v_trans (v_one step2) acc)⟩
  · have hlab : (if (S1 3).head?.isNone && !((none : Option Bool), (none : Option Bool), v.2.2).2.2 then (17 : Fin 19) else 13) = 13 := by
      simp only [s1_3, hv]
      by_cases hT : T = []
      · subst hT
        have : sat = true := by
          by_contra hne; exact hc ⟨rfl, by simpa using hne⟩
        simp [this]
      · cases T <;> simp_all
    rw [hlab] at step2
    have rej := v_reject ((S1 3).head?, (none : Option Bool), v.2.2) S1 s1_0 s1_1 s1_5
    have hs : scan w T.length sat [] = false := by
      rw [scan_nil_eq]
      by_cases hT : T = []
      · subst hT
        have : sat = true := by
          by_contra hne; exact hc ⟨rfl, by simpa using hne⟩
        simp [this]
      · have : T.length ≠ 0 := by intro h; exact hT (List.length_eq_zero_iff.mp h)
        simp [this]
    rw [hs]
    exact ⟨(1 + (((S1 3).length + 1) + (((S1 4).length + 1) + ((S1 2).length + 1)))) + 1 + 1,
      by simp [s1_3, s1_4, s1_2]; omega,
      v_trans (v_one step1) (v_trans (v_one step2) rej)⟩

theorem v_scan_one (w T W : List Bool) (sat : Bool) (v : VS) (S : VStk) (b : Bool)
    (h0 : S 0 = []) (h1 : S 1 = []) (h2 : S 2 = [b]) (h3 : S 3 = T) (h4 : S 4 = W) (h5 : S 5 = []) :
    ∃ k, k ≤ T.length + W.length + 8 ∧
      VF^[k] (some ⟨some 4, v, S⟩) = some ⟨none, (none, none, false), fin (scan w T.length sat [b])⟩ := by
  have step1 := v4_one v S b h2
  set S1 : VStk := Function.update S 2 [] with hS1
  have s1_0 : S1 0 = [] := by simp [hS1, Function.update_of_ne, h0]
  have s1_1 : S1 1 = [] := by simp [hS1, Function.update_of_ne, h1]
  have s1_2 : S1 2 = [] := by simp [hS1]
  have s1_3 : S1 3 = T := by simp [hS1, Function.update_of_ne, h3]
  have s1_4 : S1 4 = W := by simp [hS1, Function.update_of_ne, h4]
  have s1_5 : S1 5 = [] := by simp [hS1, Function.update_of_ne, h5]
  have rej := v_reject (some b, (none : Option Bool), v.2.2) S1 s1_0 s1_1 s1_5
  rw [scan_one_eq]
  exact ⟨(1 + (((S1 3).length + 1) + (((S1 4).length + 1) + ((S1 2).length + 1)))) + 1,
    by simp [s1_3, s1_4, s1_2]; omega, v_trans (v_one step1) rej⟩

/-- Size bound used by the scan induction. -/
def SB (l s : ℕ) : ℕ := (l + 1) * (s + l + 8)

/-! ## P5b: scan equations per token and size inequalities -/

theorem scan_A (w : List Bool) (idx : ℕ) (sat : Bool) (r : List Bool) :
    scan w idx sat (false :: false :: r) = scan w (idx + 1) sat r := by rw [scan]
theorem scan_B (w : List Bool) (idx : ℕ) (sat : Bool) (r : List Bool) :
    scan w idx sat (false :: true :: r) = scan w 0 (sat || w.getD idx false) r := by rw [scan]
theorem scan_C (w : List Bool) (idx : ℕ) (sat : Bool) (r : List Bool) :
    scan w idx sat (true :: false :: r) = scan w 0 (sat || !(w.getD idx false)) r := by rw [scan]
theorem scan_D (w : List Bool) (idx : ℕ) (sat : Bool) (r : List Bool) :
    scan w idx sat (true :: true :: r) = (if sat then scan w 0 false r else false) := by rw [scan]

theorem SB_A (r s : ℕ) : SB r (s + 1) + 2 ≤ SB (r + 2) s := by
  unfold SB; nlinarith [Nat.zero_le r, Nat.zero_le s]
theorem SB_mono (r s : ℕ) : SB r s ≤ SB r (s + 1) := by
  unfold SB; nlinarith [Nat.zero_le r, Nat.zero_le s]
theorem SB_lit (r s t : ℕ) (ht : t ≤ s) : SB r s + t + 4 ≤ SB (r + 2) s := by
  unfold SB; nlinarith [Nat.zero_le r, Nat.zero_le s, Nat.zero_le t]
theorem SB_rej (r s t : ℕ) (ht : t ≤ s) : t + s + r + 9 ≤ SB (r + 2) s := by
  unfold SB; nlinarith [Nat.zero_le r, Nat.zero_le s, Nat.zero_le t]

theorem upd2_facts (S : VStk) (r T W : List Bool) (h0 : S 0 = []) (h1 : S 1 = []) (h3 : S 3 = T)
    (h4 : S 4 = W) (h5 : S 5 = []) :
    (Function.update S 2 r) 0 = [] ∧ (Function.update S 2 r) 1 = [] ∧ (Function.update S 2 r) 2 = r ∧
    (Function.update S 2 r) 3 = T ∧ (Function.update S 2 r) 4 = W ∧ (Function.update S 2 r) 5 = [] := by
  simp [Function.update_of_ne, h0, h1, h3, h4, h5]

theorem v_scan (w : List Bool) : ∀ (n : ℕ) (xs T W : List Bool) (sat : Bool) (v : VS) (S : VStk),
    xs.length = n → S 0 = [] → S 1 = [] → S 2 = xs → S 3 = T → S 4 = W → S 5 = [] → v.2.2 = sat →
    AsgEq w T W →
    ∃ k, k ≤ SB xs.length (T.length + W.length) ∧
      VF^[k] (some ⟨some 4, v, S⟩) = some ⟨none, (none, none, false), fin (scan w T.length sat xs)⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs T W sat v S hn h0 h1 h2 h3 h4 h5 hv hA
    match xs, hn, h2 with
    | [], hn, h2 =>
      obtain ⟨k, hk, hrun⟩ := v_scan_nil w T W sat v S h0 h1 h2 h3 h4 h5 hv
      exact ⟨k, by simp [SB]; omega, hrun⟩
    | [b], hn, h2 =>
      obtain ⟨k, hk, hrun⟩ := v_scan_one w T W sat v S b h0 h1 h2 h3 h4 h5
      exact ⟨k, by simp [SB] at hk ⊢; nlinarith, hrun⟩
    | b1 :: b2 :: r, hn, h2 =>
      have hlt : r.length < n := by simp at hn; omega
      have hlen : (b1 :: b2 :: r).length = r.length + 2 := by simp
      cases b1 <;> cases b2
      · -- A: tick
        have step1 := v4_pair v S false false r h2
        obtain ⟨s1_0, s1_1, s1_2, s1_3, s1_4, s1_5⟩ := upd2_facts S r T W h0 h1 h3 h4 h5
        have e : scan w T.length sat (false :: false :: r) = scan w (T.length + 1) sat r := scan_A w _ _ _
        rw [e, hlen]
        cases W with
        | nil =>
          have step2 := v5_nil (some false, some false, v.2.2) (Function.update S 2 r) s1_4
          obtain ⟨k', hk', hrun'⟩ := ih r.length hlt r (false :: T) [] sat (none, some false, v.2.2)
            (Function.update (Function.update (Function.update S 2 r) 4 []) 3 (false :: Function.update S 2 r 3))
            rfl (by simp [Function.update_of_ne, h0]) (by simp [Function.update_of_ne, h1])
            (by simp [Function.update_of_ne, s1_2]) (by simp [h3]) (by simp [Function.update_of_ne])
            (by simp [Function.update_of_ne, h5]) hv (AsgEq_tick_nil hA)
          have hk'' : k' ≤ SB r.length (T.length + ([] : List Bool).length + 1) := by simpa using hk'
          have hb := SB_A r.length (T.length + ([] : List Bool).length)
          refine ⟨(k' + 1) + 1, by omega, ?_⟩
          exact v_trans (v_one step1) (v_trans (v_one step2) hrun')
        | cons h t =>
          have step2 := v5_cons (some false, some false, v.2.2) (Function.update S 2 r) h t s1_4
          obtain ⟨k', hk', hrun'⟩ := ih r.length hlt r (h :: T) t sat (some h, some false, v.2.2)
            (Function.update (Function.update (Function.update S 2 r) 4 t) 3 (h :: Function.update S 2 r 3))
            rfl (by simp [Function.update_of_ne, h0]) (by simp [Function.update_of_ne, h1])
            (by simp [Function.update_of_ne, s1_2]) (by simp [h3]) (by simp [Function.update_of_ne])
            (by simp [Function.update_of_ne, h5]) hv (AsgEq_tick_cons h hA)
          have e2 : (h :: T).length + t.length = T.length + (h :: t).length := by simp; omega
          rw [e2] at hk'
          have hb := SB_A r.length (T.length + (h :: t).length)
          have hm := SB_mono r.length (T.length + (h :: t).length)
          refine ⟨(k' + 1) + 1, by omega, ?_⟩
          exact v_trans (v_one step1) (v_trans (v_one step2) hrun')
      · -- B: positive literal
        have step1 := v4_pair v S false true r h2
        obtain ⟨s1_0, s1_1, s1_2, s1_3, s1_4, s1_5⟩ := upd2_facts S r T W h0 h1 h3 h4 h5
        have step2 := v6_step (some false, some true, v.2.2) (Function.update S 2 r)
        obtain ⟨S2, f3, f4, f5, run2⟩ := vM_restoreA ((Function.update S 2 r) 3)
          (((Function.update S 2 r) 4).head?, some true,
            v.2.2 || (((Function.update S 2 r) 4).head?).getD false) (Function.update S 2 r) rfl
        have t0 : S2 0 = [] := by rw [f5 0 (by decide) (by decide)]; exact s1_0
        have t1 : S2 1 = [] := by rw [f5 1 (by decide) (by decide)]; exact s1_1
        have t2 : S2 2 = r := by rw [f5 2 (by decide) (by decide)]; exact s1_2
        have t5 : S2 5 = [] := by rw [f5 5 (by decide) (by decide)]; exact s1_5
        have t4 : S2 4 = T.reverse ++ W := by rw [f4, s1_3, s1_4]
        have hval : ((Function.update S 2 r) 4).head?.getD false = w.getD T.length false := by
          rw [s1_4]; exact AsgEq_head hA
        have hvs : (vset (((Function.update S 2 r) 4).head?, some true,
            v.2.2 || (((Function.update S 2 r) 4).head?).getD false) none).2.2 =
            (sat || w.getD T.length false) := by
          show (v.2.2 || ((Function.update S 2 r) 4).head?.getD false) = (sat || w.getD T.length false)
          rw [hv, hval]
        obtain ⟨k', hk', hrun'⟩ := ih r.length hlt r [] (T.reverse ++ W) (sat || w.getD T.length false)
          (vset (((Function.update S 2 r) 4).head?, some true,
            v.2.2 || (((Function.update S 2 r) 4).head?).getD false) none)
          S2 rfl t0 t1 t2 f3 t4 t5 hvs (AsgEq_restore hA)
        have e : scan w T.length sat (false :: true :: r) = scan w 0 (sat || w.getD T.length false) r :=
          scan_B w _ _ _
        have hk'' : k' ≤ SB r.length (T.length + W.length) := by simpa using hk'
        have hb := SB_lit r.length (T.length + W.length) T.length (by omega)
        rw [e, hlen]
        refine ⟨((k' + ((Function.update S 2 r 3).length + 1)) + 1) + 1, ?_,
          v_trans (v_one step1) (v_trans (v_one step2) (v_trans run2 hrun'))⟩
        rw [s1_3]; omega
      · -- C: negative literal
        have step1 := v4_pair v S true false r h2
        obtain ⟨s1_0, s1_1, s1_2, s1_3, s1_4, s1_5⟩ := upd2_facts S r T W h0 h1 h3 h4 h5
        have step2 := v7_step (some true, some false, v.2.2) (Function.update S 2 r)
        obtain ⟨S2, f3, f4, f5, run2⟩ := vM_restoreA ((Function.update S 2 r) 3)
          (((Function.update S 2 r) 4).head?, some false,
            v.2.2 || !(((Function.update S 2 r) 4).head?).getD false) (Function.update S 2 r) rfl
        have t0 : S2 0 = [] := by rw [f5 0 (by decide) (by decide)]; exact s1_0
        have t1 : S2 1 = [] := by rw [f5 1 (by decide) (by decide)]; exact s1_1
        have t2 : S2 2 = r := by rw [f5 2 (by decide) (by decide)]; exact s1_2
        have t5 : S2 5 = [] := by rw [f5 5 (by decide) (by decide)]; exact s1_5
        have t4 : S2 4 = T.reverse ++ W := by rw [f4, s1_3, s1_4]
        have hval : ((Function.update S 2 r) 4).head?.getD false = w.getD T.length false := by
          rw [s1_4]; exact AsgEq_head hA
        have hvs : (vset (((Function.update S 2 r) 4).head?, some false,
            v.2.2 || !(((Function.update S 2 r) 4).head?).getD false) none).2.2 =
            (sat || !(w.getD T.length false)) := by
          show (v.2.2 || !(((Function.update S 2 r) 4).head?.getD false)) = (sat || !(w.getD T.length false))
          rw [hv, hval]
        obtain ⟨k', hk', hrun'⟩ := ih r.length hlt r [] (T.reverse ++ W) (sat || !(w.getD T.length false))
          (vset (((Function.update S 2 r) 4).head?, some false,
            v.2.2 || !(((Function.update S 2 r) 4).head?).getD false) none)
          S2 rfl t0 t1 t2 f3 t4 t5 hvs (AsgEq_restore hA)
        have e : scan w T.length sat (true :: false :: r) = scan w 0 (sat || !(w.getD T.length false)) r :=
          scan_C w _ _ _
        have hk'' : k' ≤ SB r.length (T.length + W.length) := by simpa using hk'
        have hb := SB_lit r.length (T.length + W.length) T.length (by omega)
        rw [e, hlen]
        refine ⟨((k' + ((Function.update S 2 r 3).length + 1)) + 1) + 1, ?_,
          v_trans (v_one step1) (v_trans (v_one step2) (v_trans run2 hrun'))⟩
        rw [s1_3]; omega
      · -- D: end of clause
        have step1 := v4_pair v S true true r h2
        obtain ⟨s1_0, s1_1, s1_2, s1_3, s1_4, s1_5⟩ := upd2_facts S r T W h0 h1 h3 h4 h5
        have step2 := v8_step (some true, some true, v.2.2) (Function.update S 2 r)
        obtain ⟨S2, f3, f4, f5, run2⟩ := vM_restoreD ((Function.update S 2 r) 3)
          (some true, some true, v.2.2) (Function.update S 2 r) rfl
        have t0 : S2 0 = [] := by rw [f5 0 (by decide) (by decide)]; exact s1_0
        have t1 : S2 1 = [] := by rw [f5 1 (by decide) (by decide)]; exact s1_1
        have t2 : S2 2 = r := by rw [f5 2 (by decide) (by decide)]; exact s1_2
        have t5 : S2 5 = [] := by rw [f5 5 (by decide) (by decide)]; exact s1_5
        have t4 : S2 4 = T.reverse ++ W := by rw [f4, s1_3, s1_4]
        rw [scan_D, hlen]
        by_cases hs : sat = true
        · subst hs
          have hv11 : (vset (some true, some true, v.2.2) none).2.2 = true := by simp [vset, hv]
          have step3 := v11_sat (vset (some true, some true, v.2.2) none) S2 hv11
          obtain ⟨k', hk', hrun'⟩ := ih r.length hlt r [] (T.reverse ++ W) false
            ((vset (some true, some true, v.2.2) none).1, (vset (some true, some true, v.2.2) none).2.1, false)
            S2 rfl t0 t1 t2 f3 t4 t5 rfl (AsgEq_restore hA)
          have hk'' : k' ≤ SB r.length (T.length + W.length) := by simpa using hk'
          have hb := SB_lit r.length (T.length + W.length) T.length (by omega)
          simp only [if_true]
          refine ⟨(((k' + 1) + ((Function.update S 2 r 3).length + 1)) + 1) + 1, ?_,
            v_trans (v_one step1) (v_trans (v_one step2) (v_trans run2 (v_trans (v_one step3) hrun')))⟩
          rw [s1_3]; omega
        · have hsf : sat = false := by simpa using hs
          subst hsf
          have hv11 : (vset (some true, some true, v.2.2) none).2.2 = false := by simp [vset, hv]
          have step3 := v11_unsat (vset (some true, some true, v.2.2) none) S2 hv11
          have rej := v_reject (vset (some true, some true, v.2.2) none) S2 t0 t1 t5
          simp only [Bool.false_eq_true, if_false]
          refine ⟨((1 + (((S2 3).length + 1) + (((S2 4).length + 1) + ((S2 2).length + 1)))) + 1 +
              ((Function.update S 2 r 3).length + 1)) + 1 + 1, ?_,
            v_trans (v_one step1) (v_trans (v_one step2) (v_trans run2 (v_trans (v_one step3) rej)))⟩
          have hb := SB_rej r.length (T.length + W.length) T.length (by omega)
          rw [s1_3, f3, t4, t2]
          simp only [List.length_nil, List.length_append, List.length_reverse]
          omega
