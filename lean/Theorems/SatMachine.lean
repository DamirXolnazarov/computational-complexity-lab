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
