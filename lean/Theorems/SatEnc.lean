import Mathlib
import Theorems.SatVerifier
import Theorems.SatVerifier2
import Theorems.PairDecoder

/-! # Bit encoding of CNF formulas and the scanning checker `chk`.
Tokens (2 bits each): A=00 (unary tick), B=01 (positive literal ends), C=10 (negative literal ends),
D=11 (clause ends). literal on variable v = A^v then B/C; clause = literals then D.
`chk x w` scans the token bits once, reading the assignment `w` (w[v], false beyond |w|). -/

inductive Tok | A | B | C | D

def Tok.bits : Tok → List Bool
  | .A => [false, false]
  | .B => [false, true]
  | .C => [true, false]
  | .D => [true, true]

def encLit (l : Lit) : List Tok := List.replicate l.var Tok.A ++ [if l.pos then Tok.B else Tok.C]
def encClause (c : Clause) : List Tok := c.flatMap encLit ++ [Tok.D]
def encCNF (φ : CNF) : List Tok := φ.flatMap encClause
/-- Bit encoding of a formula. -/
def encBits (φ : CNF) : List Bool := (encCNF φ).flatMap Tok.bits

/-- Scanner: `idx` = ticks seen in the current literal, `sat` = current clause already satisfied. -/
def scan (w : List Bool) : ℕ → Bool → List Bool → Bool
  | idx, sat, false :: false :: rest => scan w (idx + 1) sat rest
  | idx, sat, false :: true :: rest => scan w 0 (sat || w.getD idx false) rest
  | idx, sat, true :: false :: rest => scan w 0 (sat || !(w.getD idx false)) rest
  | _, sat, true :: true :: rest => if sat then scan w 0 false rest else false
  | idx, sat, [] => (idx == 0) && !sat
  | _, _, [_] => false
termination_by _ _ x => x.length

/-- The checker. -/
def chk (x w : List Bool) : Bool := scan w 0 false x

/-- Reading `k` tick tokens just advances the counter. -/
theorem scan_ticks (w : List Bool) (k idx : ℕ) (sat : Bool) (rest : List Bool) :
    scan w idx sat ((List.replicate k Tok.A).flatMap Tok.bits ++ rest) = scan w (idx + k) sat rest := by
  induction k generalizing idx with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatMap_cons, List.append_assoc]
    simp only [Tok.bits, List.cons_append, List.nil_append]
    rw [scan, ih]
    simp [Nat.add_assoc, Nat.add_comm 1 k]

/-- Semantics of one literal inside the scanner. -/
theorem scan_lit (w : List Bool) (l : Lit) (sat : Bool) (rest : List Bool) :
    scan w 0 sat ((encLit l).flatMap Tok.bits ++ rest) =
      scan w 0 (sat || l.eval (fun v => w.getD v false)) rest := by
  unfold encLit
  rw [List.flatMap_append, List.append_assoc, scan_ticks]
  cases hp : l.pos <;> simp [Tok.bits, scan, Lit.eval, hp]

/-- Semantics of one clause. -/
theorem scan_clause (w : List Bool) (c : Clause) (sat : Bool) (rest : List Bool) :
    scan w 0 sat ((encClause c).flatMap Tok.bits ++ rest) =
      if (sat || c.any fun l => l.eval (fun v => w.getD v false)) then scan w 0 false rest else false := by
  induction c generalizing sat with
  | nil => cases sat <;> simp [encClause, Tok.bits, scan]
  | cons l c ih =>
    have : encClause (l :: c) = encLit l ++ encClause c := by simp [encClause, List.flatMap_cons]
    rw [this, List.flatMap_append, List.append_assoc, scan_lit, ih]
    simp [List.any_cons, Bool.or_assoc]

/-- Semantics of a whole formula, with an arbitrary continuation. -/
theorem scan_cnf (w : List Bool) (φ : CNF) (rest : List Bool) :
    scan w 0 false ((encCNF φ).flatMap Tok.bits ++ rest) =
      (verify φ (fun v => w.getD v false) && scan w 0 false rest) := by
  induction φ with
  | nil => simp [encCNF, verify]
  | cons c φ ih =>
    have : encCNF (c :: φ) = encClause c ++ encCNF φ := by simp [encCNF, List.flatMap_cons]
    rw [this, List.flatMap_append, List.append_assoc, scan_clause]
    have hv : verify (c :: φ) (fun v => w.getD v false) =
        ((c.any fun l => l.eval (fun v => w.getD v false)) && verify φ (fun v => w.getD v false)) := by
      simp [verify, List.all_cons]
    rw [hv, ih]
    cases h : (c.any fun l => l.eval (fun v => w.getD v false)) <;> simp [h, Bool.and_assoc]

/-- The checker agrees with the verifier on encoded formulas. -/
theorem chk_encBits (φ : CNF) (w : List Bool) :
    chk (encBits φ) w = verify φ (fun v => w.getD v false) := by
  have := scan_cnf w φ []
  simpa [chk, encBits, scan] using this

/-- The SAT language over bit strings: some witness of length ≤ |x|+1 makes the checker accept. -/
def SATB : Set (List Bool) := {x | ∃ w : List Bool, w.length ≤ x.length + 1 ∧ chk x w = true}

theorem len_encLit_bits (l : Lit) : ((encLit l).flatMap Tok.bits).length = 2 * (l.var + 1) := by
  unfold encLit
  rw [List.flatMap_append]
  have h : ∀ k, ((List.replicate k Tok.A).flatMap Tok.bits).length = 2 * k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.flatMap_cons, List.length_append, ih]; simp [Tok.bits]; omega
  rw [List.length_append, h]
  cases l.pos <;> simp [Tok.bits] <;> omega

theorem foldr_max_le_sum (L : List Lit) :
    L.foldr (fun l m => max l.var m) 0 ≤ (L.map Lit.var).sum := by
  induction L with
  | nil => simp
  | cons l L ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons]; omega

theorem sum_var_le_len (φ : CNF) : (φ.flatten.map Lit.var).sum ≤ (encBits φ).length := by
  have key : ∀ c : Clause, (c.map Lit.var).sum ≤ ((encClause c).flatMap Tok.bits).length := by
    intro c
    induction c with
    | nil => simp [encClause, Tok.bits]
    | cons l c ih =>
      have : encClause (l :: c) = encLit l ++ encClause c := by simp [encClause, List.flatMap_cons]
      rw [this, List.flatMap_append, List.length_append, len_encLit_bits]
      simp only [List.map_cons, List.sum_cons]; omega
  induction φ with
  | nil => simp [encBits, encCNF]
  | cons c φ ih =>
    have : encBits (c :: φ) = (encClause c).flatMap Tok.bits ++ encBits φ := by
      simp [encBits, encCNF, List.flatMap_cons, List.flatMap_append]
    rw [this, List.length_append, List.flatten_cons, List.map_append, List.sum_append]
    exact Nat.add_le_add (key c) ih

theorem maxVar_le_len (φ : CNF) : maxVar φ ≤ (encBits φ).length :=
  le_trans (foldr_max_le_sum φ.flatten) (sum_var_le_len φ)

/-- An encoded formula is in `SATB` exactly when it is satisfiable. -/
theorem encBits_mem_SATB_iff (φ : CNF) : encBits φ ∈ SATB ↔ Satisfiable φ := by
  constructor
  · rintro ⟨w, -, hw⟩
    rw [chk_encBits] at hw
    exact ⟨_, (verify_iff φ _).mp hw⟩
  · intro h
    obtain ⟨w, hlen, hw⟩ := (satisfiable_iff_finite_cert φ).mp h
    refine ⟨w, by have := maxVar_le_len φ; omega, ?_⟩
    rw [chk_encBits]; exact hw


/-! ## Witness extraction from `pairEnc x w` -/

/-- Skip doubled-bit pairs until the separator, then return the rest. -/
def decWAux : List Bool → List Bool
  | b1 :: b2 :: rest => if b1 = b2 then decWAux rest else rest
  | _ => []
termination_by z => z.length

theorem decWAux_pairEnc (x w : List Bool) :
    decWAux (x.flatMap (fun b => [b, b]) ++ (true :: false :: w)) = w := by
  induction x with
  | nil => simp [decWAux]
  | cons b x ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [decWAux]
    simpa using ih

theorem decWAux_pairEnc' (x w : List Bool) : decWAux (pairEnc x w) = w := by
  unfold pairEnc
  rw [List.append_assoc]
  exact decWAux_pairEnc x w

/-- The relation the NP verifier must decide: decode `x` and `w` from `z`, then run the checker. -/
def chkPair (z : List Bool) : Bool := chk (dec z) (decWAux z)

theorem chkPair_pairEnc (x w : List Bool) : chkPair (pairEnc x w) = chk x w := by
  simp [chkPair, dec_pairEnc, decWAux_pairEnc']

/-- SAT in verifier form: `x ∈ SATB` iff some short witness makes `chkPair` accept `pairEnc x w`. -/
theorem SATB_iff_chkPair (x : List Bool) :
    x ∈ SATB ↔ ∃ w : List Bool, w.length ≤ x.length + 1 ∧ chkPair (pairEnc x w) = true := by
  simp [SATB, chkPair_pairEnc]
