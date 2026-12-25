import Mathlib
import Theorems.SatVerifier

/-! # SatVerifier2: honest cost + finite certificate.
Fixes two gaps flagged in SatVerifier.lean. Still NOT a Turing-machine statement: cost is the
number of literal inspections in a short-circuiting evaluator (a RAM-style count, assuming O(1)
assignment lookup). -/

/-- Instrumented clause evaluation: (result, literals inspected). -/
def evalClause (a : Assignment) : Clause → Bool × ℕ
  | [] => (false, 0)
  | l :: ls => if l.eval a then (true, 1)
               else ((evalClause a ls).1, (evalClause a ls).2 + 1)

/-- Instrumented CNF evaluation. -/
def evalCNF (a : Assignment) : CNF → Bool × ℕ
  | [] => (true, 0)
  | c :: cs =>
    if (evalClause a c).1 then ((evalCNF a cs).1, (evalClause a c).2 + (evalCNF a cs).2)
    else (false, (evalClause a c).2)

theorem evalClause_fst (a : Assignment) (c : Clause) :
    (evalClause a c).1 = c.any (fun l => l.eval a) := by
  induction c with
  | nil => simp [evalClause]
  | cons l ls ih => by_cases h : l.eval a = true <;> simp [evalClause, h, ih]

theorem evalClause_snd_le (a : Assignment) (c : Clause) : (evalClause a c).2 ≤ c.length := by
  induction c with
  | nil => simp [evalClause]
  | cons l ls ih =>
    by_cases h : l.eval a = true
    · simp [evalClause, h]
    · simp [evalClause, h]; omega

theorem verify_cons (a : Assignment) (c : Clause) (cs : CNF) :
    verify (c :: cs) a = (c.any (fun l => l.eval a) && verify cs a) := by
  simp [verify, List.all_cons]

theorem evalCNF_fst (a : Assignment) (φ : CNF) : (evalCNF a φ).1 = verify φ a := by
  induction φ with
  | nil => simp [evalCNF, verify]
  | cons c cs ih =>
    have hc := evalClause_fst a c
    rw [verify_cons, ← hc]
    by_cases h : (evalClause a c).1 = true
    · simp [evalCNF, h, ih]
    · have h' : (evalClause a c).1 = false := by simpa using h
      simp [evalCNF, h, h']

/-- Real cost theorem: the verifier inspects at most `size φ` literals. -/
theorem evalCNF_snd_le (a : Assignment) (φ : CNF) : (evalCNF a φ).2 ≤ φ.size := by
  induction φ with
  | nil => simp [evalCNF, CNF.size]
  | cons c cs ih =>
    have h1 := evalClause_snd_le a c
    have h2 : (CNF.size (c :: cs)) = c.length + CNF.size cs := by simp [CNF.size]
    by_cases h : (evalClause a c).1 = true
    · simp [evalCNF, h]; omega
    · simp [evalCNF, h]; omega

/-! ## Finite certificate -/

/-- Largest variable index occurring in φ. -/
def maxVar (φ : CNF) : ℕ := φ.flatten.foldr (fun l m => max l.var m) 0

theorem var_le_foldr (L : List Lit) (l : Lit) (h : l ∈ L) :
    l.var ≤ L.foldr (fun l m => max l.var m) 0 := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · simp
    · simp only [List.foldr_cons]; exact le_trans (ih hx) (le_max_right _ _)

theorem var_le_maxVar (φ : CNF) (c : Clause) (hc : c ∈ φ) (l : Lit) (hl : l ∈ c) :
    l.var ≤ maxVar φ :=
  var_le_foldr φ.flatten l (List.mem_flatten.mpr ⟨c, hc, hl⟩)

/-- Certificates can be taken to be a Boolean list of length `maxVar φ + 1`
(polynomial in |φ| once variables are numbered below |φ|; renaming is not formalized). -/
theorem satisfiable_iff_finite_cert (φ : CNF) :
    Satisfiable φ ↔ ∃ w : List Bool, w.length = maxVar φ + 1 ∧
      verify φ (fun v => w.getD v false) = true := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(List.range (maxVar φ + 1)).map a, by simp, ?_⟩
    rw [verify_iff]
    intro c hc
    obtain ⟨l, hl, he⟩ := ha c hc
    refine ⟨l, hl, ?_⟩
    have hv : l.var < maxVar φ + 1 := Nat.lt_succ_of_le (var_le_maxVar φ c hc l hl)
    simpa [Lit.eval, List.getD_eq_getElem?_getD, hv] using he
  · rintro ⟨w, -, hw⟩
    exact ⟨_, (verify_iff φ _).mp hw⟩
