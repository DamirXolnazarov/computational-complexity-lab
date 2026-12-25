import Mathlib
import Theorems.SatVerifier

/-! # Search-to-decision for SAT (self-reducibility)
If `D` correctly decides satisfiability of CNFs, then fixing variables one at a time, each time
keeping a satisfiable branch, produces a satisfying assignment using exactly one `D`-call per
variable. This is the combinatorial core of "P = NP ⇒ SAT search is polynomial-time".
Not formalized: any complexity bound on *running* the procedure (only the oracle-call count). -/

/-- Substitute `x := b` in a clause: `none` if the clause becomes true, else drop falsified literals. -/
def substClause (x : ℕ) (b : Bool) (c : Clause) : Option Clause :=
  if c.any (fun l => l.var == x && l.pos == b) then none else some (c.filter (fun l => l.var != x))

/-- Substitute `x := b` in a CNF. -/
def subst (x : ℕ) (b : Bool) (φ : CNF) : CNF := φ.filterMap (substClause x b)

theorem sat_subst_iff (x : ℕ) (b : Bool) (φ : CNF) (a : Assignment) :
    Sat (subst x b φ) a ↔ Sat φ (Function.update a x b) := by
  constructor
  · intro h c hc
    by_cases hs : c.any (fun l => l.var == x && l.pos == b) = true
    · obtain ⟨l, hl, hl2⟩ := List.any_eq_true.mp hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hl2
      exact ⟨l, hl, by simp [Lit.eval, hl2.1, hl2.2]⟩
    · have hmem : c.filter (fun l => l.var != x) ∈ subst x b φ :=
        List.mem_filterMap.mpr ⟨c, hc, by simp [substClause, hs]⟩
      obtain ⟨l, hl, he⟩ := h _ hmem
      have hl' := List.mem_filter.mp hl
      have hne : l.var ≠ x := by simpa using hl'.2
      exact ⟨l, hl'.1, by simpa [Lit.eval, Function.update_of_ne hne] using he⟩
  · intro h c' hc'
    obtain ⟨c, hc, hsub⟩ := List.mem_filterMap.mp hc'
    by_cases hs : c.any (fun l => l.var == x && l.pos == b) = true
    · simp [substClause, hs] at hsub
    · rw [substClause, if_neg hs] at hsub
      have hsub2 := Option.some.inj hsub
      subst hsub2
      obtain ⟨l, hl, he⟩ := h c hc
      by_cases hv : l.var = x
      · exfalso
        apply hs
        refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
        have : b = l.pos := by simpa [Lit.eval, hv] using he
        simp [hv, this]
      · exact ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hv⟩,
          by simpa [Lit.eval, Function.update_of_ne hv] using he⟩

/-- Some value of `x` keeps a satisfiable formula satisfiable. -/
theorem sat_exists_bit (x : ℕ) (φ : CNF) (h : Satisfiable φ) :
    ∃ b, Satisfiable (subst x b φ) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a x, a, (sat_subst_iff x (a x) φ a).mpr (by simpa using ha)⟩

/-- Assignment built from a list of fixed variables (later entries override earlier ones). -/
def assignOf : List (ℕ × Bool) → Assignment
  | [] => fun _ => false
  | (x, b) :: rest => Function.update (assignOf rest) x b

/-- Self-reduction: one oracle call per variable, always keeping a branch the oracle calls satisfiable. -/
def search (D : CNF → Bool) : List ℕ → CNF → List (ℕ × Bool)
  | [], _ => []
  | x :: xs, φ =>
    let b := D (subst x true φ)
    (x, b) :: search D xs (subst x b φ)

theorem search_length (D : CNF → Bool) (vs : List ℕ) (φ : CNF) : (search D vs φ).length = vs.length := by
  induction vs generalizing φ with
  | nil => simp [search]
  | cons x xs ih => simp [search, ih]

/-- Main theorem: for a correct oracle, if φ is satisfiable and `vs` covers its variables,
the assignment produced by `search` satisfies φ. -/
theorem search_correct (D : CNF → Bool) (hD : ∀ ψ, D ψ = true ↔ Satisfiable ψ) :
    ∀ (vs : List ℕ) (φ : CNF), (∀ c ∈ φ, ∀ l ∈ c, l.var ∈ vs) → Satisfiable φ →
      Sat φ (assignOf (search D vs φ)) := by
  intro vs
  induction vs with
  | nil =>
    intro φ hcov hsat c hc
    obtain ⟨a, ha⟩ := hsat
    obtain ⟨l, hl, -⟩ := ha c hc
    exact absurd (hcov c hc l hl) (by simp)
  | cons x xs ih =>
    intro φ hcov hsat
    -- the chosen bit keeps the formula satisfiable
    have hkeep : Satisfiable (subst x (D (subst x true φ)) φ) := by
      by_cases hT : D (subst x true φ) = true
      · rw [hT]; exact (hD _).mp hT
      · have hF : D (subst x true φ) = false := by simpa using hT
        rw [hF]
        obtain ⟨b, hb⟩ := sat_exists_bit x φ hsat
        cases b
        · exact hb
        · exact absurd ((hD _).mpr hb) hT
    have hcov' : ∀ c ∈ subst x (D (subst x true φ)) φ, ∀ l ∈ c, l.var ∈ xs := by
      intro c' hc' l hl
      obtain ⟨c, hc, hsub⟩ := List.mem_filterMap.mp hc'
      by_cases hs : c.any (fun l => l.var == x && l.pos == D (subst x true φ)) = true
      · simp [substClause, hs] at hsub
      · rw [substClause, if_neg hs] at hsub
        have hsub2 := Option.some.inj hsub
        subst hsub2
        have hl' := List.mem_filter.mp hl
        have hne : l.var ≠ x := by simpa using hl'.2
        rcases List.mem_cons.mp (hcov c hc l hl'.1) with h | h
        · exact absurd h hne
        · exact h
    have hrec := ih _ hcov' hkeep
    simp only [search, assignOf]
    exact (sat_subst_iff x _ φ _).mp hrec
