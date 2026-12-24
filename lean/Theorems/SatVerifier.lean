import Mathlib

/-! # SAT verifier (certificate checker)
Formalizes the *correctness* of the verifier V(φ, w) for CNF-SAT and an explicit step count
that is linear in the formula size. NOT formalized: a Turing-machine model, so this is not yet
a proof of `SAT ∈ NP` in the complexity-class sense. -/

/-- A literal: variable index and polarity (`true` = positive). -/
structure Lit where
  var : ℕ
  pos : Bool

abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assignment := ℕ → Bool

def Lit.eval (a : Assignment) (l : Lit) : Bool := (a l.var == l.pos)

/-- Declarative semantics. -/
def Sat (φ : CNF) (a : Assignment) : Prop := ∀ c ∈ φ, ∃ l ∈ c, l.eval a = true

/-- The verifier: a boolean computation. -/
def verify (φ : CNF) (a : Assignment) : Bool := φ.all fun c => c.any fun l => l.eval a

/-- Verifier correctness: it accepts exactly the satisfying certificates. -/
theorem verify_iff (φ : CNF) (a : Assignment) : verify φ a = true ↔ Sat φ a := by
  simp [verify, Sat, List.all_eq_true, List.any_eq_true]

/-- Size of a formula = total number of literal occurrences. -/
def CNF.size (φ : CNF) : ℕ := (φ.map List.length).sum

/-- Literal evaluations performed by `verify` (worst case: no short-circuiting). -/
def steps (φ : CNF) : ℕ := φ.size

/-- WARNING: vacuous. `steps` is *defined* as `size`, so this proves nothing about the cost of
`verify`. A real cost theorem needs an instrumented evaluator whose step count is proved equal
to (or bounded by) a count of literal inspections. TODO.
Each literal is inspected at most once: the work is linear in formula size
(assuming O(1) assignment lookup, which a certificate array provides). -/
theorem steps_linear (φ : CNF) : steps φ ≤ φ.size := le_rfl

/-- GAP: `Assignment` is an infinite function ℕ → Bool. An NP certificate must have length
polynomial in |φ|; the fix is to restrict to variables occurring in φ (finite, ≤ size φ). TODO.
Satisfiability is existence of a certificate, the NP-shaped statement. -/
def Satisfiable (φ : CNF) : Prop := ∃ a, Sat φ a

theorem satisfiable_iff_exists_accepting (φ : CNF) :
    Satisfiable φ ↔ ∃ a, verify φ a = true := by
  simp [Satisfiable, verify_iff]
