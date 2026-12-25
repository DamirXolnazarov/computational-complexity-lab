import Mathlib

/-! # P, NP and the statement `P = NP` on binary strings, in Mathlib's TM2 model.

Languages are sets of `List Bool`. Decision = a TM2 that outputs the one-bit string `[decide (x ∈ L)]`
within `time.eval |x|` steps for a polynomial `time` (Mathlib's `TM2ComputableInPolyTime`).
NOTE: this file only STATES things. The only polytime machine Mathlib provides is the identity, so
proving that any concrete language (e.g. SAT) is in P or NP at this level is future work.
Nothing here is a claim about whether `PeqNP` holds. -/

open Turing
open scoped Classical

/-- One-bit output encoding of a Boolean. -/
def bitEnc (b : Bool) : List Bool := [b]

/-- `L ∈ P`: decided by a polynomial-time TM2. -/
def InP (L : Set (List Bool)) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) bitEnc
    (fun x => decide (x ∈ L)))

/-- Unambiguous pairing of two bit strings: double each bit of `x`, then `[true,false]`, then `w`.
Injective; computable in linear time (not formalized). -/
def pairEnc (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [b, b]) ++ [true, false] ++ w

/-- `L ∈ NP` (verifier form): a polynomial-time decidable relation `R` and a polynomial `p`
such that `x ∈ L ↔ ∃ w, |w| ≤ p(|x|) ∧ R(x,w)`. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (R : Set (List Bool)) (p : Polynomial ℕ), InP R ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ pairEnc x w ∈ R

/-- The question: does every NP language lie in P? Open. We do NOT assert or deny it. -/
def PeqNP : Prop := ∀ L : Set (List Bool), InNP L → InP L

/-- The easy inclusion's statement `P ⊆ NP`. Its proof needs a poly-time TM that reads `pairEnc x w`
and discards `w`; Mathlib has no TM composition library, so this is left as a stated target. -/
def PsubNP : Prop := ∀ L : Set (List Bool), InP L → InNP L

/-- The pairing is injective: input and witness can be recovered. -/
theorem pairEnc_inj : ∀ (x x' w w' : List Bool), pairEnc x w = pairEnc x' w' → x = x' ∧ w = w' := by
  intro x
  induction x with
  | nil =>
    intro x' w w' h
    cases x' with
    | nil => simpa [pairEnc] using h
    | cons b xs => cases b <;> simp [pairEnc] at h
  | cons b xs ih =>
    intro x' w w' h
    cases x' with
    | nil => cases b <;> simp [pairEnc] at h
    | cons b' xs' =>
      simp only [pairEnc, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨hb, -, h⟩ := h
      have := ih xs' w w' (by simpa [pairEnc] using h)
      subst hb
      simp [this.1, this.2]
