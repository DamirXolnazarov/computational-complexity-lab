# Design: sequential composition of FinTM2 machines (keystone for P ⊆ NP, Karp reductions, SAT ∈ NP)

Goal: given M1, M2 : FinTM2 computing f, g in polynomial time (as `TM2ComputableInPolyTime`), build N computing g ∘ f in time poly.

## Construction N = seq M1 M2
- Stacks: K_N = K1 ⊕ K2 ⊕ {tmp}. Input stack = inl k₀¹, output stack = inr k₁². Γ_N by cases (dependent on the index).
- Labels: Λ1 ⊕ Λ2 ⊕ {xfer1, xfer2}. States: σ1 × σ2 (each half untouched by the other half).
- Phase 1: M1's statements lifted (stack index `inl k`, state first component). Lifted `halt` becomes `goto xfer1`.
  Key fact (from Mathlib `haltList`): M1's final config has var = M1.initialState, so M2 starts from its initialState.
- Phase 2 (xfer): move M1's output stack (inl k₁¹) to M2's input stack (inr k₀²) through `tmp`, **twice** (pop/push reverses order; two moves restore it). Needs a symbol conversion Γ1(k₁¹) → Γ2(k₀²): take it as hypothesis `Γ1 k₁ ≃ Γ2 k₀`, or restrict to Bool alphabets (enough for P/NP/Karp on bit strings): **decision: restrict to Bool alphabets first**, generalize later.
- Phase 3: M2's statements lifted; final halt = N's halt.

## Lemmas needed
1. `lift_stepAux`: for q : Stmt of M1, stepAux (lift q) (v,·) (embed S) = embed' (stepAux q v S) except `halt` ↦ goto xfer1. Induction on q; the pain is `Function.update` on sum-indexed dependent functions.
2. `run1`: EvalsToInTime M1 (init l) (halt l') t  ⟹  EvalsToInTime N (init l) (xfer-start config with l' on inl k₁) t.
3. `xfer`: exact step count 2·|l'| + c to reach M2's init config on l'.
4. `run2`: same as 1 for phase 2.
5. Time: t1(|l|) + 2·|f l| + c + t2(|f l|) with |f l| ≤ t1(|l|) (a machine writes ≤ 1 symbol/step; **needs proof**: output length ≤ steps+input... in fact stack height grows by ≤ 1/step in TM2 since a step may push several symbols; Stmt trees are finite so ≤ C per step, **check**), then bound by a polynomial.

## Risks
- Output-size ≤ poly(steps) lemma is NOT free in TM2 (a step is a block of operations).
- Dependent types over sum index. Mitigation: define N with a single Γ := fun k => Bool (all stacks Bool) when both machines have Bool alphabets.
- Time polynomial arithmetic in ℕ[X]: compose polynomials; use `Polynomial.eval` lemmas.

## Fallback
If the combinator proves too costly: define our own simple deterministic bit-string machine model where composition is easy, and prove equivalence-free results there, stating clearly it is a different model.
