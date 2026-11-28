module

public import LinePackings.Basic

/-! # Elementary properties of coherence -/

public section

namespace LinePackings

theorem abs_inner_le_coherence {d N : ℕ} (X : Configuration d N)
    {i j : Fin N} (hij : i ≠ j) :
    |inner ℝ (X i) (X j)| ≤ coherence X := by
  have h := Finset.le_sup
    (f := fun p : Fin N × Fin N => ‖inner ℝ (X p.1) (X p.2)‖₊)
    (show (i, j) ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2) by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  simpa only [coe_nnNorm, Real.norm_eq_abs, coherence] using
    (NNReal.coe_le_coe.mpr h)

theorem coherence_le_iff {d N : ℕ} (X : Configuration d N)
    {c : ℝ} (hc : 0 ≤ c) :
    coherence X ≤ c ↔ ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| ≤ c := by
  constructor
  · intro h i j hij
    exact (abs_inner_le_coherence X hij).trans h
  · intro h
    change (((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).sup
      (fun p => ‖inner ℝ (X p.1) (X p.2)‖₊) : NNReal) : ℝ) ≤ (⟨c, hc⟩ : NNReal)
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro p hp
    change ‖inner ℝ (X p.1) (X p.2)‖ ≤ c
    rw [Real.norm_eq_abs]
    exact h p.1 p.2 (Finset.mem_filter.mp hp).2

theorem coherence_eq_zero_iff {d N : ℕ} (X : Configuration d N) :
    coherence X = 0 ↔ ∀ i j, i ≠ j → inner ℝ (X i) (X j) = 0 := by
  constructor
  · intro h i j hij
    exact abs_nonpos_iff.mp ((coherence_le_iff X le_rfl).mp h.le i j hij)
  · intro h
    apply le_antisymm _ (coherence_nonneg X)
    apply (coherence_le_iff X le_rfl).mpr
    intro i j hij
    rw [h i j hij, abs_zero]

theorem coherence_one {d : ℕ} (X : Configuration d 1) : coherence X = 0 := by
  apply (coherence_eq_zero_iff X).mpr
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

theorem coherence_le_one {d N : ℕ} {X : Configuration d N}
    (hX : ∀ i, ‖X i‖ = 1) : coherence X ≤ 1 := by
  apply (coherence_le_iff X zero_le_one).mpr
  intro i j _
  simpa only [hX i, hX j, one_mul] using abs_real_inner_le_norm (X i) (X j)

/-- A constant off-diagonal absolute inner product is the coherence, provided
there is at least one pair of distinct indices. -/
theorem coherence_eq_of_pairwise_abs_inner {d N : ℕ} (X : Configuration d N)
    {c : ℝ} (h : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = c)
    {i j : Fin N} (hij : i ≠ j) : coherence X = c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans_eq (h i j hij)
  apply le_antisymm
  · exact (coherence_le_iff X hc).mpr (fun a b hab => (h a b hab).le)
  · rw [← h i j hij]
    exact abs_inner_le_coherence X hij

/-- Unit representatives with coherence below one cannot represent repeated lines. -/
theorem isLinePacking_of_coherence_lt_one {d N : ℕ} (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1) : IsLinePacking X := by
  refine ⟨hX, ?_⟩
  intro i j hij
  have hlt := (abs_inner_le_coherence X hij).trans_lt hc
  constructor
  · intro heq
    rw [heq, real_inner_self_eq_norm_sq, hX j, one_pow, abs_one] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  · intro heq
    rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hX j,
      one_pow, abs_neg, abs_one] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt

end LinePackings
