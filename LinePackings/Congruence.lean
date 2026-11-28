module

public import LinePackings.Coherence
public import LinePackings.Geometry.Gram.GramCongruence

/-! # Congruence operations and coherence invariance -/

public section

namespace LinePackings

theorem Congruent.symm {d N : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) : Congruent Y X := by
  rcases h with ⟨U, e, ε, hε, hY⟩
  refine ⟨U.symm, e.symm, fun i => ε (e.symm i), fun i => hε _, ?_⟩
  intro i
  rw [hY (e.symm i)]
  rcases hε (e.symm i) with hi | hi <;>
    simp only [hi, one_smul, neg_one_smul, map_neg,
      LinearIsometryEquiv.symm_apply_apply, Equiv.apply_symm_apply, neg_neg]

theorem Congruent.trans {d N : ℕ} {X Y Z : Configuration d N}
    (hXY : Congruent X Y) (hYZ : Congruent Y Z) : Congruent X Z := by
  rcases hXY with ⟨U, e, ε, hε, hY⟩
  rcases hYZ with ⟨V, f, η, hη, hZ⟩
  refine ⟨U.trans V, f.trans e, fun i => η i * ε (f i), ?_, ?_⟩
  · intro i
    rcases hη i with hi | hi <;> rcases hε (f i) with hj | hj <;>
      simp only [hi, hj, one_mul, neg_mul, mul_neg, neg_neg, or_true, true_or]
  · intro i
    rw [hZ i, hY (f i)]
    simp only [map_smul, smul_smul, LinearIsometryEquiv.trans_apply, Equiv.trans_apply]

/-- Independent representative signs give congruent unoriented configurations. -/
theorem congruent_signs {d N : ℕ} (X : Configuration d N) (ε : Fin N → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : Congruent X (fun i => ε i • X i) := by
  refine ⟨LinearIsometryEquiv.refl ℝ _, Equiv.refl _, ε, hε, ?_⟩
  intro i
  rfl

/-- Relabelling the representatives preserves the unoriented configuration. -/
theorem congruent_reindex {d N : ℕ} (X : Configuration d N) (e : Equiv.Perm (Fin N)) :
    Congruent X (X ∘ e) := by
  refine ⟨LinearIsometryEquiv.refl ℝ _, e, fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  intro i
  exact (one_smul ℝ (X (e i))).symm

/-- Equal labelled Gram matrices are a special case of line congruence. -/
theorem congruent_of_inner_eq {d N : ℕ} (X Y : Configuration d N)
    (h : ∀ i j, inner ℝ (X i) (X j) = inner ℝ (Y i) (Y j)) : Congruent X Y := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_gram_eq X Y h
  refine ⟨U, Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  intro i
  simpa only [one_smul, Equiv.refl_apply] using (hU i).symm

/-- Orthogonal transformations, relabelling, and representative signs preserve coherence. -/
theorem Congruent.coherence_eq {d N : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) : coherence X = coherence Y := by
  rcases h with ⟨U, e, ε, hε, hY⟩
  have habs (i j : Fin N) :
      |inner ℝ (Y i) (Y j)| = |inner ℝ (X (e i)) (X (e j))| := by
    rw [hY i, hY j, real_inner_smul_left, real_inner_smul_right, U.inner_map_map]
    rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
      simp only [hi, hj, one_mul, neg_mul, mul_neg, neg_neg, abs_neg]
  apply le_antisymm
  · apply (coherence_le_iff X (coherence_nonneg Y)).mpr
    intro i j hij
    have hb := abs_inner_le_coherence Y (e.symm.injective.ne hij)
    rw [habs] at hb
    simpa only [Equiv.apply_symm_apply] using hb
  · apply (coherence_le_iff Y (coherence_nonneg X)).mpr
    intro i j hij
    rw [habs]
    exact abs_inner_le_coherence X (e.injective.ne hij)

end LinePackings
