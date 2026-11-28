module

public import LinePackings.Coherence
public import LinePackings.Constructions
public import LinePackings.Geometry.Gram.GramCongruence

/-!
# Zero-coherence packings

When the number of lines is at most the dimension, the coordinate axes attain
coherence zero. Every unit family attaining zero is orthonormal, so equality
of Gram matrices gives its complete classification by ambient rigid motions.
-/

public section

namespace LinePackings

/-- An orthonormal family represents distinct unoriented lines. -/
theorem isLinePacking_of_orthonormal {d N : ℕ} {X : Configuration d N}
    (hX : Orthonormal ℝ X) : IsLinePacking X := by
  refine ⟨hX.norm_eq_one, ?_⟩
  intro i j hij
  refine ⟨hX.linearIndependent.injective.ne hij, ?_⟩
  intro heq
  have hzero := hX.inner_eq_zero hij
  rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hX.norm_eq_one, one_pow] at hzero
  exact (neg_ne_zero.mpr one_ne_zero) hzero

/-- The first `N` coordinate vectors form an orthonormal family in dimension `d`. -/
theorem coordinateAxes_orthonormal {d N : ℕ} (h : N ≤ d) :
    Orthonormal ℝ (coordinateAxes h) :=
  EuclideanSpace.orthonormal_single.comp (Fin.castLE h) (Fin.castLE_injective h)

theorem coordinateAxes_isLinePacking {d N : ℕ} (h : N ≤ d) :
    IsLinePacking (coordinateAxes h) :=
  isLinePacking_of_orthonormal (coordinateAxes_orthonormal h)

theorem coherence_coordinateAxes {d N : ℕ} (h : N ≤ d) :
    coherence (coordinateAxes h) = 0 := by
  apply (coherence_eq_zero_iff _).mpr
  intro i j hij
  exact (coordinateAxes_orthonormal h).inner_eq_zero hij

/-- Every unit family of zero coherence is congruent to the coordinate axes. -/
theorem coherence_eq_zero_iff_congruent_coordinateAxes {d N : ℕ}
    (h : N ≤ d) {X : Configuration d N} (hX : ∀ i, ‖X i‖ = 1) :
    coherence X = 0 ↔ Congruent X (coordinateAxes h) := by
  have haxes := coordinateAxes_orthonormal h
  rw [← gramMatches_gram_iff_congruent]
  constructor
  · intro hc
    have horth : Orthonormal ℝ X :=
      ⟨hX, fun _ _ hij => (coherence_eq_zero_iff X).mp hc _ _ hij⟩
    refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    intro i j
    simpa only [Equiv.refl_apply, one_mul, gram, Matrix.gram_apply] using
      (orthonormal_iff_ite.mp horth i j).trans (orthonormal_iff_ite.mp haxes i j).symm
  · rintro ⟨e, ε, _, hgram⟩
    apply (coherence_eq_zero_iff X).mpr
    intro i j hij
    have hzero := haxes.inner_eq_zero (e.symm.injective.ne hij)
    simpa only [Equiv.apply_symm_apply, gram, Matrix.gram_apply, hzero, mul_zero] using
      hgram (e.symm i) (e.symm j)

/-- Coordinate axes attain the smallest possible coherence when `N ≤ d`. -/
theorem isLeast_coherenceSpectrum_zero {d N : ℕ} (h : N ≤ d) :
    IsLeast (coherenceSpectrum d N) 0 := by
  refine ⟨⟨coordinateAxes h, coordinateAxes_isLinePacking h, coherence_coordinateAxes h⟩, ?_⟩
  rintro c ⟨X, _, rfl⟩
  exact coherence_nonneg X

/-- Optimality and complete classification for one line in three dimensions. -/
theorem optimality_classification_one :
    IsLeast (coherenceSpectrum 3 1) 0 ∧
      ∀ X : Configuration 3 1, IsLinePacking X →
        (coherence X = 0 ↔ Congruent X (coordinateAxes (by decide : 1 ≤ 3))) := by
  exact ⟨isLeast_coherenceSpectrum_zero (by decide),
    fun _ hX => coherence_eq_zero_iff_congruent_coordinateAxes (by decide) hX.1⟩

/-- Optimality and complete classification for two lines in three dimensions. -/
theorem optimality_classification_two :
    IsLeast (coherenceSpectrum 3 2) 0 ∧
      ∀ X : Configuration 3 2, IsLinePacking X →
        (coherence X = 0 ↔ Congruent X (coordinateAxes (by decide : 2 ≤ 3))) := by
  exact ⟨isLeast_coherenceSpectrum_zero (by decide),
    fun _ hX => coherence_eq_zero_iff_congruent_coordinateAxes (by decide) hX.1⟩

/-- Optimality and complete classification for three lines in three dimensions. -/
theorem optimality_classification_three :
    IsLeast (coherenceSpectrum 3 3) 0 ∧
      ∀ X : Configuration 3 3, IsLinePacking X →
        (coherence X = 0 ↔ Congruent X (coordinateAxes (by decide : 3 ≤ 3))) := by
  exact ⟨isLeast_coherenceSpectrum_zero (by decide),
    fun _ hX => coherence_eq_zero_iff_congruent_coordinateAxes (by decide) hX.1⟩

end LinePackings
