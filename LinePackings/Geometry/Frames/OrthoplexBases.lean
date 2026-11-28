module

public import LinePackings.Geometry.Frames.ProjectorBlocks
public import LinePackings.Geometry.FiniteConfigurations
public import LinePackings.Geometry.FlatDirections
public import LinePackings.DimensionThree.Elementary
public import LinePackings.DimensionThree.Four.Optimality
import Mathlib.Tactic.NormNum

/-! Optimality and unique classification for seven lines in R³ and twelve lines in R⁴. -/

public section
namespace LinePackings

private theorem coherence_axes_append_le {d K : ℕ} (Y : Configuration d K) {c : ℝ}
    (hc : 0 ≤ c) (hY : coherence Y ≤ c) (hcoord : ∀ i a, |Y i a| ≤ c) :
    coherence (Fin.append (coordinateAxes (le_refl d)) Y) ≤ c := by
  apply coherence_append_le _ Y hc (by simpa only [coherence_coordinateAxes] using hc) hY
  intro a i
  simpa only [coordinateAxes, Fin.castLE_refl, EuclideanSpace.inner_single_left,
    map_one, one_mul] using hcoord i a

theorem sevenLines_unit (i : Fin 7) : ‖sevenLines i‖ = 1 :=
  append_unit _ _ (coordinateAxes_orthonormal (le_refl 3)).norm_eq_one cubeDiagonals_unit i

theorem coherence_sevenLines : coherence sevenLines = 1 / Real.sqrt 3 := by
  apply le_antisymm ?_ (orthoplex_bound_three (le_refl 7) sevenLines sevenLines_unit)
  apply coherence_axes_append_le cubeDiagonals (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  · rw [coherence_cubeDiagonals]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
      (by norm_num [Real.sqrt_le_left])
  · intro i a
    simpa only [one_div] using (cubeDiagonals_abs_coordinate i a).le

theorem sevenLines_isLinePacking : IsLinePacking sevenLines := by
  apply isLinePacking_of_coherence_lt_one sevenLines sevenLines_unit
  rw [coherence_sevenLines]
  exact (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr (by norm_num [Real.lt_sqrt])

/-- The basis block and the complete four-element flat list force the seven-line class. -/
theorem congruent_sevenLines_of_coherence_le {X : Configuration 3 7}
    (hX : IsLinePacking X) (hc : coherence X ≤ 1 / Real.sqrt 3) :
    Congruent X sevenLines := by
  obtain ⟨C, hcard, hB⟩ := exists_basis_block_three X hX.1 hc
  apply congruent_basis_completion (d := 3) (K := 4) X hX cubeDiagonals C.val.supp hcard hB (1 / Real.sqrt 3)
  · intro i j hj
    exact projectorBlock_abs_inner_outside (by decide) X hX.1 hc C i hj
  · intro v hv
    apply flat_three_eq_cube v
    intro a
    simpa only [one_div] using hv a

theorem optimality_classification_seven :
    IsLeast (coherenceSpectrum 3 7) (1/Real.sqrt 3) ∧
    IsLinePacking sevenLines ∧ coherence sevenLines = 1/Real.sqrt 3 ∧
    ∀ X : Configuration 3 7, IsLinePacking X →
      (coherence X = 1/Real.sqrt 3 ↔ Congruent X sevenLines) := by
  refine ⟨⟨⟨sevenLines, sevenLines_isLinePacking, coherence_sevenLines⟩, ?_⟩,
    sevenLines_isLinePacking, coherence_sevenLines, ?_⟩
  · rintro c ⟨X, hX, rfl⟩
    exact orthoplex_bound_three (le_refl 7) X hX.1
  · intro X hX
    exact ⟨fun hc => congruent_sevenLines_of_coherence_le hX hc.le,
      fun h => h.coherence_eq.trans coherence_sevenLines⟩

private theorem sqrt_four_eq_two : Real.sqrt (4 : ℝ) = 2 := by
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)

theorem cell24_unit (i : Fin 12) : ‖cell24 i‖ = 1 :=
  append_unit _ _ (coordinateAxes_orthonormal (le_refl 4)).norm_eq_one flatLines4_unit i

theorem coherence_cell24 : coherence cell24 = (1 / 2 : ℝ) := by
  apply le_antisymm ?_ (orthoplex_bound_four (by decide) cell24 cell24_unit)
  apply coherence_axes_append_le flatLines4 (by norm_num)
  · exact (coherence_le_iff _ (by norm_num)).mpr (fun _ _ hij => flatLines4_abs_inner_le hij)
  · intro i a
    exact (flatLines4_abs_coordinate i a).le

theorem cell24_isLinePacking : IsLinePacking cell24 := by
  apply isLinePacking_of_coherence_lt_one cell24 cell24_unit
  rw [coherence_cell24]
  norm_num

/-- The same completion argument applies to the basis and eight flat lines in R⁴. -/
theorem congruent_cell24_of_coherence_le {X : Configuration 4 12}
    (hX : IsLinePacking X) (hc : coherence X ≤ 1 / 2) : Congruent X cell24 := by
  obtain ⟨C, hcard, hB⟩ := exists_basis_block_four_twelve X hX.1 hc
  apply congruent_basis_completion (d := 4) (K := 8) X hX flatLines4 C.val.supp hcard hB (1 / 2)
  · intro i j hj
    have hc' : coherence X ≤ 1 / Real.sqrt (4 : ℝ) := by
      simpa only [sqrt_four_eq_two] using hc
    simpa only [Nat.cast_ofNat, sqrt_four_eq_two] using
      projectorBlock_abs_inner_outside (by decide) X hX.1 hc' C i hj
  · exact flat_four_eq_flatLines

theorem optimality_classification_twelve_four :
    IsLeast (coherenceSpectrum 4 12) (1/2) ∧
    IsLinePacking cell24 ∧ coherence cell24 = 1/2 ∧
    ∀ X : Configuration 4 12, IsLinePacking X →
      (coherence X = 1/2 ↔ Congruent X cell24) := by
  refine ⟨⟨⟨cell24, cell24_isLinePacking, coherence_cell24⟩, ?_⟩,
    cell24_isLinePacking, coherence_cell24, ?_⟩
  · rintro c ⟨X, hX, rfl⟩
    exact orthoplex_bound_four (by decide) X hX.1
  · intro X hX
    exact ⟨fun hc => congruent_cell24_of_coherence_le hX hc.le,
      fun h => h.coherence_eq.trans coherence_cell24⟩

end LinePackings
