module

public import LinePackings.Geometry.Frames.CenteredProjectors
public import LinePackings.Coherence
public import LinePackings.Geometry.PositiveKernel
import Mathlib.Tactic.NormNum

/-! The orthoplex bound from the centered-projector rank and connected-kernel bound. -/

public section
namespace LinePackings
open Matrix

theorem centeredProjectorGram_offDiag_nonpos {d N : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1)
    (hc : coherence X ≤ 1 / Real.sqrt (d : ℝ)) {i j : Fin N} (hij : i ≠ j) :
    centeredProjectorGram X i j ≤ 0 := by
  have hb := (abs_inner_le_coherence X hij).trans hc
  have hs := (sq_le_sq₀ (abs_nonneg (inner ℝ (X i) (X j)))
    (one_div_nonneg.mpr (Real.sqrt_nonneg (d : ℝ)))).mpr hb
  rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hs
  rw [centeredProjectorGram_apply hd X hX]
  exact sub_nonpos.mpr hs

theorem centeredProjectorGram_offDiag_neg {d N : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1)
    (hc : coherence X < 1 / Real.sqrt (d : ℝ)) {i j : Fin N} (hij : i ≠ j) :
    centeredProjectorGram X i j < 0 := by
  have hb := (abs_inner_le_coherence X hij).trans_lt hc
  have hs := (sq_lt_sq₀ (abs_nonneg (inner ℝ (X i) (X j)))
    (one_div_nonneg.mpr (Real.sqrt_nonneg (d : ℝ)))).mpr hb
  rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hs
  rw [centeredProjectorGram_apply hd X hX]
  exact sub_neg.mpr hs

/-- If the projector rank is at most D, more than D+1 vectors obey the orthoplex
bound. Distinctness of the underlying lines is not needed for this inequality. -/
theorem orthoplex_bound_of_projector_rank {d N D : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1)
    (hrank : (centeredProjectorGram X).rank ≤ D) (hN : D + 1 < N) :
    1 / Real.sqrt (d : ℝ) ≤ coherence X := by
  apply le_of_not_gt
  intro hc
  let H := centeredProjectorGram X
  have hPSD : H.PosSemidef := centeredProjectorGram_posSemidef X
  have hoff : ∀ i j, i ≠ j → H i j < 0 :=
    fun _ _ hij => centeredProjectorGram_offDiag_neg hd X hX hc hij
  let : Nonempty (Fin N) := ⟨⟨0, (Nat.zero_le (D + 1)).trans_lt hN⟩⟩
  have hconn : (negativeEntryGraph H hPSD.isHermitian.isSymm).Connected := by
    have heq : negativeEntryGraph H hPSD.isHermitian.isSymm = ⊤ := by
      ext i j
      change (i ≠ j ∧ H i j < 0) ↔ i ≠ j
      exact ⟨And.left, fun hij => ⟨hij, hoff i j hij⟩⟩
    rw [heq]
    exact SimpleGraph.connected_top
  have hk := finrank_kernel_le_one hPSD (fun i j hij => (hoff i j hij).le) hconn
  have hr := H.mulVecLin.finrank_range_add_finrank_ker
  have hsize : N ≤ D + 1 := by
    calc
      N = H.rank + Module.finrank ℝ (LinearMap.ker H.mulVecLin) := by
        simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hr.symm
      _ ≤ D + 1 := Nat.add_le_add hrank hk
  exact (Nat.not_lt.mpr hsize) hN

/-- The numerical orthoplex bound for at least seven lines in R³. -/
theorem orthoplex_bound_three {N : ℕ} (hN : 7 ≤ N) (X : Configuration 3 N)
    (hX : ∀ i, ‖X i‖ = 1) : 1 / Real.sqrt 3 ≤ coherence X := by
  exact orthoplex_bound_of_projector_rank (by decide) X hX
    (centeredProjectorGram_rank_three X hX) ((by decide : 5 + 1 < 7).trans_le hN)

/-- The numerical orthoplex bound for at least eleven lines in R⁴. -/
theorem orthoplex_bound_four {N : ℕ} (hN : 11 ≤ N) (X : Configuration 4 N)
    (hX : ∀ i, ‖X i‖ = 1) : 1 / 2 ≤ coherence X := by
  have h := orthoplex_bound_of_projector_rank (by decide : 0 < 4) X hX
    (centeredProjectorGram_rank_four X hX) ((by decide : 9 + 1 < 11).trans_le hN)
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [Nat.cast_ofNat, hs] using h

end LinePackings
