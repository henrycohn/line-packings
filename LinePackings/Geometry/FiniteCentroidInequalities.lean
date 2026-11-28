module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # Linear support values at the centroid of every finite generator

A nonempty equal-weight centroid preserves a strict support inequality
as soon as one of its generators is strict and all the others are weak.
-/

public section

namespace LinePackings

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem linearMap_centroid_eq_inv_card_sum (s : Finset E) (hs : s.Nonempty)
    (f : E →ₗ[ℝ] ℝ) :
    f (s.centroid ℝ id) = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
  rw [Finset.centroid_def,s.affineCombination_eq_linear_combination id _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp only [map_sum,map_smul,Finset.centroidWeights_apply,id_eq,smul_eq_mul,
    Finset.mul_sum]

theorem linearMap_centroid_lt (s : Finset E) (hs : s.Nonempty)
    (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hle : ∀ x ∈ s, f x ≤ b)
    (hlt : ∃ x ∈ s, f x < b) : f (s.centroid ℝ id) < b := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsum : ∑ x ∈ s, f x < (s.card : ℝ)*b := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_lt_sum hle hlt
  rw [linearMap_centroid_eq_inv_card_sum s hs f]
  calc
    (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x < (s.card : ℝ)⁻¹ * ((s.card : ℝ)*b) :=
      mul_lt_mul_of_pos_left hsum (inv_pos.mpr hn)
    _ = b := by rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt hn),one_mul]

end LinePackings
