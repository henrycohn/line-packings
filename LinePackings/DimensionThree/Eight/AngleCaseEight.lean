module

public import LinePackings.Geometry.Contact.SignedContacts
public import LinePackings.DimensionThree.Eight.AngleCertificateData
import LinePackings.DimensionThree.Eight.CoherenceBound
import LinePackings.Geometry.EquilateralQuadrilaterals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two quadrilaterals sharing a diagonal exclude original angle case 8 -/

public section

namespace LinePackings

private theorem two_quadrilateral_bounds_impossible {c g h t : ℝ}
    (hc : 3/5 < c) (hc1 : c ≤ 1) (hg : -1 ≤ g ∧ g ≤ 1)
    (hh : h ≤ c) (ht : t ≤ 1-2*c^2)
    (hpos : (1+h)*(1+g) = 4*c^2) (hneg : (1-g)*(1+t) = 4*c^2) : False := by
  have hfirst : 4*c^2 ≤ (1+c)*(1+g) := hpos.symm ▸
    mul_le_mul_of_nonneg_right (by linarith only [hh]) (by linarith only [hg.1])
  have hsecond : 4*c^2 ≤ (1-g)*(2-2*c^2) := hneg.symm ▸
    mul_le_mul_of_nonneg_left (by linarith only [ht]) (sub_nonneg.mpr hg.2)
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left hfirst (by linarith only [hc1] : 0 ≤ 2*(1-c))) hsecond
  have hupper : 4*c^2-2*c^3 ≤ 1 := by linarith only [hsum]
  have hfactor : 0 < (c-3/5)*(2*c*(1-c)+(4/5)*c+42/25) := by
    have hnonneg := mul_nonneg (by linarith only [hc] : 0 ≤ 2*c) (sub_nonneg.mpr hc1)
    exact mul_pos (sub_pos.mpr hc) (by linarith only [hc, hnonneg])
  linarith only [hupper, hfactor]

/-- The two cycles `(0,1,6,2)` and `(1,4,-2,5)`, together with the two
contacts at `3`, are impossible on any seven distinct labels of a packing
of coherence greater than `3/5`. -/
theorem two_quadrilaterals_opposite_diagonal_impossible {N : ℕ} (X : Configuration 3 N)
    (hX : IsLinePacking X) (hc : 3/5 < coherence X) (v : Fin 7 ↪ Fin N)
    (h01 : inner ℝ (X (v 0)) (X (v 1)) = coherence X)
    (h16 : inner ℝ (X (v 1)) (X (v 6)) = coherence X)
    (h62 : inner ℝ (X (v 6)) (X (v 2)) = coherence X)
    (h20 : inner ℝ (X (v 2)) (X (v 0)) = coherence X)
    (h14 : inner ℝ (X (v 1)) (X (v 4)) = coherence X)
    (h42 : inner ℝ (X (v 4)) (X (v 2)) = -coherence X)
    (h25 : inner ℝ (X (v 2)) (X (v 5)) = -coherence X)
    (h51 : inner ℝ (X (v 5)) (X (v 1)) = coherence X)
    (h34 : inner ℝ (X (v 3)) (X (v 4)) = coherence X)
    (h35 : inner ℝ (X (v 3)) (X (v 5)) = -coherence X) : False := by
  let c := coherence X
  let g := inner ℝ (X (v 1)) (X (v 2))
  let h := inner ℝ (X (v 0)) (X (v 6))
  let t := inner ℝ (X (v 4)) (X (v 5))
  let A : Configuration 3 4 := ![X (v 0), X (v 1), X (v 6), X (v 2)]
  let B : Configuration 3 4 := ![X (v 1), X (v 4), -X (v 2), X (v 5)]
  change 3/5 < c at hc
  have hA : ∀ i, ‖A i‖ = 1 := by
    intro i
    fin_cases i <;> exact hX.1 _
  have hB : ∀ i, ‖B i‖ = 1 := by
    intro i
    fin_cases i
    · exact hX.1 (v 1)
    · exact hX.1 (v 4)
    · exact (norm_neg _).trans (hX.1 (v 2))
    · exact hX.1 (v 5)
  have hpos : (1+h)*(1+g) = 4*c^2 :=
    equilateral_quadrilateral_diagonal_identity A hA h01 h16 h62 h20
      (hX.2 _ _ (v.injective.ne (by decide : (0 : Fin 7) ≠ 6))).1
      (hX.2 _ _ (v.injective.ne (by decide : (1 : Fin 7) ≠ 2))).1
  have hneg' := equilateral_quadrilateral_diagonal_identity B hB h14
    (show inner ℝ (X (v 4)) (-X (v 2)) = c by rw [inner_neg_right, h42, neg_neg])
    (show inner ℝ (-X (v 2)) (X (v 5)) = c by rw [inner_neg_left, h25, neg_neg]) h51
    (hX.2 _ _ (v.injective.ne (by decide : (1 : Fin 7) ≠ 2))).2
    (hX.2 _ _ (v.injective.ne (by decide : (4 : Fin 7) ≠ 5))).1
  change (1+inner ℝ (X (v 1)) (-X (v 2)))*(1+t) = 4*c^2 at hneg'
  rw [inner_neg_right] at hneg'
  have hneg : (1-g)*(1+t) = 4*c^2 := by simpa only [g, sub_eq_add_neg] using hneg'
  have hc1 : c ≤ 1 := coherence_le_one hX.1
  have hg : -1 ≤ g ∧ g ≤ 1 := abs_le.mp
    ((abs_inner_le_coherence X (v.injective.ne (by decide : (1 : Fin 7) ≠ 2))).trans hc1)
  have hh : h ≤ c := (le_abs_self h).trans
    (abs_inner_le_coherence X (v.injective.ne (by decide : (0 : Fin 7) ≠ 6)))
  have hdiff : inner ℝ (X (v 3)) (X (v 4)-X (v 5)) = 2*c := by
    rw [inner_sub_right, h34, h35]
    ring
  have hle := abs_real_inner_le_norm (X (v 3)) (X (v 4)-X (v 5))
  rw [hdiff, hX.1, one_mul, abs_of_nonneg (by linarith only [hc] : 0 ≤ 2*c)] at hle
  have hsq := pow_le_pow_left₀ (by linarith only [hc] : 0 ≤ 2*c) hle 2
  rw [norm_sub_sq_real, hX.1, hX.1] at hsq
  change (2*c)^2 ≤ 1^2-2*t+1^2 at hsq
  have ht : t ≤ 1-2*c^2 := by linarith only [hsq]
  exact two_quadrilateral_bounds_impossible hc hc1 hg hh ht hpos hneg

/-- The signed graph of original angle case 8 cannot occur, even if its
nonedges are only used through the coherence bound. -/
theorem eight_angle_case_eight_impossible (X : Configuration 3 8) (hX : IsLinePacking X)
    (hS : RealizesSignedGraph X (coherence X) (eightAngleContactPattern 8)) : False := by
  have hpre := eight_coherence_gt_121_div_200 X hX.1
  have entry (i j : Fin 8) (hij : i ≠ j) (b : Bool)
      (hb : eightAngleContactPattern 8 i j = some b) :
      inner ℝ (X i) (X j) = if b then -coherence X else coherence X := by
    have he := realizesSignedGraph_entry hX.1 hS i j
    rw [ite_eq_right hij, hb] at he
    cases b <;> exact he
  exact two_quadrilaterals_opposite_diagonal_impossible X hX (by linarith only [hpre])
    (Fin.castLEEmb (by decide : 7 ≤ 8))
    (entry 0 1 (by decide) false (by decide +kernel))
    (entry 1 6 (by decide) false (by decide +kernel))
    (entry 6 2 (by decide) false (by decide +kernel))
    (entry 2 0 (by decide) false (by decide +kernel))
    (entry 1 4 (by decide) false (by decide +kernel))
    (entry 4 2 (by decide) true (by decide +kernel))
    (entry 2 5 (by decide) true (by decide +kernel))
    (entry 5 1 (by decide) false (by decide +kernel))
    (entry 3 4 (by decide) false (by decide +kernel))
    (entry 3 5 (by decide) true (by decide +kernel))

end LinePackings
