module

public import LinePackings.Geometry.EquilateralQuadrilaterals
public import LinePackings.Geometry.Contact.LiftedContactStars
public import LinePackings.Optimality.LinePackingBounds
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A local obstruction at two three-contact corners of a quadrilateral

The strict star is the ORIGINAL packing star. A normalized explicit tangent
gives a diagonal bound at a three-contact vertex incident with a triangle.
Two adjacent such corners contradict the actual quadrilateral Gram identity.
Only the signed contact graph is used; no map reconstruction is assumed.
-/

public section

namespace LinePackings

theorem three_lifted_neighbors_inner_sum_le {d N : ℕ} (X : Configuration d N)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (hstar : StrictContactStars X)
    (u a b t : LiftedVertex N)
    (ha : (liftedContactGraph X).Adj u a) (hb : (liftedContactGraph X).Adj u b)
    (ht : (liftedContactGraph X).Adj u t)
    (honly : ∀ v, (liftedContactGraph X).Adj u v → v = a ∨ v = b ∨ v = t) :
    inner ℝ (liftedPoint X a) (liftedPoint X b)+
      inner ℝ (liftedPoint X a) (liftedPoint X t) ≤ 2*(coherence X)^2 := by
  let p := liftedPoint X
  let c := coherence X
  let w := (2*c) • p u-(p b+p t)
  have hself (v) : inner ℝ (p v) (p v) = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_liftedPoint hunit v)
  have hperp : inner ℝ (p u) w = 0 := by
    simp only [w,inner_sub_right,inner_add_right,real_inner_smul_right,hself]
    rw [hb.2,ht.2]
    change 2*c*1-(c+c) = 0
    ring
  have hwperp : inner ℝ w (p u) = 0 := (real_inner_comm (p u) w).trans hperp
  have hform (v) (hv : (liftedContactGraph X).Adj u v) :
      inner ℝ w (p v) = 2*c^2-(inner ℝ (p b) (p v)+inner ℝ (p t) (p v)) := by
    dsimp only [w]
    rw [inner_sub_left,real_inner_smul_left,inner_add_left,hv.2]
    change 2*c*c-_ = _
    ring
  have hww : inner ℝ w w = 2*(1+inner ℝ (p b) (p t)-2*c^2) := by
    change inner ℝ w ((2*c) • p u-(p b+p t)) = _
    rw [inner_sub_right,real_inner_smul_right,inner_add_right,hwperp,mul_zero,zero_sub,
      hform b hb,hform t ht,hself,hself,real_inner_comm (p b) (p t)]
    ring
  have hbd : 2*c^2 ≤ 1+inner ℝ (p b) (p t) := by
    have hn : 0 ≤ inner ℝ w w := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    rw [hww] at hn
    linarith only [hn]
  have hwb : inner ℝ w (p b) ≤ 0 := by
    rw [hform b hb,hself,real_inner_comm (p b) (p t)]
    linarith only [hbd]
  have hwt : inner ℝ w (p t) ≤ 0 := by
    rw [hform t ht,hself]
    linarith only [hbd]
  by_contra h
  have hbad := lt_of_not_ge h
  have hwa : inner ℝ w (p a) < 0 := by
    rw [hform a ha,real_inner_comm (p a) (p b),real_inner_comm (p a) (p t)]
    linarith only [hbad]
  have hw : w ≠ 0 := by
    intro hz
    rw [hz,inner_zero_left] at hwa
    exact (lt_irrefl 0) hwa
  obtain ⟨v,hv,hpos⟩ := liftedContactGraph_strict_star hunit hc hstar u ⟨a,ha⟩
    (NormedSpace.normalize w) (NormedSpace.norm_normalize hw)
    (by
      simp only [NormedSpace.normalize,real_inner_smul_right]
      change ‖w‖⁻¹*inner ℝ (p u) w = 0
      rw [hperp,mul_zero])
  have hnonpos : inner ℝ w (p v) ≤ 0 := by
    rcases honly v hv with rfl | rfl | rfl
    · exact hwa.le
    · exact hwb
    · exact hwt
  rw [NormedSpace.normalize,real_inner_smul_left] at hpos
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (norm_nonneg w)) hnonpos)) hpos

theorem three_lifted_neighbors_triangle_diagonal_le {d N : ℕ} (X : Configuration d N)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (hstar : StrictContactStars X)
    (u a b t : LiftedVertex N)
    (ha : (liftedContactGraph X).Adj u a) (hb : (liftedContactGraph X).Adj u b)
    (ht : (liftedContactGraph X).Adj u t)
    (honly : ∀ v, (liftedContactGraph X).Adj u v → v = a ∨ v = b ∨ v = t)
    (htriangle : (liftedContactGraph X).Adj a t ∨ (liftedContactGraph X).Adj b t) :
    inner ℝ (liftedPoint X a) (liftedPoint X b) ≤
      2*(coherence X)^2-coherence X := by
  rcases htriangle with htri | htri
  · have h := three_lifted_neighbors_inner_sum_le X hunit hc hstar u a b t ha hb ht honly
    rw [htri.2] at h
    linarith only [h]
  · have honly' (v) (hv : (liftedContactGraph X).Adj u v) : v = b ∨ v = a ∨ v = t := by
      rcases honly v hv with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have h := three_lifted_neighbors_inner_sum_le X hunit hc hstar u b a t hb ha ht honly'
    rw [htri.2,real_inner_comm (liftedPoint X a) (liftedPoint X b)] at h
    linarith only [h]

/-- A contact quadrilateral cannot have two adjacent three-contact vertices
which each meet a contact triangle along one of their quadrilateral edges. -/
theorem three_contact_quadrilateral_impossible {N : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (hstar : StrictContactStars P.val)
    (u₀ u₁ u₂ u₃ t₀ t₁ : LiftedVertex N)
    (h01 : (liftedContactGraph P.val).Adj u₀ u₁)
    (h12 : (liftedContactGraph P.val).Adj u₁ u₂)
    (h23 : (liftedContactGraph P.val).Adj u₂ u₃)
    (h30 : (liftedContactGraph P.val).Adj u₃ u₀)
    (h02 : u₀ ≠ u₂) (h13 : u₁ ≠ u₃)
    (ht0 : (liftedContactGraph P.val).Adj u₀ t₀)
    (ht1 : (liftedContactGraph P.val).Adj u₁ t₁)
    (honly0 : ∀ v, (liftedContactGraph P.val).Adj u₀ v → v = u₁ ∨ v = u₃ ∨ v = t₀)
    (honly1 : ∀ v, (liftedContactGraph P.val).Adj u₁ v → v = u₀ ∨ v = u₂ ∨ v = t₁)
    (htriangle0 : (liftedContactGraph P.val).Adj u₁ t₀ ∨ (liftedContactGraph P.val).Adj u₃ t₀)
    (htriangle1 : (liftedContactGraph P.val).Adj u₀ t₁ ∨ (liftedContactGraph P.val).Adj u₂ t₁) : False := by
  let c := coherence P.val
  let p := liftedPoint P.val
  have hc0 : 0 < c := by dsimp only [c]; linarith only [hc]
  have hc1 : c < 1 := P.property.coherence_lt_one
  have hA := three_lifted_neighbors_triangle_diagonal_le P.val P.property.1 hc0 hstar
    u₀ u₁ u₃ t₀ h01 h30.symm ht0 honly0 htriangle0
  have hB := three_lifted_neighbors_triangle_diagonal_le P.val P.property.1 hc0 hstar
    u₁ u₀ u₂ t₁ h01.symm h12 ht1 honly1 htriangle1
  let Y : Configuration 3 4 := ![p u₀,p u₁,p u₂,p u₃]
  have hunit (i) : ‖Y i‖ = 1 := by
    fin_cases i <;> exact norm_liftedPoint P.property.1 _
  have hdiag := equilateral_quadrilateral_diagonal_identity Y hunit
    h01.2 h12.2 h23.2 h30.2
    ((liftedPoint_injective P.property).ne h02) ((liftedPoint_injective P.property).ne h13)
  change (1+inner ℝ (p u₀) (p u₂))*(1+inner ℝ (p u₁) (p u₃)) = 4*c^2 at hdiag
  have hlo : 0 ≤ 1+inner ℝ (p u₁) (p u₃) := by
    have h := neg_one_le_real_inner_of_norm_eq_one
      (norm_liftedPoint P.property.1 u₁) (norm_liftedPoint P.property.1 u₃)
    linarith only [h]
  have hcap : 0 ≤ 1+2*c^2-c := by nlinarith only [sq_nonneg (c-1/4)]
  have hprod : (1+inner ℝ (p u₀) (p u₂))*(1+inner ℝ (p u₁) (p u₃)) ≤
      (1+2*c^2-c)^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith only [hB]) (by linarith only [hA]) hlo hcap
  have hsmall : 1+2*c^2-c < 2*c := by
    have h := mul_neg_of_pos_of_neg (show 0 < 2*c-1 by dsimp only [c]; linarith only [hc])
      (sub_neg.mpr hc1)
    nlinarith only [h]
  have hsquare := (sq_lt_sq₀ hcap (by linarith only [hc0] : 0 ≤ 2*c)).mpr hsmall
  nlinarith only [hdiag,hprod,hsquare]

end LinePackings
