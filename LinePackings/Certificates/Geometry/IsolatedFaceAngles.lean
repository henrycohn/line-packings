module

public import LinePackings.Geometry.Topology.ArcTangents
public import LinePackings.Geometry.Contact.ContactTangentDirections
public import LinePackings.Geometry.Spherical.SphereTangentDeterminant
public import Mathlib.Analysis.Complex.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Angles subtended by a contact edge at an isolated packing point -/

public section
namespace LinePackings
open InnerProductGeometry

/-- If both endpoints have strict slack against the pole, their projected
angle at the pole is smaller than an equilateral contact angle. -/
theorem isolated_contact_edge_angle_lt {d : ℕ} {x u v : Space d} {c : ℝ}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : 0 < c)
    (huv : inner ℝ u v = c) (hau : |inner ℝ x u| < c) (hav : |inner ℝ x v| < c) :
    angle (u-inner ℝ x u • x) (v-inner ℝ x v • x) < Real.arccos (c/(1+c)) := by
  let a := inner ℝ x u
  let b := inner ℝ x v
  let U := u-a • x
  let V := v-b • x
  let t := c/(1+c)
  have hd : 0 < 1+c := by linarith only [hc]
  have ht : 0 < t := div_pos hc hd
  have ht1 : t < 1 := (div_lt_one hd).mpr (by linarith)
  have hnormU : ‖U‖^2 = 1-a^2 := norm_sq_tangentProjection hx hu
  have hnormV : ‖V‖^2 = 1-b^2 := norm_sq_tangentProjection hx hv
  have hinner : inner ℝ U V = c-a*b := by
    simp only [U, V, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, huv, inner_self_eq_one_of_norm_eq_one hx]
    rw [← real_inner_comm u x]
    change c-a*b-(b*a-b*(a*1)) = _
    ring
  have ha : a^2 < c^2 := (sq_lt_sq).mpr ((abs_of_pos hc).symm ▸ hau)
  have hb : b^2 < c^2 := (sq_lt_sq).mpr ((abs_of_pos hc).symm ▸ hav)
  have hcEq : t + (1-t)*c^2 = c := by
    dsimp only [t]; field_simp; ring
  have hcos : t < Real.cos (angle U V) := by
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg U) (norm_nonneg V))
    rw [cos_angle_mul_norm_mul_norm, hinner] at h₁
    have h₂ := mul_nonneg ht.le (sq_nonneg (‖U‖-‖V‖))
    have h₃ := mul_pos (sub_pos.mpr ht1)
      (show 0 < 2*c^2-a^2-b^2 by linarith only [ha,hb])
    nlinarith only [h₁,h₂,h₃,hcEq,sq_nonneg (a-b),
      congrArg (fun z : ℝ => t*z) hnormU, congrArg (fun z : ℝ => t*z) hnormV]
  have harc := Real.arccos_lt_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans ht.le) hcos (Real.cos_le_one _)
  rw [Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at harc
  exact harc

private theorem positive_period {a : ℝ} (h : (a : Real.Angle) = 0) (ha : 0 < a) :
    2*Real.pi ≤ a := by
  obtain ⟨k,hk⟩ := Real.Angle.coe_eq_zero_iff.mp h
  rw [zsmul_eq_mul] at hk
  have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ ha) Real.two_pi_pos.le
  have hkn : (0 : ℤ) < k := by exact_mod_cast hk0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  rw [← hk]
  exact le_mul_of_one_le_left Real.two_pi_pos.le hk1

/-- The signed turns of a closed list of nonzero complex vectors telescope
modulo `2π`. If every turn has the same strict sign, the unsigned angles
therefore cover at least one full turn. -/
private theorem two_pi_le_complex_turns {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (z : ι → ℂ) (hne : ∀ i, z i ≠ 0)
    (hs : (∀ i, 0 < (z (σ i) / z i).im) ∨ (∀ i, (z (σ i) / z i).im < 0)) :
    2*Real.pi ≤ ∑ i, angle (z i) (z (σ i)) := by
  let w (i : ι) := (z (σ i)/z i).arg
  have hangle i : angle (z i) (z (σ i)) = |w i| := by
    rw [angle_comm, Complex.angle_eq_abs_arg (hne _) (hne _)]
  have hsum : ((∑ i, w i : ℝ) : Real.Angle) = 0 := by
    change Real.Angle.coeHom (∑ i, w i) = 0
    rw [map_sum]
    change ∑ i, ((z (σ i)/z i).arg : Real.Angle) = 0
    simp_rw [Complex.arg_div_coe_angle (hne _) (hne _)]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => ((z i).arg : Real.Angle)), sub_self]
  simp_rw [hangle]
  rcases hs with hp | hn
  · have hw i : 0 < w i := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (hp i).le)
      (fun e => (hp i).ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
    simp_rw [abs_of_pos (hw _)]
    exact positive_period hsum (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty)
  · have hw i : w i < 0 := Complex.arg_neg_iff.mpr (hn i)
    simp_rw [abs_of_neg (hw _)]
    apply positive_period _ (Finset.sum_pos (fun i _ => neg_pos.mpr (hw i)) Finset.univ_nonempty)
    rw [Finset.sum_neg_distrib, Real.Angle.coe_neg, hsum, neg_zero]

private theorem tangent_basis_det (p : UnitSphere (Space 3))
    (U : sphereTangentPlane p ≃ₗᵢ[ℝ] ℂ) (a b : sphereTangentPlane p) :
    tripleDet p.val a.val b.val =
      tripleDet p.val (U.symm 1).val (U.symm Complex.I).val *
        ((U a).re*(U b).im-(U b).re*(U a).im) := by
  let A := (U.symm 1).val
  let B := (U.symm Complex.I).val
  have dec (w : sphereTangentPlane p) : w.val = (U w).re • A + (U w).im • B := by
    have h : w = (U w).re • U.symm 1 + (U w).im • U.symm Complex.I := by
      apply U.injective
      simp only [map_add, map_smul, U.apply_symm_apply]
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im (U w)).symm
    exact congrArg Subtype.val h
  have mid (q r s z : Space 3) : tripleDet q (r+s) z = tripleDet q r z + tripleDet q s z := by
    rw [tripleDet_cyclic q, tripleDet_add_left, ← tripleDet_cyclic q, ← tripleDet_cyclic q]
  have scale (k : ℝ) (q r z : Space 3) : tripleDet q (k • r) z = k*tripleDet q r z := by
    rw [tripleDet_cyclic q, tripleDet_smul_left, ← tripleDet_cyclic q]
  rw [dec a, dec b]
  simp only [mid, scale, tripleDet_add_right, tripleDet_smul_right, tripleDet_self_right,
    tripleDet_swap_right p.val A B]
  dsimp only [A,B]
  ring

/-- Viewed in the tangent plane at an interior point, the successive
boundary directions turn through at least `2π` when they all have the
same determinant sign. Either orientation of the face is allowed. -/
theorem two_pi_le_tangent_turns {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (p : UnitSphere (Space 3)) (v : ι → sphereTangentPlane p)
    (hne : ∀ i, v i ≠ 0)
    (hs : (∀ i, 0 < tripleDet p.val (v i).val (v (σ i)).val) ∨
      (∀ i, tripleDet p.val (v i).val (v (σ i)).val < 0)) :
    2*Real.pi ≤ ∑ i, angle (v i) (v (σ i)) := by
  obtain ⟨U⟩ := exists_sphereTangentPlane_complex_isometry p
  let z (i : ι) := U (v i)
  have hz i : z i ≠ 0 := fun h => hne i (U.injective (h.trans (map_zero U).symm))
  let D := tripleDet p.val (U.symm 1).val (U.symm Complex.I).val
  have factor i : tripleDet p.val (v i).val (v (σ i)).val =
      D*((z (σ i)/z i).im*(z i).normSq) := by
    rw [tangent_basis_det p U, Complex.div_im, ← sub_div, div_mul_cancel₀ _ (Complex.normSq_pos.mpr (hz i)).ne']
    change D*(_*_-_*_) = D*(_*_-_*_)
    ring
  have same : (∀ i, 0 < (z (σ i)/z i).im) ∨ (∀ i, (z (σ i)/z i).im < 0) := by
    by_cases hd : 0 < D
    · rcases hs with h | h
      · exact Or.inl fun i => pos_of_mul_pos_left
          (pos_of_mul_pos_right ((factor i) ▸ h i) hd.le) (Complex.normSq_nonneg _)
      · exact Or.inr fun i => neg_of_mul_neg_left
          (neg_of_mul_neg_right ((factor i) ▸ h i) hd.le) (Complex.normSq_nonneg _)
    · have hd' : D ≤ 0 := le_of_not_gt hd
      rcases hs with h | h
      · exact Or.inr fun i => neg_of_mul_neg_left
          (neg_of_mul_pos_right ((factor i) ▸ h i) hd') (Complex.normSq_nonneg _)
      · exact Or.inl fun i => pos_of_mul_pos_left
          (pos_of_mul_neg_right ((factor i) ▸ h i) hd') (Complex.normSq_nonneg _)
  have he i : angle (z i) (z (σ i)) = angle (v i) (v (σ i)) :=
    U.toLinearIsometry.angle_map _ _
  simpa only [he] using two_pi_le_complex_turns σ z hz same

end LinePackings
