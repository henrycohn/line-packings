module

public import LinePackings.Geometry.Spherical.SphericalRhombus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict corner rows of an equilateral contact quadrilateral -/

public section
namespace LinePackings.SphericalRhombus

open Real InnerProductGeometry

private theorem strict_corner {c a b p : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hp0 : 0 ≤ p) (hpπ : p ≤ π) (ha : a < c) (hb : b < c) (ha0 : -1 ≤ a)
    (hprod : (1+a)*(1+b) = 4*c^2) (hp : cos p = (a-c^2)/(1-c^2)) :
    arccos (c/(1+c)) < p ∧ p < 2*arccos (c/(1+c)) := by
  let α := arccos (c/(1+c))
  have hd : 0 < 1+c := add_pos zero_lt_one hc
  have hd2 : 0 < 1-c^2 := by nlinarith only [mul_pos (sub_pos.mpr hc1) hd]
  have ht : 0 ≤ c/(1+c) := div_nonneg hc.le hd.le
  have hα : cos α = c/(1+c) := cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans ht)
    ((div_le_one hd).mpr (by linarith))
  have hα0 : 0 ≤ α := arccos_nonneg _
  have hαπ : α ≤ π/2 := arccos_le_pi_div_two.mpr ht
  have hupper : cos p < cos α := by
    rw [hα,hp,div_lt_div_iff₀ hd2 hd]
    nlinarith only [mul_pos (sub_pos.mpr ha) hd]
  have hapos : 0 < 1+a := by
    apply lt_of_le_of_ne (by linarith only [ha0])
    intro h
    rw [← h,zero_mul] at hprod
    exact (mul_pos (by norm_num : (0:ℝ) < 4) (sq_pos_of_pos hc)).ne' hprod.symm
  have hdel : 4*c^2 < (1+a)*(1+c) := hprod ▸ mul_lt_mul_of_pos_left (add_lt_add_right hb 1) hapos
  have hlow : 4*c^2/(1+c) - 1 < a := by
    have hh : 4*c^2/(1+c) < 1+a := (div_lt_iff₀ hd).mpr hdel
    linarith only [hh]
  have hdouble : cos (2*α) = ((4*c^2/(1+c)-1)-c^2)/(1-c^2) := by
    rw [cos_two_mul,hα]
    field_simp [hd.ne',hd2.ne']
    ring
  have hlower : cos (2*α) < cos p := by
    rw [hdouble,hp]
    exact (div_lt_div_iff_of_pos_right hd2).mpr (sub_lt_sub_right hlow _)
  exact ⟨(strictAntiOn_cos.lt_iff_gt ⟨hp0,hpπ⟩ ⟨hα0, arccos_le_pi _⟩).mp hupper,
    (strictAntiOn_cos.lt_iff_gt ⟨mul_nonneg zero_le_two hα0, by linarith only [hαπ]⟩
      ⟨hp0,hpπ⟩).mp hlower⟩

/-- If neither diagonal is a contact then both corners are strictly between
α and 2α, and their sum strictly exceeds 3α. -/
theorem IsRhombus.strict_angle_rows {x : Configuration 3 4} {c : ℝ}
    (hx : IsRhombus x c) (hc : 0 < c) (hc1 : c < 1)
    (h13 : inner ℝ (x 1) (x 3) < c) (h02 : inner ℝ (x 0) (x 2) < c) :
    let α := arccos (c/(1+c))
    let p := corner x c 0
    let q := corner x c 1
    (α < p ∧ p < 2*α) ∧ (α < q ∧ q < 2*α) ∧ 3*α < p+q := by
  let α := arccos (c/(1+c))
  let p := corner x c 0
  let q := corner x c 1
  have hd : 0 < 1+c := add_pos zero_lt_one hc
  have hα0 : 0 ≤ α := arccos_nonneg _
  have hαπ : α ≤ π/2 := arccos_le_pi_div_two.mpr (div_nonneg hc.le hd.le)
  have hαcos : cos α = c/(1+c) := cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hc.le hd.le))
    ((div_le_one hd).mpr (by linarith))
  have hprod := equilateral_quadrilateral_diagonal_identity x hx.unit (hx.side 0) (hx.side 1)
    (hx.side 2) (hx.side 3) (hx.injective.ne (by decide)) (hx.injective.ne (by decide))
  have hpcos : cos p = (inner ℝ (x 1) (x 3)-c^2)/(1-c^2) := by
    simpa only [p, show (0-1 : Fin 4) = 3 from rfl, zero_add,
      real_inner_comm (x 3) (x 1)] using hx.cos_corner 0
  have hp : α < p ∧ p < 2*α := strict_corner hc hc1 (angle_nonneg _ _) (angle_le_pi _ _) h13 h02
    (neg_one_le_real_inner_of_norm_eq_one (hx.unit 1) (hx.unit 3)) ((mul_comm ..).trans hprod) hpcos
  have hq : α < q ∧ q < 2*α := strict_corner hc hc1 (angle_nonneg _ _) (angle_le_pi _ _) h02 h13
    (neg_one_le_real_inner_of_norm_eq_one (hx.unit 0) (hx.unit 2)) hprod (hx.cos_corner 1)
  change (α < p ∧ _) ∧ (α < q ∧ _) ∧ 3*α < p+q
  refine ⟨hp, hq, ?_⟩
  have hrel := equilateral_quadrilateral_corner_relation x hx.unit hc.le hc1 (hx.side 0)
    (hx.side 1) (hx.side 2) (hx.side 3) (hx.injective.ne (by decide)) (hx.injective.ne (by decide))
  dsimp only at hrel
  rw [angle_comm (x 1-c • x 0) (x 3-c • x 0)] at hrel
  have hm := cos_half_sum_contact_angles (p := p) (q := q) (angle_nonneg _ _) (angle_le_pi _ _)
    (angle_nonneg _ _) (angle_le_pi _ _) hc.le hrel
  have hgap : |(p-q)/2| < α/2 := abs_lt.mpr ⟨by linarith only [hp.1,hq.2],
    by linarith only [hp.2,hq.1]⟩
  have hcos := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [pi_pos,hαπ]) hgap
  rw [cos_abs] at hcos
  have hfactor : (c-1)/(c+1) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hc1) (by linarith only [hd])
  have h3 : cos (3*α/2) = (c-1)/(c+1)*cos (α/2) := by
    have h2 : cos α = 2*cos (α/2)^2-1 := by simpa only [two_mul,add_halves] using cos_two_mul (α/2)
    have he : (c-1)/(c+1) = 2*cos α-1 := by
      rw [hαcos]
      field_simp
      ring
    rw [show 3*α/2 = 3*(α/2) by ring,cos_three_mul,he,h2]
    ring
  have hlt : cos ((p+q)/2) < cos (3*α/2) := by
    rw [hm,h3]
    exact mul_lt_mul_of_neg_left hcos hfactor
  have hsmall : 3*α/2 ∈ Set.Icc (0:ℝ) π :=
    ⟨by linarith only [hα0], by linarith only [hαπ,pi_pos]⟩
  have hlarge : (p+q)/2 ∈ Set.Icc (0:ℝ) π := ⟨by linarith only [hα0,hp.1,hq.1],
    by linarith only [hp.2,hq.2,hαπ]⟩
  have h := (strictAntiOn_cos.lt_iff_gt hlarge hsmall).mp hlt
  linarith only [h]

end LinePackings.SphericalRhombus
