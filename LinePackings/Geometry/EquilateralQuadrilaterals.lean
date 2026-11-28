module

public import LinePackings.Geometry.Gram.GramMinors
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import LinePackings.Geometry.Topology.ArcTangents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equal-side spherical quadrilaterals

The diagonal identity is derived from the actual four unit vectors in three
dimensions, not assumed as a certificate. The half-angle argument bounds the
sum of two successive corners by twice the regular-square corner.
-/

public section

namespace LinePackings

private theorem quadrilateral_matrix_det (a b c : ℝ) :
    Matrix.det (!![1,c,a,c; c,1,c,b; a,c,1,c; c,b,c,1] : Matrix (Fin 4) (Fin 4) ℝ) =
      (1-a)*(1-b)*((1+a)*(1+b)-4*c^2) := by
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.det_unique, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem equilateral_quadrilateral_diagonal_identity (X : Configuration 3 4) {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c)
    (h02 : X 0 ≠ X 2) (h13 : X 1 ≠ X 3) :
    (1+inner ℝ (X 0) (X 2))*(1+inner ℝ (X 1) (X 3)) = 4*c^2 := by
  have h10 := (real_inner_comm (X 0) (X 1)).trans h01
  have h21 := (real_inner_comm (X 1) (X 2)).trans h12
  have h32 := (real_inner_comm (X 2) (X 3)).trans h23
  have h03 := (real_inner_comm (X 3) (X 0)).trans h30
  have hG : (Matrix.of fun i j => inner ℝ (X i) (X j)) =
      (!![1,c,inner ℝ (X 0) (X 2),c; c,1,c,inner ℝ (X 1) (X 3);
        inner ℝ (X 0) (X 2),c,1,c; c,inner ℝ (X 1) (X 3),c,1] :
          Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hunit,h01,h12,h23,h30,h10,h21,h32,h03,real_inner_comm]
  have hdet := mixed_inner_det_eq_zero (by decide : 3 < 4) X X
  rw [hG,quadrilateral_matrix_det] at hdet
  have ha : 1-inner ℝ (X 0) (X 2) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt ((inner_lt_one_iff_real_of_norm_eq_one (hunit 0) (hunit 2)).mpr h02)).symm
  have hb : 1-inner ℝ (X 1) (X 3) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt ((inner_lt_one_iff_real_of_norm_eq_one (hunit 1) (hunit 3)).mpr h13)).symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left (mul_ne_zero ha hb))

/-- Half-angle form of the rhombus relation. -/
theorem cos_half_mul_cos_half_of_contact_angles {p q c : ℝ}
    (hp0 : 0 ≤ p) (hpπ : p ≤ Real.pi) (hq0 : 0 ≤ q) (hqπ : q ≤ Real.pi)
    (hc0 : 0 ≤ c)
    (hrelation : (1+Real.cos p)*(1+Real.cos q) =
      c^2*((1-Real.cos p)*(1-Real.cos q))) :
    Real.cos (p/2)*Real.cos (q/2) = c*(Real.sin (p/2)*Real.sin (q/2)) := by
  let u := Real.cos (p/2)*Real.cos (q/2)
  let v := Real.sin (p/2)*Real.sin (q/2)
  have hu : 0 ≤ u := mul_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hv : 0 ≤ v := mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hp2 : Real.cos p = 2*Real.cos (p/2)^2-1 := by
    simpa only [two_mul,add_halves] using Real.cos_two_mul (p/2)
  have hq2 : Real.cos q = 2*Real.cos (q/2)^2-1 := by
    simpa only [two_mul,add_halves] using Real.cos_two_mul (q/2)
  have hpplus : 2*Real.cos (p/2)^2 = 1+Real.cos p := by linarith only [hp2]
  have hqplus : 2*Real.cos (q/2)^2 = 1+Real.cos q := by linarith only [hq2]
  have hpminus : 2*Real.sin (p/2)^2 = 1-Real.cos p := by
    linarith only [hp2,Real.sin_sq_add_cos_sq (p/2)]
  have hqminus : 2*Real.sin (q/2)^2 = 1-Real.cos q := by
    linarith only [hq2,Real.sin_sq_add_cos_sq (q/2)]
  have huv2 : u^2 = (c*v)^2 := by
    calc
      _ = ((2*Real.cos (p/2)^2)*(2*Real.cos (q/2)^2))/4 := by dsimp only [u]; ring
      _ = c^2*((2*Real.sin (p/2)^2)*(2*Real.sin (q/2)^2))/4 := by
        rw [hpplus,hqplus,hpminus,hqminus,hrelation]
      _ = _ := by dsimp only [v]; ring
  exact (sq_eq_sq₀ hu (mul_nonneg hc0 hv)).mp huv2

/-- The mean angle and the half-difference in a spherical rhombus. -/
theorem cos_half_sum_contact_angles {p q c : ℝ}
    (hp0 : 0 ≤ p) (hpπ : p ≤ Real.pi) (hq0 : 0 ≤ q) (hqπ : q ≤ Real.pi)
    (hc0 : 0 ≤ c)
    (hrelation : (1+Real.cos p)*(1+Real.cos q) =
      c^2*((1-Real.cos p)*(1-Real.cos q))) :
    Real.cos ((p+q)/2) = (c-1)/(c+1)*Real.cos ((p-q)/2) := by
  have h := cos_half_mul_cos_half_of_contact_angles hp0 hpπ hq0 hqπ hc0 hrelation
  rw [add_div p q,sub_div p q,Real.cos_add,Real.cos_sub,h]
  field_simp [show c+1 ≠ 0 by linarith only [hc0]]

theorem angle_sum_le_regular_square {p q c : ℝ}
    (hp0 : 0 ≤ p) (hpπ : p ≤ Real.pi) (hq0 : 0 ≤ q) (hqπ : q ≤ Real.pi)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hrelation : (1+Real.cos p)*(1+Real.cos q) =
      c^2*((1-Real.cos p)*(1-Real.cos q))) :
    p+q ≤ 2*Real.arccos ((c-1)/(c+1)) := by
  have hhalf := cos_half_sum_contact_angles hp0 hpπ hq0 hqπ hc0 hrelation
  have hs : (c-1)/(c+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc1.le)
    (by linarith only [hc0])
  have hcos : (c-1)/(c+1) ≤ Real.cos ((p+q)/2) := by
    rw [hhalf]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left (Real.cos_le_one ((p-q)/2)) hs
  have h := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (by linarith : 0 ≤ (p+q)/2) (by linarith : (p+q)/2 ≤ Real.pi)] at h
  linarith only [h]

theorem cos_equal_contact_corner {d : ℕ} {x y z : Space d} {c : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : inner ℝ x y = c) (hxz : inner ℝ x z = c) :
    Real.cos (InnerProductGeometry.angle (y-c • x) (z-c • x)) =
      (inner ℝ y z-c^2)/(1-c^2) := by
  have hyx := (real_inner_comm x y).trans hxy
  have hin : inner ℝ (y-c • x) (z-c • x) = inner ℝ y z-c^2 := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hxz,hyx,inner_self_eq_one_of_norm_eq_one hx]
    ring
  have hny : ‖y-c • x‖^2 = 1-c^2 := by
    simpa only [hxy] using norm_sq_tangentProjection hx hy
  have hnz : ‖z-c • x‖^2 = 1-c^2 := by
    simpa only [hxz] using norm_sq_tangentProjection hx hz
  have hnorm : ‖y-c • x‖ = ‖z-c • x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hny.trans hnz.symm)
  rw [InnerProductGeometry.cos_angle,hin,← hnorm,← pow_two,hny]

/-- Rank three forces the trigonometric relation for two successive corners
of any equilateral quadrilateral with distinct opposite vertices. -/
theorem equilateral_quadrilateral_corner_relation (X : Configuration 3 4) {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c)
    (h02 : X 0 ≠ X 2) (h13 : X 1 ≠ X 3) :
    let p := InnerProductGeometry.angle (X 1-c • X 0) (X 3-c • X 0)
    let q := InnerProductGeometry.angle (X 0-c • X 1) (X 2-c • X 1)
    (1+Real.cos p)*(1+Real.cos q) = c^2*((1-Real.cos p)*(1-Real.cos q)) := by
  dsimp only
  have hdiag := equilateral_quadrilateral_diagonal_identity X hunit h01 h12 h23 h30 h02 h13
  have h10 := (real_inner_comm (X 0) (X 1)).trans h01
  have h03 := (real_inner_comm (X 3) (X 0)).trans h30
  have hp := cos_equal_contact_corner (hunit 0) (hunit 1) (hunit 3) h01 h03
  have hq := cos_equal_contact_corner (hunit 1) (hunit 0) (hunit 2) h10 h12
  rw [hp,hq]
  have hden : 1-c^2 ≠ 0 := by
    have hpos := mul_pos (sub_pos.mpr hc1) (show 0 < 1+c by linarith only [hc0])
    nlinarith only [hpos]
  apply sub_eq_zero.mp
  calc
    _ = ((1+inner ℝ (X 0) (X 2))*(1+inner ℝ (X 1) (X 3))-4*c^2)/(1-c^2) := by
      field_simp
      ring
    _ = 0 := by rw [hdiag,sub_self,zero_div]

/-- The actual successive corner angles of the four original unit vectors satisfy
the regular-square bound; the Gram and trigonometric identities are derived inside. -/
theorem equilateral_quadrilateral_corner_sum_le (X : Configuration 3 4) {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c)
    (h02 : X 0 ≠ X 2) (h13 : X 1 ≠ X 3) :
    InnerProductGeometry.angle (X 1-c • X 0) (X 3-c • X 0)+
      InnerProductGeometry.angle (X 0-c • X 1) (X 2-c • X 1) ≤
        2*Real.arccos ((c-1)/(c+1)) := by
  exact angle_sum_le_regular_square (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _) (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _) hc0 hc1
    (equilateral_quadrilateral_corner_relation X hunit hc0 hc1 h01 h12 h23 h30 h02 h13)

theorem triangle_angle_add_square_angle_lt_pi {c : ℝ} (hc : 1/2 < c) :
    Real.arccos (c/(1+c))+Real.arccos ((c-1)/(c+1)) < Real.pi := by
  have hden : 0 < c+1 := by linarith only [hc]
  have hlo : -1 ≤ (1-c)/(c+1) := (le_div_iff₀ hden).mpr (by linarith)
  have hhi : c/(c+1) ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hlt : (1-c)/(c+1) < c/(c+1) :=
    (div_lt_div_iff_of_pos_right hden).mpr (by linarith only [hc])
  have h := Real.arccos_lt_arccos hlo hlt hhi
  have hneg : (1-c)/(c+1) = -((c-1)/(c+1)) := by ring
  rw [hneg,Real.arccos_neg] at h
  rw [add_comm 1 c]
  linarith only [h]

/-- The strict quadrilateral inequality needed by the simplified eight-line
certificates, with no numerical angle constants or polygon-area premise. -/
theorem equilateral_quadrilateral_corner_sum_add_triangle_lt (X : Configuration 3 4)
    {c : ℝ} (hunit : ∀ i, ‖X i‖ = 1) (hc : 1/2 < c) (hc1 : c < 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c)
    (h02 : X 0 ≠ X 2) (h13 : X 1 ≠ X 3) :
    InnerProductGeometry.angle (X 1-c • X 0) (X 3-c • X 0)+
      InnerProductGeometry.angle (X 0-c • X 1) (X 2-c • X 1)+
        2*Real.arccos (c/(1+c)) < 2*Real.pi := by
  have h := equilateral_quadrilateral_corner_sum_le X hunit (by linarith only [hc])
    hc1 h01 h12 h23 h30 h02 h13
  have hstrict := triangle_angle_add_square_angle_lt_pi hc
  linarith only [h,hstrict]

private theorem equal_contact_corner_eq_arccos {d : ℕ} {x y z : Space d} {c : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : inner ℝ x y = c) (hxz : inner ℝ x z = c) :
    InnerProductGeometry.angle (y-c • x) (z-c • x) =
      Real.arccos ((inner ℝ y z-c^2)/(1-c^2)) := by
  have h := congrArg Real.arccos (cos_equal_contact_corner hx hy hz hxy hxz)
  rwa [Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _)] at h

theorem equilateral_quadrilateral_opposite_corner_eq (X : Configuration 3 4) {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c) :
    InnerProductGeometry.angle (X 1-c • X 0) (X 3-c • X 0) =
      InnerProductGeometry.angle (X 1-c • X 2) (X 3-c • X 2) := by
  have h03 := (real_inner_comm (X 3) (X 0)).trans h30
  have h21 := (real_inner_comm (X 1) (X 2)).trans h12
  rw [equal_contact_corner_eq_arccos (hunit 0) (hunit 1) (hunit 3) h01 h03,
    equal_contact_corner_eq_arccos (hunit 2) (hunit 1) (hunit 3) h21 h23]

end LinePackings
