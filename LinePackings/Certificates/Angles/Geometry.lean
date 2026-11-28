module

public import LinePackings.Certificates.Angles.Secants
public import LinePackings.Certificates.Angles.Sound
public import LinePackings.Geometry.Spherical.SphericalRhombus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Triangle, cap, and quadrilateral constants on geometric inputs -/

@[expose] public section
namespace LinePackings.Certificates.Angles
open Real LinePackings.Certificates.Map LinePackings InnerProductGeometry SphericalRhombus

/-- Triangle angle in the units used by the linear certificates. -/
noncomputable def triangleFraction (c : ℝ) : ℝ := arccos (c/(1+c)) / π

theorem cos_triangleFraction {c : ℝ} (hc : 0 ≤ c) :
    cos (π * triangleFraction c) = c/(1+c) := by
  rw [triangleFraction, mul_comm π, div_mul_cancel₀ _ pi_ne_zero]
  have hd : 0 < 1+c := add_pos_of_pos_of_nonneg zero_lt_one hc
  exact cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hc hd.le))
    ((div_le_one hd).mpr (by linarith))

theorem ParOk.triangleFraction_bounds {P : Par} {cLo cHi c : ℝ} (hp : ParOk P cLo cHi)
    (hl : 0 ≤ cLo) (hc : cLo ≤ c) (hc' : c ≤ cHi) :
    (P.loN : ℝ) / P.loD < triangleFraction c ∧ triangleFraction c < (P.hi2N : ℝ) / P.hi2D := by
  have ha0 := div_nonneg (arccos_nonneg (c/(1+c))) pi_pos.le
  have ha1 := (div_le_one pi_pos).mpr (arccos_le_pi (c/(1+c)))
  obtain ⟨hlo,_,hhi⟩ := hp.angle (by linarith only [hl]) hc hc' ha0 ha1
    (cos_triangleFraction (hl.trans hc)) true
  constructor
  · exact (div_lt_iff₀ (Nat.cast_pos.mpr hp.pos.1)).mpr
      ((mul_comm _ _).subst ((hlo.2 rfl) : (P.loN : ℝ) < P.loD * triangleFraction c))
  · exact (lt_div_iff₀ (Nat.cast_pos.mpr hp.pos.2.2.1)).mpr
      (by rw [mul_comm]; exact hhi.2 rfl)

/-- The rational cap factor is strictly below the reciprocal of the cosine
of the half-side of the spherical face. -/
theorem ParOk.capFactor_lt {P : Par} {cLo cHi c : ℝ} (hp : ParOk P cLo cHi)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hupper : c ≤ cHi) :
    (P.C : ℝ)/P.D < 1 / cos (arccos c / 2) := by
  have hd : (0:ℝ) < P.D := Nat.cast_pos.mpr hp.pos.2.2.2
  rw [cos_half ((by linarith [pi_pos] : -π ≤ 0).trans (arccos_nonneg _)) (arccos_le_pi _),
    cos_arccos (by linarith only [hc]) hc1]
  have hsc : 0 < (1+c)/2 := by linarith only [hc]
  have hs : 0 < sqrt ((1+c)/2) := sqrt_pos.mpr hsc
  apply (div_lt_div_iff₀ hd hs).mpr
  rw [one_mul]
  apply (sq_lt_sq₀ (mul_nonneg (Nat.cast_nonneg _) hs.le) hd.le).mp
  rw [mul_pow, sq_sqrt hsc.le]
  have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hupper) (sq_nonneg (P.C : ℝ))
  linarith only [h, hp.cap.2]

/-- The chord in a four-sided row bounds the mean of the two successive
corner angles of an actual unit quadrilateral. Opposite corners agree. -/
theorem ParOk.rhombus_secant {P : Par} {cLo cHi c : ℝ} (hp : ParOk P cLo cHi)
    (hlo : 0 ≤ cLo) (hc : cLo ≤ c) (hhi : c ≤ cHi) (hc1 : c < 1)
    {x : Configuration 3 4} (hx : IsRhombus x c) {e : Sec} (he : e ∈ P.secs) (hk : e.k = 4) :
    (e.L : ℝ)*((corner x c 0 + corner x c 1)/(2*π)) + e.In < e.S*triangleFraction c + e.Ip := by
  have h := hp.triangleFraction_bounds hlo hc hhi
  have hsec := hp.regularAngle_lt he h.1.le h.2.le
  have hreg : regularAngle (4*cos (π/(e.k : ℝ))^2) (π*triangleFraction c) =
      squareAngle c := by
    unfold regularAngle regularAngleCos squareAngle
    rw [hk, Nat.cast_ofNat, cos_pi_div_four, div_pow, sq_sqrt (by norm_num : 0 ≤ (2:ℝ)),
      cos_triangleFraction (hlo.trans hc)]
    congr 1
    field_simp [show 1+c ≠ 0 by linarith only [hlo.trans hc],show c+1 ≠ 0 by linarith only [hlo.trans hc]]
    ring
  rw [hreg] at hsec
  have hsum : corner x c 0 + corner x c 1 ≤ 2*squareAngle c := by
    change InnerProductGeometry.angle (x 3-c • x 0) (x 1-c • x 0) + _ ≤ _
    rw [angle_comm (x 3-c • x 0)]
    exact equilateral_quadrilateral_corner_sum_le x hx.unit (hlo.trans hc) hc1
      (hx.side 0) (hx.side 1) (hx.side 2) (hx.side 3) (hx.injective.ne (by decide)) (hx.injective.ne (by decide))
  have hmean : (corner x c 0 + corner x c 1)/(2*π) ≤ squareAngle c / π := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [hsum]) pi_pos.le
  exact (add_le_add (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)) le_rfl).trans_lt hsec

end LinePackings.Certificates.Angles
