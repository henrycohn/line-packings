module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first sublevel component of a latitude constraint

The half-angle substitution turns `a sin θ + t cos θ ≤ c` into a quadratic
inequality. When `0 < t < c ≤ a`, its larger root is at least one. On the
open northern hemisphere only the component below the smaller root remains.
The application separately excludes the equatorial endpoint.
-/

public section

namespace LinePackings

theorem halfAngleRoot_properties {a t c : ℝ} (ht : 0 < t) (htc : t < c) (hca : c ≤ a) :
    let q := (a-Real.sqrt (a^2+t^2-c^2))/(c+t)
    0 < q ∧ q ≤ (c-t)/(c+t) ∧ q < 1 ∧ (c+t)*q^2-2*a*q+c-t = 0 := by
  have hc : 0 < c := ht.trans htc
  have ha : 0 < a := hc.trans_le hca
  have hden : 0 < c+t := add_pos hc ht
  have hdiff : 0 < c-t := sub_pos.mpr htc
  have hΔ : 0 ≤ a^2+t^2-c^2 := by nlinarith only [hca, hc, ha, sq_nonneg t]
  have hs := Real.sq_sqrt hΔ
  have hd := Real.sqrt_nonneg (a^2+t^2-c^2)
  have htd : t ≤ Real.sqrt (a^2+t^2-c^2) := by
    nlinarith only [hs, hd, hca, hc, ha, ht]
  have hda : Real.sqrt (a^2+t^2-c^2) < a := by
    nlinarith only [hs, hd, ha, mul_pos hdiff hden]
  have hsum : 0 < a+Real.sqrt (a^2+t^2-c^2) := add_pos_of_pos_of_nonneg ha hd
  have hrat : (a-Real.sqrt (a^2+t^2-c^2))/(c+t) =
      (c-t)/(a+Real.sqrt (a^2+t^2-c^2)) := by
    apply (div_eq_div_iff hden.ne' hsum.ne').mpr
    nlinarith only [hs]
  dsimp only
  have hbound : (a-Real.sqrt (a^2+t^2-c^2))/(c+t) ≤ (c-t)/(c+t) := by
    rw [hrat]
    exact div_le_div_of_nonneg_left hdiff.le hden (add_le_add hca htd)
  refine ⟨div_pos (sub_pos.mpr hda) hden, hbound,
    hbound.trans_lt ((div_lt_one hden).mpr (by linarith only [ht])), ?_⟩
  calc
    _ = ((Real.sqrt (a^2+t^2-c^2))^2-(a^2+t^2-c^2))/(c+t) := by
      field_simp
      ring
    _ = 0 := by rw [hs]; simp

theorem latitude_sublevel_iff_halfAngle {a t c θ : ℝ}
    (ht : 0 < t) (htc : t < c) (hca : c ≤ a)
    (hθ0 : 0 ≤ θ) (hθhi : θ < Real.pi/2) :
    a*Real.sin θ+t*Real.cos θ ≤ c ↔
      θ ≤ 2*Real.arctan ((a-Real.sqrt (a^2+t^2-c^2))/(c+t)) := by
  let q := Real.tan (θ/2)
  let s := (a-Real.sqrt (a^2+t^2-c^2))/(c+t)
  obtain ⟨hs0, hsbound, hs1, hsroot⟩ := halfAngleRoot_properties ht htc hca
  have hden : 0 < c+t := by linarith only [ht, htc]
  have hpi := Real.pi_pos
  have hq1 : q < 1 := by
    have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
      (show 0 ≤ θ/2 by linarith only [hθ0])
      (show Real.pi/4 < Real.pi/2 by linarith only [hpi])
      (show θ/2 < Real.pi/4 by linarith only [hθhi])
    simpa only [Real.tan_pi_div_four] using h
  have hqmul := mul_lt_mul_of_pos_left hq1 hden
  have hsmul : s*(c+t) ≤ c-t := (le_div_iff₀ hden).mp hsbound
  have hnegative : (c+t)*(q+s)-2*a < 0 := by nlinarith only [hqmul, hsmul, hca]
  have hfactor : (c+t)*q^2-2*a*q+c-t = (q-s)*((c+t)*(q+s)-2*a) := by
    dsimp only [s] at hsroot ⊢
    nlinarith only [hsroot]
  have hquadratic : 0 ≤ (c+t)*q^2-2*a*q+c-t ↔ q ≤ s := by
    rw [hfactor]
    constructor
    · intro h
      by_contra hqs
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge hqs)) hnegative)
    · intro h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hnegative.le
  have hcos : Real.cos θ ≠ -1 := by
    have h := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ0, hpi], hθhi⟩
    linarith only [h]
  have hformula : c-(a*Real.sin θ+t*Real.cos θ) =
      ((c+t)*q^2-2*a*q+c-t)/(1+q^2) := by
    rw [Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
      Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq θ hcos]
    dsimp only [q]
    field_simp
    ring
  have harg : Real.arctan q = θ/2 := Real.arctan_tan
    (by linarith only [hθ0, hpi]) (by linarith only [hθhi, hpi])
  calc
    _ ↔ 0 ≤ (c+t)*q^2-2*a*q+c-t := by
      rw [← sub_nonneg, hformula, le_div_iff₀ (by positivity : 0 < 1+q^2), zero_mul]
    _ ↔ q ≤ s := hquadratic
    _ ↔ _ := by
      rw [← Real.arctan_le_arctan_iff, harg]
      dsimp only [s]
      constructor <;> intro h <;> linarith only [h]

end LinePackings
