module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Central projection onto a supporting plane from an exterior pole

The entire closed lower halfspace is a valid domain. Its projection
parameter is positive and at most one, and every other supporting
halfspace containing the pole is preserved. The height-one plane is fixed.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem schlegel_projection_parameter (f : E →L[ℝ] ℝ) (v : E)
    (hv : 1 < f v) (x : E) (hx : f x ≤ 1) :
    let r := (f v-1)/(f v-f x)
    0 < r ∧ r ≤ 1 ∧ f (v+r • (x-v)) = 1 := by
  let r := (f v-1)/(f v-f x)
  have hden : 0 < f v-f x := sub_pos.mpr (hx.trans_lt hv)
  have hr : 0 < r := div_pos (sub_pos.mpr hv) hden
  have hle : r ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left hx _)
  have heq : r*(f v-f x) = f v-1 := div_mul_cancel₀ _ (ne_of_gt hden)
  refine ⟨hr,hle,?_⟩
  rw [map_add,map_smul,map_sub,smul_eq_mul,mul_sub]
  rw [mul_sub] at heq
  linarith only [heq]

theorem schlegel_projection_mem_halfspaces {I : Type*}
    (a : I → E →L[ℝ] ℝ) (i₀ : I) (v : E) (hv : 1 < a i₀ v)
    (hother : ∀ i, i ≠ i₀ → a i v < 1) (x : E) (hx : ∀ i, a i x ≤ 1) :
    ∀ i, a i (v+((a i₀ v-1)/(a i₀ v-a i₀ x)) • (x-v)) ≤ 1 := by
  obtain ⟨hr,hle,hheight⟩ := schlegel_projection_parameter (a i₀) v hv x (hx i₀)
  let r := (a i₀ v-1)/(a i₀ v-a i₀ x)
  intro i
  by_cases hi : i = i₀
  · subst i
    exact hheight.le
  · change a i (v+r • (x-v)) ≤ 1
    rw [map_add,map_smul,map_sub,smul_eq_mul]
    calc
      a i v+r*(a i x-a i v) = (1-r)*a i v+r*a i x := by ring
      _ ≤ (1-r)*1+r*1 := add_le_add
        (mul_le_mul_of_nonneg_left (hother i hi).le (sub_nonneg.mpr hle))
        (mul_le_mul_of_nonneg_left (hx i) hr.le)
      _ = 1 := by ring

theorem schlegel_projection_fixed (f : E →L[ℝ] ℝ) (v : E)
    (hv : 1 < f v) (x : E) (hx : f x = 1) :
    v+((f v-1)/(f v-f x)) • (x-v) = x := by
  rw [hx,div_self (ne_of_gt (sub_pos.mpr hv)),one_smul,add_sub_cancel]

theorem continuous_schlegel_projection (f : E →L[ℝ] ℝ) (v : E) (hv : 1 < f v) :
    Continuous (fun x : {x : E // f x ≤ 1} =>
      v+((f v-1)/(f v-f x.val)) • (x.val-v)) := by
  have hden (x : {x : E // f x ≤ 1}) : f v-f x.val ≠ 0 :=
    ne_of_gt (sub_pos.mpr (x.property.trans_lt hv))
  exact continuous_const.add ((continuous_const.div
    (continuous_const.sub (f.continuous.comp continuous_subtype_val)) hden).smul
    (continuous_subtype_val.sub continuous_const))

end LinePackings
