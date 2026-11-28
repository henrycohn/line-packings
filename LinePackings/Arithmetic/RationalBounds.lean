module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact rational enclosure implications

Endpoint pairs are raw certificate data. `Mem` is literal closed-interval
membership. Each operation consumes the actual real-input memberships and
checked rational endpoint inequalities. Positive division and square roots
carry their required sign/squared-endpoint checks explicitly.
-/

@[expose] public section

namespace LinePackings.RationalBounds

def Mem (I : ℚ × ℚ) (x : ℝ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

theorem exact_mem (x : ℚ) : Mem (x,x) (x : ℝ) := ⟨le_rfl,le_rfl⟩

theorem weaken {I J : ℚ × ℚ} {x : ℝ} (hx : Mem I x)
    (hl : J.1 ≤ I.1) (hu : I.2 ≤ J.2) : Mem J x :=
  ⟨(Rat.cast_le.mpr hl).trans hx.1, hx.2.trans (Rat.cast_le.mpr hu)⟩

theorem add {I J K : ℚ × ℚ} {x y : ℝ} (hx : Mem I x) (hy : Mem J y)
    (hl : K.1 ≤ I.1+J.1) (hu : I.2+J.2 ≤ K.2) : Mem K (x+y) := by
  have hl' : (K.1:ℝ) ≤ (I.1:ℝ)+(J.1:ℝ) := by exact_mod_cast hl
  have hu' : (I.2:ℝ)+(J.2:ℝ) ≤ (K.2:ℝ) := by exact_mod_cast hu
  exact ⟨hl'.trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans hu'⟩

theorem sub {I J K : ℚ × ℚ} {x y : ℝ} (hx : Mem I x) (hy : Mem J y)
    (hl : K.1 ≤ I.1-J.2) (hu : I.2-J.1 ≤ K.2) : Mem K (x-y) := by
  have hl' : (K.1:ℝ) ≤ (I.1:ℝ)-(J.2:ℝ) := by exact_mod_cast hl
  have hu' : (I.2:ℝ)-(J.1:ℝ) ≤ (K.2:ℝ) := by exact_mod_cast hu
  exact ⟨hl'.trans (sub_le_sub hx.1 hy.2), (sub_le_sub hx.2 hy.1).trans hu'⟩

private theorem between_products {a l u : ℝ} (hl : l ≤ a) (hu : a ≤ u) (b : ℝ) :
    min (l*b) (u*b) ≤ a*b ∧ a*b ≤ max (l*b) (u*b) := by
  by_cases hb : 0 ≤ b
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hb),
      (mul_le_mul_of_nonneg_right hu hb).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu (le_of_not_ge hb)),
      (mul_le_mul_of_nonpos_right hl (le_of_not_ge hb)).trans (le_max_left _ _)⟩

theorem mul_constant_bounds {x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (a : ℝ) :
    min (a*l) (a*u) ≤ a*x ∧ a*x ≤ max (a*l) (a*u) := by
  simpa only [mul_comm] using between_products hl hu a

theorem mul {I J K : ℚ × ℚ} {x y : ℝ} (hx : Mem I x) (hy : Mem J y)
    (hl : K.1 ≤ min (min (I.1*J.1) (I.1*J.2)) (min (I.2*J.1) (I.2*J.2)))
    (hu : max (max (I.1*J.1) (I.1*J.2)) (max (I.2*J.1) (I.2*J.2)) ≤ K.2) :
    Mem K (x*y) := by
  have h := between_products hx.1 hx.2 y
  have h₀ : min ((I.1:ℝ)*J.1) ((I.1:ℝ)*J.2) ≤ (I.1:ℝ)*y ∧
      (I.1:ℝ)*y ≤ max ((I.1:ℝ)*J.1) ((I.1:ℝ)*J.2) := by
    simpa only [mul_comm] using between_products hy.1 hy.2 (I.1:ℝ)
  have h₁ : min ((I.2:ℝ)*J.1) ((I.2:ℝ)*J.2) ≤ (I.2:ℝ)*y ∧
      (I.2:ℝ)*y ≤ max ((I.2:ℝ)*J.1) ((I.2:ℝ)*J.2) := by
    simpa only [mul_comm] using between_products hy.1 hy.2 (I.2:ℝ)
  have hl' : (K.1:ℝ) ≤ min (min ((I.1:ℝ)*J.1) ((I.1:ℝ)*J.2))
      (min ((I.2:ℝ)*J.1) ((I.2:ℝ)*J.2)) := by exact_mod_cast hl
  have hu' : max (max ((I.1:ℝ)*J.1) ((I.1:ℝ)*J.2))
      (max ((I.2:ℝ)*J.1) ((I.2:ℝ)*J.2)) ≤ (K.2:ℝ) := by exact_mod_cast hu
  exact ⟨(le_min ((hl'.trans (min_le_left _ _)).trans h₀.1)
    ((hl'.trans (min_le_right _ _)).trans h₁.1)).trans h.1,
    h.2.trans ((max_le (h₀.2.trans ((le_max_left _ _).trans hu'))
      (h₁.2.trans ((le_max_right _ _).trans hu'))))⟩

theorem inv_pos {I K : ℚ × ℚ} {x : ℝ} (hx : Mem I x) (hI : 0 < I.1)
    (hl : K.1 ≤ 1/I.2) (hu : 1/I.1 ≤ K.2) : Mem K (1/x) := by
  have hl0 : (0:ℝ) < I.1 := Rat.cast_pos.mpr hI
  have hx0 := hl0.trans_le hx.1
  have hl' : (K.1:ℝ) ≤ 1/(I.2:ℝ) := by exact_mod_cast hl
  have hu' : 1/(I.1:ℝ) ≤ (K.2:ℝ) := by exact_mod_cast hu
  exact ⟨hl'.trans (one_div_le_one_div_of_le hx0 hx.2),
    (one_div_le_one_div_of_le hl0 hx.1).trans hu'⟩

theorem sqrt {I K : ℚ × ℚ} {x : ℝ} (hx : Mem I x)
    (hl0 : 0 ≤ K.1) (hu0 : 0 ≤ K.2) (hl : K.1^2 ≤ I.1) (hu : I.2 ≤ K.2^2) :
    Mem K (Real.sqrt x) := by
  have hl' : (K.1:ℝ)^2 ≤ x := (by exact_mod_cast hl : (K.1:ℝ)^2 ≤ (I.1:ℝ)).trans hx.1
  have hu' : x ≤ (K.2:ℝ)^2 := hx.2.trans (by exact_mod_cast hu)
  have hx0 : 0 ≤ x := (sq_nonneg (K.1:ℝ)).trans hl'
  constructor
  · apply (sq_le_sq₀ (Rat.cast_nonneg.mpr hl0) (Real.sqrt_nonneg x)).mp
    rwa [Real.sq_sqrt hx0]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg x) (Rat.cast_nonneg.mpr hu0)).mp
    rwa [Real.sq_sqrt hx0]

end LinePackings.RationalBounds
