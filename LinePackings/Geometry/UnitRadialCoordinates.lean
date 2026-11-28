module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval

/-! # Exact radial coordinates of unit vectors

On a closed unit radius interval, equality of scaled unit vectors fixes
the radius; away from zero it also fixes the direction.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_unitInterval_smul (r : unitInterval) {u : E} (hu : ‖u‖ = 1) :
    ‖(r : ℝ) • u‖ = (r : ℝ) := by
  rw [norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg r.property.1,mul_one]

theorem unitInterval_smul_eq_iff (r s : unitInterval) {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (r : ℝ) • u = (s : ℝ) • v ↔ r = s ∧ (r = 0 ∨ u = v) := by
  constructor
  · intro h
    have hrs : r = s := Subtype.ext (by
      have hn := congrArg norm h
      simpa only [norm_unitInterval_smul r hu,norm_unitInterval_smul s hv] using hn)
    subst s
    refine ⟨rfl,?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have hr' : (r : ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr hr
      have hi := congrArg (fun w : E => (r : ℝ)⁻¹ • w) h
      simpa only [smul_smul,inv_mul_cancel₀ hr',one_smul] using hi
  · rintro ⟨rfl,hr | rfl⟩
    · rw [hr]
      change (0 : ℝ) • u = 0 • v
      rw [zero_smul,zero_smul]
    · rfl

end LinePackings
