module

public import LinePackings.Geometry.Contact.ContactFanValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Inner products across a fan of equilateral contact triangles

The two neighbors on either side of a spoke are the two intersections of its
contact circles. The reflection identity thus gives a second-order recurrence
for their inner products with the first neighbor.
-/

public section
namespace LinePackings

private theorem fan_value_recurrence {c : ℝ} (hc : 0 ≤ c) (i : Fin 3) :
    (1+c) * (contactFanValue c ⟨i.val, by omega⟩ +
      contactFanValue c ⟨i.val+2, by omega⟩) =
      2*c*(c + contactFanValue c ⟨i.val+1, by omega⟩) := by
  have hd : 1+c ≠ 0 := (by linarith only [hc] : 0 < 1+c).ne'
  fin_cases i <;> norm_num [contactFanValue] <;> field_simp <;> ring

/-- A chain of contact triangles with center `p` and successive rim vertices `u i`. -/
structure TriangleFanGeometry (c : ℝ) (p : Space 3) (u : ℕ → Space 3) (j : ℕ) : Prop where
  center : ‖p‖ = 1
  unit : ∀ i ≤ j, ‖u i‖ = 1
  spoke : ∀ i ≤ j, inner ℝ p (u i) = c
  rim : ∀ i < j, inner ℝ (u i) (u (i+1)) = c
  distinct : ∀ i, i+2 ≤ j → u i ≠ u (i+2)

theorem TriangleFanGeometry.reflection {c : ℝ} {p : Space 3} {u : ℕ → Space 3} {j : ℕ}
    (G : TriangleFanGeometry c p u j) (hc : c < 1) {i : ℕ} (hi : i+2 ≤ j) :
    (1+c) • (u i + u (i+2)) = (2*c) • (p + u (i+1)) := by
  let v : Configuration 3 4 := ![p, u i, u (i+1), u (i+2)]
  have hunit : ∀ k, ‖v k‖ = 1 := by
    intro k
    fin_cases k
    · exact G.center
    · exact G.unit i (by omega)
    · exact G.unit (i+1) (by omega)
    · exact G.unit (i+2) hi
  have hne : p ≠ u (i+1) := by
    intro he
    have h := G.spoke (i+1) (by omega)
    rw [← he, inner_self_eq_one_of_norm_eq_one G.center] at h
    exact hc.ne h.symm
  have h := equilateral_quadrilateral_reflection v hunit (G.spoke i (by omega))
    (G.rim i (by omega)) (G.rim (i+1) (by omega))
    ((real_inner_comm _ _).trans (G.spoke (i+2) hi)) hne (G.distinct i hi)
  change (1+inner ℝ p (u (i+1))) • (u i + u (i+2)) = (2*c) • (p+u (i+1)) at h
  rwa [G.spoke (i+1) (by omega)] at h

/-- The endpoint product across up to four triangles is the rational fan value. -/
theorem TriangleFanGeometry.inner_eq {c : ℝ} {p : Space 3} {u : ℕ → Space 3} {j : Fin 5}
    (G : TriangleFanGeometry c p u j.val) (hc : 0 ≤ c) (hc₁ : c < 1) :
    inner ℝ (u 0) (u j.val) = contactFanValue c j := by
  have step (i : ℕ) (hi : i+2 ≤ j.val) :
      (1+c) * (inner ℝ (u 0) (u i) + inner ℝ (u 0) (u (i+2))) =
        2*c*(c + inner ℝ (u 0) (u (i+1))) := by
    have h := congrArg (inner ℝ (u 0)) (G.reflection hc₁ hi)
    have h₀ : inner ℝ (u 0) p = c := (real_inner_comm _ _).trans (G.spoke 0 (Nat.zero_le _))
    simpa only [inner_add_right, real_inner_smul_right, h₀] using h
  have vals (i : ℕ) : ∀ hi : i ≤ j.val,
      inner ℝ (u 0) (u i) = contactFanValue c ⟨i, by omega⟩ := by
    induction i using Nat.twoStepInduction with
    | zero => intro hi; exact inner_self_eq_one_of_norm_eq_one (G.unit 0 hi)
    | one => intro hi; exact G.rim 0 hi
    | more i h₀ h₁ =>
      intro hi
      have hs := step i hi
      rw [h₀ (by omega), h₁ (by omega)] at hs
      have hv := fan_value_recurrence hc ⟨i, by omega⟩
      exact (mul_left_cancel₀ (by linarith only [hc] : (1+c) ≠ 0)
        (show (1+c) * inner ℝ (u 0) (u (i+2)) = _ by linear_combination hs - hv))
  exact vals j.val le_rfl

end LinePackings
