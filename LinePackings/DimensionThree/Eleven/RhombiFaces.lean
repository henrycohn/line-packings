module

public import LinePackings.DimensionThree.Eleven.Rhombi
public import LinePackings.Geometry.Spherical.SphericalRhombus
import LinePackings.Geometry.QuadrilateralCornerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Fivefold symmetry from ten actual equilateral faces

The first five faces have their pole angle at position zero. The next
five faces use the lift with the opposite of the outer vertex at position
two. The three kinds of vertex turns give the equations for the five
unknown inner angles.
-/

@[expose] public section
namespace LinePackings.ElevenRhombi
open Real SphericalRhombus InnerProductGeometry

def poleFace (P : Space 3) (y z : Fin 5 → Space 3) (i : Fin 5) : Configuration 3 4 :=
  ![P, y i, z i, y (i+1)]

noncomputable def outerFace (y z : Fin 5 → Space 3) (i : Fin 5) : Configuration 3 4 :=
  ![y i, z i, -z (i+2), z (i+4)]

private theorem eq_partner_of_contact_angles {c p q : ℝ} (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hpπ : p < π) (hq : 0 ≤ q) (hqπ : q < π)
    (hrel : (1+cos p)*(1+cos q) = c^2*((1-cos p)*(1-cos q))) :
    q = partnerAngle c p := by
  have he := cos_half_mul_cos_half_of_contact_angles hp hpπ.le hq hqπ.le hc hrel
  have cp : 0 < cos (p/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [hp,pi_pos],by linarith only [hpπ]⟩
  have cq : 0 < cos (q/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [hq,pi_pos],by linarith only [hqπ]⟩
  have hmul : (c*tan (p/2)) * tan (q/2) = 1 := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    field_simp [cp.ne',cq.ne']
    linarith only [he]
  have ht : 0 < c*tan (p/2) := lt_of_le_of_ne (mul_nonneg hc
    (tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith only [hp]) (by linarith only [hpπ])))
    (left_ne_zero_of_mul_eq_one hmul).symm
  have htan : tan (q/2) = 1/(c*tan (p/2)) :=
    (eq_div_iff ht.ne').mpr ((mul_comm ..).trans hmul)
  have h := arctan_inv_of_pos ht
  rw [inv_eq_one_div, ← htan, arctan_tan (by linarith only [hq,pi_pos])
    (by linarith only [hqπ])] at h
  unfold partnerAngle
  linarith only [h]

private theorem corner_bound {x : Configuration 3 4} {c : ℝ} (hx : IsRhombus x c)
    (hc : 0 < c) (hc1 : c < 1) (i : Fin 4)
    (hd : inner ℝ (x i) (x (i+2)) ≤ c) : corner x c i ≤ 2*triangleAngle c := by
  let v (j : Fin 4) := x (i+j)
  have side (j : Fin 4) : inner ℝ (v j) (v (j+1)) = c := by
    simpa only [v,add_assoc] using hx.side (i+j)
  have inj : Function.Injective v := hx.injective.comp (add_right_injective i)
  have h := equilateral_quadrilateral_corner_le_twice_triangle v (fun j => hx.unit _) hc hc1
    (side 0) (side 1) (side 2) (side 3) (inj.ne (by decide)) (inj.ne (by decide))
    (by simpa only [v,add_zero] using hd)
  change angle (x (i-1)-c • x i) (x (i+1)-c • x i) ≤ _
  rw [angle_comm]
  have hi : i-1 = i+3 := by rw [sub_eq_add_neg]; rfl
  simpa only [hi,v,add_zero,triangleAngle] using h

private theorem corner_partners {x : Configuration 3 4} {c : ℝ} (hx : IsRhombus x c)
    (hc : 0 < c) (hc1 : c < 1) (hd : ∀ i : Fin 4, inner ℝ (x i) (x (i+2)) ≤ c) :
    corner x c 0 = partnerAngle c (corner x c 1) ∧
      corner x c 1 = partnerAngle c (corner x c 0) := by
  have hα := arccos_lt_pi_div_two.mpr (div_pos hc (add_pos zero_lt_one hc))
  change triangleAngle c < π/2 at hα
  have ltπ (j : Fin 4) : corner x c j < π := by
    linarith only [corner_bound hx hc hc1 j (hd j),hα]
  have rel := equilateral_quadrilateral_corner_relation x hx.unit hc.le hc1
    (hx.side 0) (hx.side 1) (hx.side 2) (hx.side 3)
    (hx.injective.ne (by decide)) (hx.injective.ne (by decide))
  have a0 : corner x c 0 = angle (x 1-c • x 0) (x 3-c • x 0) := angle_comm _ _
  change (1+cos (angle (x 1-c • x 0) (x 3-c • x 0))) * (1+cos (corner x c 1)) =
    c^2*((1-cos (angle (x 1-c • x 0) (x 3-c • x 0))) * (1-cos (corner x c 1))) at rel
  rw [← a0] at rel
  refine ⟨eq_partner_of_contact_angles hc.le (angle_nonneg _ _) (ltπ 1) (angle_nonneg _ _)
    (ltπ 0) ?_, eq_partner_of_contact_angles hc.le (angle_nonneg _ _) (ltπ 0)
      (angle_nonneg _ _) (ltπ 1) rel⟩
  simpa only [mul_comm (1+cos (corner x c 1)), mul_comm (1-cos (corner x c 1))] using rel

/-- The actual corner angles of two cyclic families of five spherical
rhombi obey fivefold symmetry when they meet with the three indicated
full turns. All bounds and adjacent-angle relations follow from their
unit vectors, equal sides and diagonal bounds. -/
theorem pole_angles_of_face_turns {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1)
    (A B : Fin 5 → Configuration 3 4)
    (hA : ∀ i, IsRhombus (A i) c ∧
      ∀ j : Fin 4, inner ℝ (A i j) (A i (j+2)) ≤ c)
    (hB : ∀ i, IsRhombus (B i) c ∧
      ∀ j : Fin 4, inner ℝ (B i j) (B i (j+2)) ≤ c)
    (hP : ∑ i, corner (A i) c 0 = 2*π)
    (hY : ∀ i, corner (A (i+4)) c 3 + corner (A i) c 1 + corner (B i) c 0 = 2*π)
    (hZ : ∀ i, corner (A i) c 2 + corner (B i) c 1 + corner (B (i+1)) c 3 +
      corner (B (i+3)) c 2 = 2*π) :
    ∀ i, corner (A i) c 0 = 2*π/5 := by
  have hc0 : 0 < c := by linarith only [hc.1]
  apply (pole_angles_eq hc.1 hc.2.le (fun i => corner (A i) c 1) (fun i => corner (B i) c 0)
    (fun i => corner (A i) c 0) (fun i => corner (B i) c 1) ?_ ?_ ?_ ?_ hP ?_ ?_).2
  · exact fun i => ⟨angle_nonneg _ _, corner_bound (hA i).1 hc0 hc.2 1 ((hA i).2 1)⟩
  · exact fun i => corner_bound (hB i).1 hc0 hc.2 0 ((hB i).2 0)
  · exact fun i => (corner_partners (hA i).1 hc0 hc.2 (hA i).2).1
  · exact fun i => (corner_partners (hB i).1 hc0 hc.2 (hB i).2).2
  · intro i
    rw [← (hA (i+4)).1.opposite_corners 1]
    exact hY i
  · intro i
    rw [← (hA i).1.opposite_corners 0, ← (hB (i+1)).1.opposite_corners 1,
      ← (hB (i+3)).1.opposite_corners 0]
    exact hZ i

end LinePackings.ElevenRhombi
