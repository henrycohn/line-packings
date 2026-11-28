module

public import LinePackings.Geometry.Convex.SchlegelFarParameters
public import LinePackings.Geometry.Convex.SchlegelFarPoints
public import LinePackings.Geometry.Convex.SchlegelInverses
public import Mathlib.Topology.Homeomorph.Defs

/-! # The complete closed Schlegel patch with both explicit inverse formulas

The source is every feasible point active on at least one other support.
The target is the entire feasible height-one section, including its boundary.
Neither set is defined using equality of proposed map images.
-/

public section

namespace LinePackings

theorem exists_schlegel_homeomorph {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (a : I → E →L[ℝ] ℝ) (i₀ : I) (v : E) (hv : 1 < a i₀ v)
    (hother : ∀ i, i ≠ i₀ → a i v < 1)
    (j : I) (hj : j ≠ i₀) (hopp : a j = -a i₀) :
    ∃ m : {y : E // (∀ i, a i y ≤ 1) ∧ a i₀ y = 1} → ℝ,
      Continuous m ∧
      (∀ y, (a i₀ v-1)/(a i₀ v+1) ≤ m y ∧ 0 < m y ∧ m y ≤ 1 ∧
        (∀ i, i ≠ i₀ → a i (y.val-v)/(1-a i v) ≤ m y) ∧
        ∃ i, i ≠ i₀ ∧ a i (y.val-v)/(1-a i v) = m y) ∧
    ∃ e : {x : E // (∀ i, a i x ≤ 1) ∧ ∃ i, i ≠ i₀ ∧ a i x = 1} ≃ₜ
        {y : E // (∀ i, a i y ≤ 1) ∧ a i₀ y = 1},
      (∀ x, (e x).val = v+((a i₀ v-1)/(a i₀ v-a i₀ x.val)) • (x.val-v)) ∧
      ∀ y, (e.symm y).val = v+(m y)⁻¹ • (y.val-v) := by
  obtain ⟨m,hmc,hm⟩ := exists_schlegel_far_parameters a i₀ v hv hother j hj hopp
  let B := {x : E // (∀ i, a i x ≤ 1) ∧ ∃ i, i ≠ i₀ ∧ a i x = 1}
  let F := {y : E // (∀ i, a i y ≤ 1) ∧ a i₀ y = 1}
  let project (x : B) : F :=
    ⟨v+((a i₀ v-1)/(a i₀ v-a i₀ x.val)) • (x.val-v),
      schlegel_projection_mem_halfspaces a i₀ v hv hother x.val x.property.1,
      (schlegel_projection_parameter (a i₀) v hv x.val (x.property.1 i₀)).2.2⟩
  let far (y : F) : B :=
    ⟨v+(m y)⁻¹ • (y.val-v),schlegel_far_point_mem_other_face a i₀ v hv hother
      y.val y.property.2 (m y) (hm y).2.1 (hm y).2.2.1 (hm y).2.2.2.1 (hm y).2.2.2.2⟩
  have hleft (x : B) : far (project x) = x := by
    let y := project x
    let r := (a i₀ v-1)/(a i₀ v-a i₀ x.val)
    have hr : 0 < r := (schlegel_projection_parameter (a i₀) v hv x.val (x.property.1 i₀)).1
    have hmr : m y = r := by
      apply le_antisymm
      · obtain ⟨i,hi,hmi⟩ := (hm y).2.2.2.2
        rw [← hmi]
        exact schlegel_support_ratio_le (a i) v (hother i hi) r hr.le x.val (x.property.1 i)
      · obtain ⟨i,hi,hxi⟩ := x.property.2
        have h := (hm y).2.2.2.1 i hi
        have heq : a i (y.val-v)/(1-a i v) = r :=
          schlegel_support_ratio_eq (a i) v (hother i hi) r x.val hxi
        rwa [heq] at h
    apply Subtype.ext
    change v+(m y)⁻¹ • (y.val-v) = x.val
    rw [hmr]
    change v+r⁻¹ • ((v+r • (x.val-v))-v) = x.val
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul,add_sub_cancel]
  have hright (y : F) : project (far y) = y := by
    apply Subtype.ext
    exact schlegel_projection_far_point (a i₀) v hv y.val y.property.2 (m y) (hm y).2.1
  have hpc : Continuous project := by
    apply Continuous.subtype_mk
    exact (continuous_schlegel_projection (a i₀) v hv).comp
      (continuous_subtype_val.subtype_mk (fun x : B => x.property.1 i₀))
  have hfc : Continuous far := by
    apply Continuous.subtype_mk
    exact continuous_const.add ((hmc.inv₀ (fun y => ne_of_gt (hm y).2.1)).smul
      (continuous_subtype_val.sub continuous_const))
  let e : B ≃ₜ F := ⟨⟨project,far,hleft,hright⟩,hpc,hfc⟩
  exact ⟨m,hmc,hm,e,fun _ => rfl,fun _ => rfl⟩

end LinePackings
