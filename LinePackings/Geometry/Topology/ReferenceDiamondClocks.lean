module

public import LinePackings.Geometry.Topology.ReferenceDiamond
public import LinePackings.Geometry.Topology.ReferenceTriangleClocks

/-! # The complete parent reference clock with arbitrary positive arc lengths

The upper and lower outer arcs have the two original lengths. Their only
cross-coincidences are the two actual joins. The standard additive circle,
both complete closed intervals and the entire diamond frontier are retained.
-/

public section

namespace LinePackings

theorem existsUnique_referenceDiamond_clock (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃! d : AddCircle (a+b) → ℂ, Topology.IsClosedEmbedding d ∧
      (∀ x ∈ Set.Icc 0 a, d (x : AddCircle (a+b)) = upperReferenceArc (x/a)) ∧
      (∀ x ∈ Set.Icc a (a+b), d (x : AddCircle (a+b)) = -upperReferenceArc ((x-a)/b)) ∧
      Set.range d = frontier referenceDiamond := by
  let f : ℝ → ℂ := fun x => upperReferenceArc (x/a)
  let g : ℝ → ℂ := fun x => -upperReferenceArc ((x-a)/b)
  have hf : Continuous f := continuous_upperReferenceArc.comp (continuous_id.div_const a)
  have hg : Continuous g :=
    (continuous_upperReferenceArc.comp ((continuous_id.sub continuous_const).div_const b)).neg
  have hf0 : f 0 = 1 := by change upperReferenceArc (0/a) = 1; rw [zero_div,upperReferenceArc_zero]
  have hfa : f a = -1 := by change upperReferenceArc (a/a) = -1; rw [div_self ha.ne',upperReferenceArc_one]
  have hga : g a = -1 := by
    change -upperReferenceArc ((a-a)/b) = -1
    rw [sub_self,zero_div,upperReferenceArc_zero]
  have hgend : g (a+b) = 1 := by
    change -upperReferenceArc ((a+b-a)/b) = 1
    rw [add_sub_cancel_left,div_self hb.ne',upperReferenceArc_one,neg_neg]
  have hfi : Set.InjOn f (Set.Icc 0 a) := by
    intro x _ y _ hxy
    exact (div_left_inj₀ ha.ne').mp (upperReferenceArc_injective hxy)
  have hgi : Set.InjOn g (Set.Icc a (a+b)) := by
    intro x _ y _ hxy
    have h := (div_left_inj₀ hb.ne').mp (upperReferenceArc_injective (neg_injective hxy))
    linarith only [h]
  have hcross : ∀ x ∈ Set.Icc 0 a, ∀ y ∈ Set.Icc a (a+b), f x = g y →
      (x = a ∧ y = a) ∨ (x = 0 ∧ y = a+b) := by
    intro x hx y hy hxy
    have hleft : 0 ≤ (upperReferenceArc (x/a)).im :=
      upperReferenceArc_im_nonneg ⟨div_nonneg hx.1 ha.le,(div_le_one ha).mpr hx.2⟩
    have hright : 0 ≤ (upperReferenceArc ((y-a)/b)).im :=
      upperReferenceArc_im_nonneg ⟨div_nonneg (sub_nonneg.mpr hy.1) hb.le,
        (div_le_one hb).mpr (by linarith only [hy.2])⟩
    have heq := congrArg Complex.im hxy
    change (upperReferenceArc (x/a)).im = -(upperReferenceArc ((y-a)/b)).im at heq
    have hi : (upperReferenceArc (x/a)).im = 0 := by linarith only [hleft,hright,heq]
    rcases upperReferenceArc_im_eq_zero_iff.mp hi with hx0 | hx1
    · have hxzero : x = 0 := (div_eq_zero_iff.mp hx0).resolve_right ha.ne'
      have heq' : g y = g (a+b) := hxy.symm.trans (by rw [hxzero]; exact hf0.trans hgend.symm)
      exact Or.inr ⟨hxzero,hgi hy ⟨(lt_add_of_pos_right a hb).le,le_rfl⟩ heq'⟩
    · have hxa : x = a := (div_eq_one_iff_eq ha.ne').mp hx1
      have heq' : g y = g a := hxy.symm.trans (by rw [hxa]; exact hfa.trans hga.symm)
      exact Or.inl ⟨hxa,hgi hy ⟨le_rfl,(lt_add_of_pos_right a hb).le⟩ heq'⟩
  obtain ⟨d,⟨hd,hleft,hright⟩,hunique⟩ := existsUnique_twoInterval_circle_embedding ha
    (lt_add_of_pos_right a hb) f g hf hg (hfa.trans hga.symm) (hf0.trans hgend.symm) hfi hgi hcross
  have hfrange : f '' Set.Icc 0 a = Set.range (fun t : unitInterval => upperReferenceArc (t : ℝ)) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x/a,⟨div_nonneg hx.1 ha.le,(div_le_one ha).mpr hx.2⟩⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨a*(u : ℝ),⟨mul_nonneg ha.le u.property.1,?_⟩,?_⟩
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 ha.le
      · change upperReferenceArc (a*(u : ℝ)/a) = _
        rw [mul_div_cancel_left₀ _ ha.ne']
  have hgrange : g '' Set.Icc a (a+b) = Set.range (fun t : unitInterval => -upperReferenceArc (t : ℝ)) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨(x-a)/b,⟨div_nonneg (sub_nonneg.mpr hx.1) hb.le,
        (div_le_one hb).mpr (by linarith only [hx.2])⟩⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨a+b*(u : ℝ),⟨by linarith only [mul_nonneg hb.le u.property.1],?_⟩,?_⟩
      · have h := mul_le_mul_of_nonneg_left u.property.2 hb.le
        simpa only [mul_one] using add_le_add le_rfl h
      · change -upperReferenceArc ((a+b*(u : ℝ)-a)/b) = _
        rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hb.ne']
  refine ⟨d,⟨hd,hleft,hright,?_⟩,?_⟩
  · rw [range_twoInterval_circle_values ha (lt_add_of_pos_right a hb) f g d hleft hright,
      hfrange,hgrange,frontier_referenceDiamond_eq_outer_arcs]
  · intro e he
    exact hunique e ⟨he.1,he.2.1,he.2.2.1⟩

end LinePackings
