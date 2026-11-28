module

public import LinePackings.Geometry.Topology.ReferenceTriangleArcs

/-! # Arbitrary positive-length boundary clocks on the reference triangle

The whole outer arc has the prescribed positive length, and the last unit
interval is exactly the literal closing segment. Both joins and every
closing parameter are included in the unique embedded circle construction.
-/

public section

namespace LinePackings

theorem existsUnique_upperReferenceTriangle_clock (a : ℝ) (ha : 0 < a) :
    ∃! d : AddCircle (a+1) → ℂ, Topology.IsClosedEmbedding d ∧
      (∀ x ∈ Set.Icc 0 a, d (x : AddCircle (a+1)) = upperReferenceArc (x/a)) ∧
      (∀ t : unitInterval, d ((a+(t : ℝ) : ℝ) : AddCircle (a+1)) =
        AffineMap.lineMap (-1 : ℂ) 1 (t : ℝ)) ∧
      Set.range d = frontier upperReferenceTriangle := by
  let f : ℝ → ℂ := fun x => upperReferenceArc (x/a)
  let g : ℝ → ℂ := fun x => AffineMap.lineMap (-1 : ℂ) 1 (x-a)
  have hf : Continuous f := continuous_upperReferenceArc.comp (continuous_id.div_const a)
  have hg : Continuous g := AffineMap.lineMap_continuous.comp (continuous_id.sub continuous_const)
  have hf0 : f 0 = 1 := by change upperReferenceArc (0/a) = 1; rw [zero_div,upperReferenceArc_zero]
  have hfa : f a = -1 := by change upperReferenceArc (a/a) = -1; rw [div_self ha.ne',upperReferenceArc_one]
  have hga : g a = -1 := by
    change AffineMap.lineMap (-1 : ℂ) 1 (a-a) = -1
    rw [sub_self,AffineMap.lineMap_apply_zero]
  have hgend : g (a+1) = 1 := by
    change AffineMap.lineMap (-1 : ℂ) 1 (a+1-a) = 1
    rw [add_sub_cancel_left,AffineMap.lineMap_apply_one]
  have hfi : Set.InjOn f (Set.Icc 0 a) := by
    intro x _ y _ hxy
    have hdiv := upperReferenceArc_injective hxy
    exact (div_left_inj₀ ha.ne').mp hdiv
  have hgi : Set.InjOn g (Set.Icc a (a+1)) := by
    intro x _ y _ hxy
    have hr := congrArg Complex.re hxy
    change (AffineMap.lineMap (-1 : ℂ) 1 (x-a)).re =
      (AffineMap.lineMap (-1 : ℂ) 1 (y-a)).re at hr
    rw [reference_chord_re,reference_chord_re] at hr
    linarith only [hr]
  have hcross : ∀ x ∈ Set.Icc 0 a, ∀ y ∈ Set.Icc a (a+1), f x = g y →
      (x = a ∧ y = a) ∨ (x = 0 ∧ y = a+1) := by
    intro x hx y hy hxy
    have hi : (upperReferenceArc (x/a)).im = 0 :=
      (congrArg Complex.im hxy).trans (reference_chord_im (y-a))
    rcases upperReferenceArc_im_eq_zero_iff.mp hi with hx0 | hx1
    · have hxzero : x = 0 := (div_eq_zero_iff).mp hx0 |>.resolve_right ha.ne'
      have heq : g y = g (a+1) := hxy.symm.trans (by rw [hxzero]; exact hf0.trans hgend.symm)
      exact Or.inr ⟨hxzero,hgi hy ⟨(lt_add_one a).le,le_rfl⟩ heq⟩
    · have hxa : x = a := (div_eq_one_iff_eq ha.ne').mp hx1
      have heq : g y = g a := hxy.symm.trans (by rw [hxa]; exact hfa.trans hga.symm)
      exact Or.inl ⟨hxa,hgi hy ⟨le_rfl,(lt_add_one a).le⟩ heq⟩
  obtain ⟨d,⟨hd,hleft,hright⟩,hunique⟩ := existsUnique_twoInterval_circle_embedding ha (lt_add_one a)
    f g hf hg (hfa.trans hga.symm) (hf0.trans hgend.symm) hfi hgi hcross
  have hclose (t : unitInterval) : d ((a+(t : ℝ) : ℝ) : AddCircle (a+1)) =
      AffineMap.lineMap (-1 : ℂ) 1 (t : ℝ) := by
    have h := hright (a+(t : ℝ)) ⟨by linarith only [t.property.1],by linarith only [t.property.2]⟩
    change d ((a+(t : ℝ) : ℝ) : AddCircle (a+1)) = AffineMap.lineMap (-1 : ℂ) 1 (a+(t : ℝ)-a) at h
    rwa [add_sub_cancel_left] at h
  have hfrange : f '' Set.Icc 0 a = Set.range (fun t : unitInterval => upperReferenceArc (t : ℝ)) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x/a,⟨div_nonneg hx.1 ha.le,(div_le_one ha).mpr hx.2⟩⟩,rfl⟩
    · rintro ⟨t,rfl⟩
      refine ⟨a*(t : ℝ),⟨mul_nonneg ha.le t.property.1,?_⟩,?_⟩
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 ha.le
      · change upperReferenceArc (a*(t : ℝ)/a) = _
        rw [mul_div_cancel_left₀ _ ha.ne']
  have hgrange : g '' Set.Icc a (a+1) = segment ℝ (-1 : ℂ) 1 := by
    rw [segment_eq_image_lineMap]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x-a,⟨sub_nonneg.mpr hx.1,by linarith only [hx.2]⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨a+t,⟨by linarith only [ht.1],by linarith only [ht.2]⟩,?_⟩
      change AffineMap.lineMap (-1 : ℂ) 1 (a+t-a) = _
      rw [add_sub_cancel_left]
  have hdrange : Set.range d = frontier upperReferenceTriangle := by
    rw [range_twoInterval_circle_values ha (lt_add_one a) f g d hleft hright,hfrange,hgrange,
      frontier_upperReferenceTriangle_eq_arc_union_segment]
  refine ⟨d,⟨hd,hleft,hclose,hdrange⟩,?_⟩
  intro e he
  apply hunique e
  refine ⟨he.1,he.2.1,?_⟩
  intro x hx
  have ht : x-a ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.1,by linarith only [hx.2]⟩
  have h := he.2.2.1 ⟨x-a,ht⟩
  change e ((a+(x-a) : ℝ) : AddCircle (a+1)) = g x at h
  rwa [add_sub_cancel] at h

end LinePackings
