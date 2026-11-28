module

public import LinePackings.Geometry.Topology.ClockedDiskGluing
public import LinePackings.Geometry.Topology.ReferenceDiamondClocks

/-! # A parent disk chart with its entire original boundary clock

The reference diamond clock uses the actual two arc lengths. Translating
that clock before the convex boundary correction retains the original
cut origin and gives the supplied parent boundary at every circle point.
-/

public section

namespace LinePackings

theorem exists_clocked_disk_chart_of_split (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (C₁ C₂ : Set ℂ) (c : AddCircle (a+b) → ℂ) (v : AddCircle (a+b))
    (c₁ : AddCircle (a+1) → ℂ) (c₂ : AddCircle (b+1) → ℂ)
    (E₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₁) (E₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₂)
    (hE₁ : ∀ x, (E₁ (standardDiskBoundaryPoint (a+1) (ne_of_gt (ha.trans (lt_add_one a))) x)).val = c₁ x)
    (hE₂ : ∀ x, (E₂ (standardDiskBoundaryPoint (b+1) (ne_of_gt (hb.trans (lt_add_one b))) x)).val = c₂ x)
    (hinter : C₁ ∩ C₂ = Set.range (fun t : unitInterval => c₁ ((a+(t : ℝ) : ℝ) : AddCircle (a+1))))
    (hreverse : ∀ t : unitInterval, c₁ ((a+(t : ℝ) : ℝ) : AddCircle (a+1)) =
      c₂ ((b+(unitInterval.symm t : ℝ) : ℝ) : AddCircle (b+1)))
    (hleft : ∀ x ∈ Set.Icc 0 a, c₁ (x : AddCircle (a+1)) = c ((x : AddCircle (a+b))+v))
    (hright : ∀ x ∈ Set.Icc 0 b, c₂ (x : AddCircle (b+1)) = c (((x+a : ℝ) : AddCircle (a+b))+v)) :
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ ↥(C₁ ∪ C₂),
      ∀ x, (E (standardDiskBoundaryPoint (a+b) (ne_of_gt (add_pos ha hb)) x)).val = c x := by
  obtain ⟨F,hFleft,hFright⟩ := exists_clocked_disk_gluing a b ha hb C₁ C₂ c₁ c₂ E₁ E₂ hE₁ hE₂ hinter hreverse
  obtain ⟨d,⟨hd,hdleft,hdright,hdrange⟩,_⟩ := existsUnique_referenceDiamond_clock a b ha hb
  let : Fact (0 < a+b) := ⟨add_pos ha hb⟩
  have hdiagram (r : AddCircle (a+b)) (z : referenceDiamond) (hz : z.val = d r) :
      (F z).val = c (r+v) := by
    let x := AddCircle.equivIco (a+b) 0 r
    have hx0 : 0 ≤ x.val := x.property.1
    have hxab : x.val ≤ a+b := by simpa only [zero_add] using x.property.2.le
    have hxr : (x.val : AddCircle (a+b)) = r := AddCircle.coe_equivIco
    by_cases hxa : x.val ≤ a
    · let u : unitInterval := ⟨x.val/a,⟨div_nonneg hx0 ha.le,(div_le_one ha).mpr hxa⟩⟩
      have hu : a*(u : ℝ) = x.val := by
        change a*(x.val/a) = x.val
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ ha.ne']
      have hpoint : z.val = upperReferenceArc (u : ℝ) :=
        hz.trans ((congrArg d hxr).symm.trans (hdleft x.val ⟨hx0,hxa⟩))
      have h := hFleft u z hpoint
      rw [hu,hleft x.val ⟨hx0,hxa⟩,hxr] at h
      exact h
    · have hxamin : 0 ≤ x.val-a := sub_nonneg.mpr (lt_of_not_ge hxa).le
      have hxb : x.val-a ≤ b := by linarith only [hxab]
      let u : unitInterval := ⟨(x.val-a)/b,⟨div_nonneg hxamin hb.le,(div_le_one hb).mpr hxb⟩⟩
      have hu : b*(u : ℝ) = x.val-a := by
        change b*((x.val-a)/b) = x.val-a
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
      have hpoint : z.val = -upperReferenceArc (u : ℝ) :=
        hz.trans ((congrArg d hxr).symm.trans (hdright x.val ⟨(lt_of_not_ge hxa).le,hxab⟩))
      have h := hFright u z hpoint
      rw [hu,hright (x.val-a) ⟨hxamin,hxb⟩,sub_add_cancel,hxr] at h
      exact h
  let τ : AddCircle (a+b) ≃ₜ AddCircle (a+b) := Homeomorph.addRight (-v)
  let d' : AddCircle (a+b) → ℂ := d ∘ τ
  have hd' : Topology.IsClosedEmbedding d' := hd.comp τ.isClosedEmbedding
  have hdrange' : Set.range d' = frontier referenceDiamond := by
    change Set.range (d ∘ τ) = _
    rw [Set.range_comp,Set.range_eq_univ.mpr τ.surjective,Set.image_univ,hdrange]
  obtain ⟨H,_,_,hH,_⟩ := exists_convex_clocked_disk_charts referenceDiamond
    isCompact_referenceDiamond convex_referenceDiamond referenceDiamond_interior_nonempty
    (a+b) (ne_of_gt (add_pos ha hb)) d' hd' hdrange'
  refine ⟨H.trans F,?_⟩
  intro r
  have hpoint : (H (standardDiskBoundaryPoint (a+b) (ne_of_gt (add_pos ha hb)) r)).val = d (r-v) := by
    have h := hH r
    change (H (standardDiskBoundaryPoint (a+b) (ne_of_gt (add_pos ha hb)) r)).val = d (r+ -v) at h
    simpa only [sub_eq_add_neg] using h
  have h := hdiagram (r-v) _ hpoint
  simpa only [Homeomorph.trans_apply,sub_add_cancel] using h

end LinePackings
