module

public import LinePackings.Geometry.Topology.ReferenceDiamond
public import LinePackings.Geometry.Topology.ReferenceTriangleCharts
public import LinePackings.Geometry.CompactCoverHomeomorph

/-! # Gluing two actual clocked disks along their whole opposite closing arcs

The independent diamond supplies two genuine reference triangles. Their
constructed boundary-compatible charts transport the supplied disks onto the
whole reference pieces. The exact common trace and opposite parameters prove
both agreement and all cross-fibers, so compact-cover gluing is a homeomorphism.
-/

public section

namespace LinePackings

theorem exists_clocked_disk_gluing (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (C₁ C₂ : Set ℂ) (c₁ : AddCircle (a+1) → ℂ) (c₂ : AddCircle (b+1) → ℂ)
    (E₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₁) (E₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₂)
    (hE₁ : ∀ x, (E₁ (standardDiskBoundaryPoint (a+1) (ne_of_gt (ha.trans (lt_add_one a))) x)).val = c₁ x)
    (hE₂ : ∀ x, (E₂ (standardDiskBoundaryPoint (b+1) (ne_of_gt (hb.trans (lt_add_one b))) x)).val = c₂ x)
    (hinter : C₁ ∩ C₂ = Set.range (fun t : unitInterval =>
      c₁ ((a+(t : ℝ) : ℝ) : AddCircle (a+1))))
    (hreverse : ∀ t : unitInterval, c₁ ((a+(t : ℝ) : ℝ) : AddCircle (a+1)) =
      c₂ ((b+(unitInterval.symm t : ℝ) : ℝ) : AddCircle (b+1))) :
    ∃ F : referenceDiamond ≃ₜ ↥(C₁ ∪ C₂),
      (∀ (t : unitInterval) (z : referenceDiamond), z.val = upperReferenceArc (t : ℝ) →
        (F z).val = c₁ ((a*(t : ℝ) : ℝ) : AddCircle (a+1))) ∧
      ∀ (t : unitInterval) (z : referenceDiamond), z.val = -upperReferenceArc (t : ℝ) →
        (F z).val = c₂ ((b*(t : ℝ) : ℝ) : AddCircle (b+1)) := by
  obtain ⟨d₁,d₂,_,_,hleft₁,hleft₂,hclose₁,hclose₂,_,_,H₁,H₂,hH₁,hH₂⟩ :=
    exists_reference_triangle_clocked_charts a b ha hb
  let J₁ : upperReferenceTriangle ≃ₜ C₁ := H₁.symm.trans E₁
  let J₂ : lowerReferenceTriangle ≃ₜ C₂ := H₂.symm.trans E₂
  have hchord (u : unitInterval) :
      -AffineMap.lineMap (-1 : ℂ) 1 (unitInterval.symm u : ℝ) =
        AffineMap.lineMap (-1 : ℂ) 1 (u : ℝ) := by
    rw [neg_reference_chord,unitInterval.coe_symm_eq,sub_sub_cancel]
  have hJ₁ (x : upperReferenceTriangle) (u : unitInterval)
      (hx : x.val = AffineMap.lineMap (-1 : ℂ) 1 (u : ℝ)) :
      (J₁ x).val = c₁ ((a+(u : ℝ) : ℝ) : AddCircle (a+1)) := by
    have hh : H₁ (standardDiskBoundaryPoint (a+1) (ne_of_gt (ha.trans (lt_add_one a)))
        ((a+(u : ℝ) : ℝ) : AddCircle (a+1))) = x := by
      apply Subtype.ext
      exact (hH₁ _).trans ((hclose₁ u).trans hx.symm)
    change (E₁ (H₁.symm x)).val = _
    rw [← hh,H₁.symm_apply_apply]
    exact hE₁ _
  have hJ₂ (x : lowerReferenceTriangle) (u : unitInterval)
      (hx : x.val = AffineMap.lineMap (-1 : ℂ) 1 (u : ℝ)) :
      (J₂ x).val = c₂ ((b+(unitInterval.symm u : ℝ) : ℝ) : AddCircle (b+1)) := by
    have hh : H₂ (standardDiskBoundaryPoint (b+1) (ne_of_gt (hb.trans (lt_add_one b)))
        ((b+(unitInterval.symm u : ℝ) : ℝ) : AddCircle (b+1))) = x := by
      apply Subtype.ext
      exact (hH₂ _).trans ((hclose₂ (unitInterval.symm u)).trans ((hchord u).trans hx.symm))
    change (E₂ (H₂.symm x)).val = _
    rw [← hh,H₂.symm_apply_apply]
    exact hE₂ _
  have hJ₂fiber (x : lowerReferenceTriangle) (u : unitInterval)
      (hx : (J₂ x).val = c₁ ((a+(u : ℝ) : ℝ) : AddCircle (a+1))) :
      x.val = AffineMap.lineMap (-1 : ℂ) 1 (u : ℝ) := by
    have heq : E₂ (H₂.symm x) = E₂
        (standardDiskBoundaryPoint (b+1) (ne_of_gt (hb.trans (lt_add_one b)))
          ((b+(unitInterval.symm u : ℝ) : ℝ) : AddCircle (b+1))) := by
      apply Subtype.ext
      exact hx.trans ((hreverse u).trans (hE₂ _).symm)
    have hh := congrArg H₂ (E₂.injective heq)
    rw [H₂.apply_symm_apply] at hh
    exact (congrArg Subtype.val hh).trans ((hH₂ _).trans
      ((hclose₂ (unitInterval.symm u)).trans (hchord u)))
  let X := referenceDiamond
  let s : Set X := {z | z.val ∈ upperReferenceTriangle}
  let t : Set X := {z | z.val ∈ lowerReferenceTriangle}
  let : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_referenceDiamond
  have hs : IsCompact s := (isClosed_upperReferenceTriangle.preimage continuous_subtype_val).isCompact
  have ht : IsCompact t := (isCompact_lowerReferenceTriangle.isClosed.preimage continuous_subtype_val).isCompact
  have hcover : s ∪ t = Set.univ := by
    ext z
    constructor
    · intro _; exact Set.mem_univ z
    · intro _
      exact (Set.ext_iff.mp reference_triangles_union z.val).mpr z.property
  have hinc : Topology.IsEmbedding (Subtype.val : X → ℂ) := .subtypeVal
  let A₁ : s ≃ₜ upperReferenceTriangle := hinc.homeomorphOfSubsetRange
    (fun z hz => ⟨⟨z,by
      change z ∈ referenceDiamond
      rw [← reference_triangles_union]
      exact Or.inl hz⟩,rfl⟩)
  let A₂ : t ≃ₜ lowerReferenceTriangle := hinc.homeomorphOfSubsetRange
    (fun z hz => ⟨⟨z,by
      change z ∈ referenceDiamond
      rw [← reference_triangles_union]
      exact Or.inr hz⟩,rfl⟩)
  let f (x : s) : ↥(C₁ ∪ C₂) := ⟨(J₁ (A₁ x)).val,Or.inl (J₁ (A₁ x)).property⟩
  let g (y : t) : ↥(C₁ ∪ C₂) := ⟨(J₂ (A₂ y)).val,Or.inr (J₂ (A₂ y)).property⟩
  have hmatch (x : s) (y : t) (hxy : x.val = y.val) : f x = g y := by
    have hcommon : x.val.val ∈ segment ℝ (-1 : ℂ) 1 := by
      rw [← reference_triangles_inter_eq_segment]
      exact ⟨x.property,(congrArg Subtype.val hxy).symm ▸ y.property⟩
    rw [← range_lineMap_unitInterval] at hcommon
    obtain ⟨u,hu⟩ := hcommon
    have hx : (A₁ x).val = AffineMap.lineMap (-1 : ℂ) 1 (u : ℝ) := hu.symm
    have hy : (A₂ y).val = AffineMap.lineMap (-1 : ℂ) 1 (u : ℝ) :=
      (congrArg Subtype.val hxy).symm.trans hu.symm
    apply Subtype.ext
    exact (hJ₁ _ _ hx).trans ((hreverse u).trans (hJ₂ _ _ hy).symm)
  have hcross (y : t) : g y ∈ Set.range f ↔ y.val ∈ s := by
    constructor
    · rintro ⟨x,hxy⟩
      have hcommon : (J₂ (A₂ y)).val ∈ C₁ ∩ C₂ :=
        ⟨(congrArg Subtype.val hxy) ▸ (J₁ (A₁ x)).property,(J₂ (A₂ y)).property⟩
      rw [hinter] at hcommon
      obtain ⟨u,hu⟩ := hcommon
      have hy := hJ₂fiber (A₂ y) u hu.symm
      change y.val.val ∈ upperReferenceTriangle
      change y.val.val = AffineMap.lineMap (-1 : ℂ) 1 (u : ℝ) at hy
      exact hy.symm ▸ (reference_chord_mem_triangles u).1
    · intro hy
      exact ⟨⟨y.val,hy⟩,hmatch ⟨y.val,hy⟩ y rfl⟩
  have hfrange : Set.range f = {z : ↥(C₁ ∪ C₂) | z.val ∈ C₁} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact (J₁ (A₁ x)).property
    · intro hz
      refine ⟨A₁.symm (J₁.symm ⟨z.val,hz⟩),?_⟩
      apply Subtype.ext
      change (J₁ (A₁ (A₁.symm (J₁.symm ⟨z.val,hz⟩)))).val = z.val
      rw [A₁.apply_symm_apply,J₁.apply_symm_apply]
  have hgrange : Set.range g = {z : ↥(C₁ ∪ C₂) | z.val ∈ C₂} := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩; exact (J₂ (A₂ y)).property
    · intro hz
      refine ⟨A₂.symm (J₂.symm ⟨z.val,hz⟩),?_⟩
      apply Subtype.ext
      change (J₂ (A₂ (A₂.symm (J₂.symm ⟨z.val,hz⟩)))).val = z.val
      rw [A₂.apply_symm_apply,J₂.apply_symm_apply]
  have hrange : Set.range f ∪ Set.range g = Set.univ := by
    rw [hfrange,hgrange]
    ext z
    exact ⟨fun _ => Set.mem_univ z,fun _ => z.property⟩
  have hfi : Function.Injective f := by
    intro x y hxy
    exact A₁.injective (J₁.injective (Subtype.ext
      (congrArg (fun z : ↥(C₁ ∪ C₂) => z.val) hxy)))
  have hgi : Function.Injective g := by
    intro x y hxy
    exact A₂.injective (J₂.injective (Subtype.ext
      (congrArg (fun z : ↥(C₁ ∪ C₂) => z.val) hxy)))
  obtain ⟨F,hFs,hFt⟩ := exists_homeomorph_compactCover s t hs ht hcover f g
    ((continuous_subtype_val.comp (J₁.continuous.comp A₁.continuous)).subtype_mk _)
    ((continuous_subtype_val.comp (J₂.continuous.comp A₂.continuous)).subtype_mk _)
    hfi hgi hmatch hcross hrange
  refine ⟨F,?_,?_⟩
  · intro u z hz
    have huz : z.val ∈ upperReferenceTriangle := by
      rw [hz]
      exact frontier_subset_closure.trans isClosed_upperReferenceTriangle.closure_subset
        (frontier_upperReferenceTriangle_eq_arc_union_segment.symm ▸ Or.inl (Set.mem_range_self u))
    rw [hFs ⟨z,huz⟩]
    have hh : H₁ (standardDiskBoundaryPoint (a+1) (ne_of_gt (ha.trans (lt_add_one a)))
        ((a*(u : ℝ) : ℝ) : AddCircle (a+1))) = A₁ ⟨z,huz⟩ := by
      apply Subtype.ext
      rw [hH₁,hleft₁ _ ⟨mul_nonneg ha.le u.property.1,
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 ha.le⟩,
        mul_div_cancel_left₀ _ ha.ne']
      exact hz.symm
    change (E₁ (H₁.symm (A₁ ⟨z,huz⟩))).val = _
    rw [← hh,H₁.symm_apply_apply]
    exact hE₁ _
  · intro u z hz
    have huz : z.val ∈ lowerReferenceTriangle := by
      rw [hz,lowerReferenceTriangle_eq_neg_image]
      refine ⟨upperReferenceArc (u : ℝ),?_,rfl⟩
      exact frontier_subset_closure.trans isClosed_upperReferenceTriangle.closure_subset
        (frontier_upperReferenceTriangle_eq_arc_union_segment.symm ▸ Or.inl (Set.mem_range_self u))
    rw [hFt ⟨z,huz⟩]
    have hh : H₂ (standardDiskBoundaryPoint (b+1) (ne_of_gt (hb.trans (lt_add_one b)))
        ((b*(u : ℝ) : ℝ) : AddCircle (b+1))) = A₂ ⟨z,huz⟩ := by
      apply Subtype.ext
      rw [hH₂,hleft₂ _ ⟨mul_nonneg hb.le u.property.1,
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 hb.le⟩,
        mul_div_cancel_left₀ _ hb.ne']
      exact hz.symm
    change (E₂ (H₂.symm (A₂ ⟨z,huz⟩))).val = _
    rw [← hh,H₂.symm_apply_apply]
    exact hE₂ _

end LinePackings
