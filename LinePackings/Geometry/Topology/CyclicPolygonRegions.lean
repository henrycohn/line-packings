module

public import LinePackings.Geometry.Topology.CyclicPolygons
public import LinePackings.Geometry.GenericPolygonDirections
public import LinePackings.Geometry.Topology.PolygonParityBoundary

/-! # Actual opposite parity regions of the original marked curve

The generic direction is produced from all original vertices. Both regions
are then literal ray-count fibers in the original plane. Their common
frontier is the entire original curve; their closures meet exactly there
and cover the plane. The odd closure is compact. Connectivity and disk
charts are not assumptions or conclusions of this construction.
-/

public section

namespace LinePackings

private theorem opposite_region_closures {X : Type*} [TopologicalSpace X]
    {U V B : Set X} (ho : IsOpen U) (he : IsOpen V) (hd : Disjoint U V)
    (hu : U ∪ V = Bᶜ) (hfU : frontier U = B) (hfV : frontier V = B) :
    closure U = Vᶜ ∧ closure V = Uᶜ ∧
      closure U ∩ closure V = B ∧ closure U ∪ closure V = Set.univ ∧
      interior (closure U) = U ∧ interior (closure V) = V := by
  have hcU : closure U = U ∪ B := by rw [closure_eq_self_union_frontier,hfU]
  have hcV : closure V = V ∪ B := by rw [closure_eq_self_union_frontier,hfV]
  have hUB : Disjoint U B := by
    rw [← hfU]
    exact Set.disjoint_left.mpr (fun z hz hfront => (ho.frontier_eq ▸ hfront).2 hz)
  have hVB : Disjoint V B := by
    rw [← hfV]
    exact Set.disjoint_left.mpr (fun z hz hfront => (he.frontier_eq ▸ hfront).2 hz)
  have hcompU : closure U = Vᶜ := by
    rw [hcU]
    ext z
    constructor
    · rintro (hzU | hzB) hzV
      · exact Set.disjoint_left.mp hd hzU hzV
      · exact Set.disjoint_left.mp hVB hzV hzB
    · intro hzV
      by_cases hzB : z ∈ B
      · exact Or.inr hzB
      · have hm : z ∈ U ∪ V := by rw [hu]; exact hzB
        exact Or.inl (hm.resolve_right hzV)
  have hcompV : closure V = Uᶜ := by
    rw [hcV]
    ext z
    constructor
    · rintro (hzV | hzB) hzU
      · exact Set.disjoint_left.mp hd hzU hzV
      · exact Set.disjoint_left.mp hUB hzU hzB
    · intro hzU
      by_cases hzB : z ∈ B
      · exact Or.inr hzB
      · have hm : z ∈ U ∪ V := by rw [hu]; exact hzB
        exact Or.inl (hm.resolve_left hzU)
  refine ⟨hcompU,hcompV,?_,?_,?_,?_⟩
  · rw [hcompU,hcompV,← Set.compl_union,Set.union_comm V U,hu,compl_compl]
  · ext z
    constructor
    · intro _; exact Set.mem_univ z
    · intro _
      by_cases hzV : z ∈ V
      · right; exact subset_closure hzV
      · left; rw [hcompU]; exact hzV
  · rw [hcompU,interior_compl,hcompV,compl_compl]
  · rw [hcompV,interior_compl,hcompU,compl_compl]

theorem exists_cyclicPolygon_parity_regions {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) :
    ∃ α : ℂ, α ≠ 0 ∧ Function.Injective (fun i : Fin n => (α*cyclicPolygon c i).im) ∧
    ∃ U V : Set ℂ,
      U = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 1} ∧
      V = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 0} ∧
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
      U ∪ V = (Set.range c)ᶜ ∧ frontier U = Set.range c ∧ frontier V = Set.range c ∧
      IsCompact (closure U) ∧ closure U = Vᶜ ∧ closure V = Uᶜ ∧
      closure U ∩ closure V = Set.range c ∧ closure U ∪ closure V = Set.univ ∧
      interior (closure U) = U ∧ interior (closure V) = V ∧
      IsLocallyConstant (fun z : {z : ℂ // z ∉ Set.range c} =>
        polygonRayParity (fun i => α*cyclicPolygon c i) (α*z.val)) := by
  obtain ⟨α,hα,hgeneric⟩ := exists_complex_mul_im_injective (by omega : 2 ≤ n)
    (cyclicPolygon c) (cyclicPolygon_injective c hc)
  let h := Homeomorph.mulLeft₀ α hα
  let v : Fin n → ℂ := fun i => α*cyclicPolygon c i
  let B := ⋃ i, segment ℝ (v i) (v (finRotate n i))
  have hmap (i : Fin n) : h '' segment ℝ (cyclicPolygon c i) (cyclicPolygon c (finRotate n i)) =
      segment ℝ (v i) (v (finRotate n i)) :=
    image_segment ℝ (LinearMap.mulLeft ℝ α).toAffineMap _ _
  have hB : h '' Set.range c = B := by
    rw [← cyclicPolygon_boundary (by omega : 0 < n) c hseg]
    change h '' (⋃ i, (cyclicPolygon c).edgeSet ℝ i) = B
    simp_rw [cyclicPolygon_edgeSet]
    rw [Set.image_iUnion]
    exact Set.iUnion_congr hmap
  have hpre : h ⁻¹' B = Set.range c := by
    rw [← hB,Set.preimage_image_eq _ h.injective]
  have hsimple (i j : Fin n) (hij : i ≠ j) :
      Disjoint (openSegment ℝ (v i) (v (finRotate n i)))
        (segment ℝ (v j) (v (finRotate n j))) := by
    have hd := cyclicPolygon_openEdge_disjoint_edge (by omega : 2 ≤ n) c hc hseg i j hij
    rw [cyclicPolygon_edgeSet] at hd
    have hm := Set.disjoint_image_of_injective h.injective hd
    change Disjoint ((LinearMap.mulLeft ℝ α).toAffineMap ''
      openSegment ℝ (cyclicPolygon c i) (cyclicPolygon c (finRotate n i)))
      ((LinearMap.mulLeft ℝ α).toAffineMap ''
        segment ℝ (cyclicPolygon c j) (cyclicPolygon c (finRotate n j))) at hm
    rw [image_openSegment,image_segment] at hm
    exact hm
  let U := h ⁻¹' polygonOddRegion v
  let V := h ⁻¹' polygonEvenRegion v
  have ho : IsOpen U := (isOpen_polygonOddRegion hn v hgeneric).preimage h.continuous
  have he : IsOpen V := (isOpen_polygonEvenRegion hn v hgeneric).preimage h.continuous
  have hd : Disjoint U V := (polygonOddRegion_disjoint_even v).preimage h
  have hu : U ∪ V = (Set.range c)ᶜ := by
    change h ⁻¹' polygonOddRegion v ∪ h ⁻¹' polygonEvenRegion v = _
    rw [← Set.preimage_union,polygonOddRegion_union_even,Set.preimage_compl,hpre]
  obtain ⟨hfO,hfE⟩ := polygon_parity_frontiers hn v hgeneric hsimple
  change frontier (polygonOddRegion v) = B at hfO
  change frontier (polygonEvenRegion v) = B at hfE
  have hfU : frontier U = Set.range c := by
    change frontier (h ⁻¹' polygonOddRegion v) = _
    rw [← h.preimage_frontier,hfO,hpre]
  have hfV : frontier V = Set.range c := by
    change frontier (h ⁻¹' polygonEvenRegion v) = _
    rw [← h.preimage_frontier,hfE,hpre]
  have hnonempty : (Set.range c).Nonempty :=
    ⟨c 0,Set.mem_range_self 0⟩
  have hU : U.Nonempty := by
    by_contra hnot
    have hz := Set.not_nonempty_iff_eq_empty.mp hnot
    rw [hz,frontier_empty] at hfU
    exact hnonempty.ne_empty hfU.symm
  have hV : V.Nonempty := by
    by_contra hnot
    have hz := Set.not_nonempty_iff_eq_empty.mp hnot
    rw [hz,frontier_empty] at hfV
    exact hnonempty.ne_empty hfV.symm
  have hcompact : IsCompact (closure U) := by
    change IsCompact (closure (h ⁻¹' polygonOddRegion v))
    rw [← h.preimage_closure]
    have himg (S : Set ℂ) : h ⁻¹' S = h.symm '' S := by
      rw [h.symm.image_eq_preimage_symm,Homeomorph.symm_symm]
    rw [himg]
    exact (isBounded_polygonOddRegion v).isCompact_closure.image h.symm.continuous
  obtain ⟨hcompU,hcompV,hinter,hunion,hintU,hintV⟩ :=
    opposite_region_closures ho he hd hu hfU hfV
  have hnot (z : ℂ) : h z ∉ B ↔ z ∉ Set.range c := by
    change z ∉ h ⁻¹' B ↔ z ∉ Set.range c
    rw [hpre]
  have hformU : U = {z | z ∉ Set.range c ∧ polygonRayParity v (α*z) = 1} := by
    ext z
    change (h z ∉ B ∧ polygonRayParity v (α*z) = 1) ↔ _
    rw [hnot]
    rfl
  have hformV : V = {z | z ∉ Set.range c ∧ polygonRayParity v (α*z) = 0} := by
    ext z
    change (h z ∉ B ∧ polygonRayParity v (α*z) = 0) ↔ _
    rw [hnot]
    rfl
  refine ⟨α,hα,hgeneric,U,V,hformU,hformV,ho,he,hU,hV,hd,hu,hfU,hfV,
    hcompact,hcompU,hcompV,hinter,hunion,hintU,hintV,?_⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  have hzB : h z.val ∉ B := (hnot z.val).mpr z.property
  have hh := polygonRayParity_eventually_eq hn v hgeneric hzB
  exact (h.continuous.comp continuous_subtype_val).continuousAt.eventually hh

end LinePackings
