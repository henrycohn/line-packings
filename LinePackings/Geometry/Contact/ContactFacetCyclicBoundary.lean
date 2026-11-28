module

public import LinePackings.Geometry.Circles.CircleHullCyclicVertices
public import LinePackings.Geometry.Contact.ContactFacetCircle
public import LinePackings.Geometry.Contact.ContactFacetSubfaces
public import LinePackings.Geometry.Convex.FacetRadialIntersections

/-! # Complete unoriented cyclic boundaries of actual initial facets

Every actual facet generator occurs exactly once. The closing chord is
included, and the whole intrinsic frontier is the union of these chords.
Each chord is exposed in the whole hull and has exactly one other facet.
Radial normalization gives the corresponding union of whole short arcs.
No outward orientation or sphere-relative frontier identification is asserted.
-/

public section

namespace LinePackings

theorem exists_contactCoreFacet_cyclic_boundary {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → Space 3,
      Function.Injective v ∧ Set.range v = contactCorePoints P ∩ F ∧
      (∀ i, v i ≠ v (finRotate n i) ∧
        IsExposed ℝ F (segment ℝ (v i) (v (finRotate n i))) ∧
        IsExposed ℝ (contactCoreHull P) (segment ℝ (v i) (v (finRotate n i))) ∧
        ∃! G : Set (Space 3), G ∈ contactCoreFacets P ∧ G ≠ F ∧
          segment ℝ (v i) (v (finRotate n i)) ⊆ G) ∧
      intrinsicFrontier ℝ F = ⋃ i, segment ℝ (v i) (v (finRotate n i)) ∧
      NormedSpace.normalize '' intrinsicFrontier ℝ F =
        ⋃ i, sphericalSegment (v i) (v (finRotate n i)) := by
  obtain ⟨φ,r,K,_,hK,hcard,hnorm,_,hgenerators,himage⟩ := exists_contactCoreFacet_circle_chart P hc hstar hF
  obtain ⟨n,hn,w,hwinj,hwrange,hwedge,hwfront⟩ := exists_circleHull_cyclic_vertices hK hcard hnorm
  let v : Fin n → Space 3 := fun i => φ (w i)
  have hvinj : Function.Injective v := φ.injective.comp hwinj
  have hvrange : Set.range v = contactCorePoints P ∩ F := by
    change Set.range (φ ∘ w) = contactCorePoints P ∩ F
    rw [Set.range_comp,hwrange,hgenerators]
  have hvmem (i : Fin n) : v i ∈ contactCorePoints P ∩ F := by
    rw [← hvrange]
    exact ⟨i,rfl⟩
  have hsegment (i : Fin n) : φ '' segment ℝ (w i) (w (finRotate n i)) =
      segment ℝ (v i) (v (finRotate n i)) := image_segment ℝ φ.toAffineMap _ _
  have hlocal (i : Fin n) : v i ≠ v (finRotate n i) ∧
      IsExposed ℝ F (segment ℝ (v i) (v (finRotate n i))) := by
    refine ⟨fun h => (hwedge i).1 (φ.injective h),?_⟩
    have he := isExposed_affineIsometry_image φ (hwedge i).2
    rwa [himage,hsegment] at he
  have hspan : affineSpan ℝ (convexHull ℝ K) = ⊤ := by
    rw [affineSpan_convexHull]
    exact affineSpan_circle_generators_eq_top hK hcard hnorm
  have hfront : intrinsicFrontier ℝ F = ⋃ i, segment ℝ (v i) (v (finRotate n i)) := by
    rw [← himage,φ.intrinsicFrontier_image,intrinsicFrontier_eq_frontier_of_affineSpan_eq_top hspan,
      hwfront,Set.image_iUnion]
    simp only [hsegment]
  refine ⟨n,hn,v,hvinj,hvrange,?_,hfront,?_⟩
  · intro i
    refine ⟨(hlocal i).1,(hlocal i).2,?_,?_⟩
    · exact isExposed_contactCoreFacet_subface P hc hstar hF (hlocal i).2
    · exact existsUnique_other_facet_of_exposed_chord P hc hstar hF
        (hvmem i).1 (hvmem (finRotate n i)).1 (hlocal i).1 (hlocal i).2
  · obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
    have hheight (i : Fin n) : f (v i) = 1 := by
      have h := (hvmem i).2
      rw [hface] at h
      exact h.2
    have harc (i : Fin n) : NormedSpace.normalize '' segment ℝ (v i) (v (finRotate n i)) =
        sphericalSegment (v i) (v (finRotate n i)) := by
      have hp := norm_eq_one_of_mem_contactCorePoints P (hvmem i).1
      have hq := norm_eq_one_of_mem_contactCorePoints P (hvmem (finRotate n i)).1
      exact normalize_segment_of_unit hp hq
        (inner_gt_neg_one_of_common_height hp hq f (hheight i) (hheight (finRotate n i)))
    rw [hfront,Set.image_iUnion]
    simp only [harc]

end LinePackings
