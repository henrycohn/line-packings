module

public import LinePackings.Geometry.Topology.CyclicPolygons
public import LinePackings.Geometry.Convex.AffineCornerCoordinates
public import LinePackings.Geometry.RadialCornerDiagonals
public import LinePackings.Geometry.Topology.CyclicPolygonDiagonals

/-! # The original diagonal with its radial or empty-triangle provenance

The same original integer marks give an extreme noncollinear corner and a
whole-plane affine chart. The normalized diagonal returns to the original
plane, with its full closed triangle containment and open boundary avoidance.
The generic projection, corner and chart are retained as joint witnesses.
-/

public section

namespace LinePackings

theorem exists_cyclicPolygon_corner_diagonal {n : ℕ} (hn : 4 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) :
    ∃ f : ℂ →ₗ[ℝ] ℝ, ∃ i : Fin n,
      Function.Injective (fun j => f (cyclicPolygon c j)) ∧
      (∀ j, j ≠ i → f (cyclicPolygon c i) < f (cyclicPolygon c j)) ∧
      AffineIndependent ℝ ![cyclicPolygon c ((finRotate n).symm i),
        cyclicPolygon c i,cyclicPolygon c (finRotate n i)] ∧
    ∃ A : ℂ ≃ᵃ[ℝ] ℝ × ℝ,
      A (cyclicPolygon c i) = (0,0) ∧
      A (cyclicPolygon c ((finRotate n).symm i)) = (1,0) ∧
      A (cyclicPolygon c (finRotate n i)) = (0,1) ∧
    ∃ j k : Fin n, j ≠ k ∧ finRotate n j ≠ k ∧ finRotate n k ≠ j ∧
      Disjoint (openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k))
        ((cyclicPolygon c).boundary ℝ) ∧
      segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) ⊆
        convexHull ℝ {cyclicPolygon c ((finRotate n).symm i),
          cyclicPolygon c i,cyclicPolygon c (finRotate n i)} ∧
      (∀ z ∈ openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k),
        0 < (A z).1 ∧ 0 < (A z).2) ∧
      Disjoint (openSegment ℝ (cyclicPolygon c j) (cyclicPolygon c k)) (Set.range c) ∧
      (j = i ∨ Disjoint {z : ℂ | 0 < (A z).1 ∧ 0 < (A z).2 ∧ (A z).1+(A z).2 < 1}
        (Set.range c)) := by
  let P := cyclicPolygon c
  have hvertex (r s : Fin n) (hs : P s ∈ segment ℝ (P r) (P (finRotate n r))) :
      s = r ∨ s = finRotate n r := by
    apply (cyclicPolygon_vertex_mem_edge_iff c hc hseg r s).mp
    rw [cyclicPolygon_edgeSet]
    exact hs
  have hopen (r s : Fin n) (hrs : r ≠ s) :
      Disjoint (openSegment ℝ (P r) (P (finRotate n r)))
        (segment ℝ (P s) (P (finRotate n s))) := by
    have h := cyclicPolygon_openEdge_disjoint_edge (by omega : 2 ≤ n) c hc hseg r s hrs
    rw [cyclicPolygon_edgeSet] at h
    exact h
  obtain ⟨f,i,hgeneric,hmin,hi⟩ := exists_extreme_cyclic_corner (by omega : 3 ≤ n)
    P (cyclicPolygon_injective c hc) hvertex
  obtain ⟨A,hAo,hAa,hAb⟩ := exists_affine_corner_coordinates
    (P ((finRotate n).symm i)) (P i) (P (finRotate n i)) hi
  let v (r : Fin n) := A (P r)
  have hvertexA (r s : Fin n) (hs : v s ∈ segment ℝ (v r) (v (finRotate n r))) :
      s = r ∨ s = finRotate n r := by
    apply hvertex r s
    apply mem_segment_iff_wbtw.mpr
    exact (A.injective.wbtw_map_iff (f := A.toAffineMap)).mp (mem_segment_iff_wbtw.mp hs)
  have hopenA (r s : Fin n) (hrs : r ≠ s) :
      Disjoint (openSegment ℝ (v r) (v (finRotate n r)))
        (segment ℝ (v s) (v (finRotate n s))) := by
    have h := Set.disjoint_image_of_injective A.injective (hopen r s hrs)
    change Disjoint (A.toAffineMap '' openSegment ℝ (P r) (P (finRotate n r)))
      (A.toAffineMap '' segment ℝ (P s) (P (finRotate n s))) at h
    rw [image_openSegment,image_segment] at h
    exact h
  obtain ⟨j,k,hjk,hnextjk,hnextkj,hdis,hsub,hpos,hkind⟩ :=
    exists_corner_diagonal_radial_or_empty hn v hvertexA hopenA i hAo hAa hAb
  have hHull : A '' convexHull ℝ {P ((finRotate n).symm i),P i,P (finRotate n i)} =
      convexHull ℝ {(1,0),(0,0),(0,1)} := by
    change A.toAffineMap '' convexHull ℝ {P ((finRotate n).symm i),P i,P (finRotate n i)} = _
    rw [A.toAffineMap.image_convexHull]
    simp only [Set.image_insert_eq,Set.image_singleton]
    change convexHull ℝ {A (P ((finRotate n).symm i)),A (P i),A (P (finRotate n i))} = _
    rw [hAa,hAo,hAb]
  have hmapOpen {z : ℂ} (hz : z ∈ openSegment ℝ (P j) (P k)) :
      A z ∈ openSegment ℝ (v j) (v k) :=
    image_openSegment ℝ A.toAffineMap (P j) (P k) ▸ Set.mem_image_of_mem A hz
  have hdisSource : Disjoint (openSegment ℝ (P j) (P k)) (P.boundary ℝ) := by
    apply Set.disjoint_left.mpr
    intro z hzD hzB
    change z ∈ ⋃ l, (cyclicPolygon c).edgeSet ℝ l at hzB
    obtain ⟨l,hzl⟩ := Set.mem_iUnion.mp hzB
    have hzSeg : z ∈ segment ℝ (P l) (P (finRotate n l)) :=
      cyclicPolygon_edgeSet c l ▸ hzl
    have hAz : A z ∈ segment ℝ (v l) (v (finRotate n l)) :=
      ((mem_segment_iff_wbtw.mp hzSeg).map A.toAffineMap).mem_segment
    exact Set.disjoint_left.mp hdis (hmapOpen hzD) (Set.mem_iUnion.mpr ⟨l,hAz⟩)
  refine ⟨f,i,hgeneric,hmin,hi,A,hAo,hAa,hAb,j,k,hjk,hnextjk,hnextkj,hdisSource,?_,?_,?_,?_⟩
  · intro z hz
    have hAz : A z ∈ segment ℝ (v j) (v k) :=
      ((mem_segment_iff_wbtw.mp hz).map A.toAffineMap).mem_segment
    have htri := hsub hAz
    rw [corner_triangle_eq_convexHull] at htri
    obtain ⟨x,hx,hxz⟩ := hHull.symm ▸ htri
    exact A.injective hxz ▸ hx
  · intro z hz
    exact hpos (A z) (hmapOpen hz)
  · rw [← cyclicPolygon_boundary (by omega : 0 < n) c hseg]
    exact hdisSource
  · rcases hkind with hradial | hempty
    · exact Or.inl hradial
    · right
      apply Set.disjoint_left.mpr
      intro z hzA hzC
      have hB : z ∈ (cyclicPolygon c).boundary ℝ :=
        cyclicPolygon_boundary (by omega : 0 < n) c hseg ▸ hzC
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hB
      rw [cyclicPolygon_edgeSet] at hl
      have hAz : A z ∈ segment ℝ (v l) (v (finRotate n l)) :=
        ((mem_segment_iff_wbtw.mp hl).map A.toAffineMap).mem_segment
      exact Set.disjoint_left.mp hempty hzA (Set.mem_iUnion.mpr ⟨l,hAz⟩)

end LinePackings
