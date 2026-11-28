module

public import LinePackings.Geometry.Topology.CyclicPolygons
public import LinePackings.Geometry.Convex.AffineCornerCoordinates
public import LinePackings.Geometry.StandardTriangleTopology
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases

/-! # The actual three-edge marked curve is the whole frontier of its triangle

Simplicity excludes all collinear betweenness alternatives. The whole-plane
corner chart then identifies all three original vertices, all complete
closed edges, the entire convex hull and its ambient frontier.
-/

public section

namespace LinePackings

theorem triangle_cyclicPolygon_convex_hull
    (c : AddCircle (3 : ℝ) → ℂ) (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate 3 i) 0))) :
    IsCompact (convexHull ℝ (Set.range (cyclicPolygon c))) ∧
      Convex ℝ (convexHull ℝ (Set.range (cyclicPolygon c))) ∧
      (interior (convexHull ℝ (Set.range (cyclicPolygon c)))).Nonempty ∧
      frontier (convexHull ℝ (Set.range (cyclicPolygon c))) = Set.range c := by
  let v := cyclicPolygon c
  let K := convexHull ℝ (Set.range v)
  have hrot₀ : finRotate 3 (0 : Fin 3) = 1 := by decide
  have hrot₁ : finRotate 3 (1 : Fin 3) = 2 := by decide
  have hrot₂ : finRotate 3 (2 : Fin 3) = 0 := by decide
  have hvertex (i j : Fin 3) : v j ∈ segment ℝ (v i) (v (finRotate 3 i)) ↔
      j = i ∨ j = finRotate 3 i := by
    have h := cyclicPolygon_vertex_mem_edge_iff c hc hseg i j
    rw [cyclicPolygon_edgeSet] at h
    exact h
  have ha : AffineIndependent ℝ ![v 2,v 0,v 1] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
    · have hm := (hvertex 1 0).mp (by rw [hrot₁,segment_symm]; exact h.mem_segment)
      rw [hrot₁] at hm
      exact (by decide : ¬ ((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2)) hm
    · have hm := (hvertex 2 1).mp (by rw [hrot₂,segment_symm]; exact h.mem_segment)
      rw [hrot₂] at hm
      exact (by decide : ¬ ((1 : Fin 3) = 2 ∨ (1 : Fin 3) = 0)) hm
    · have hm := (hvertex 0 2).mp (by rw [hrot₀,segment_symm]; exact h.mem_segment)
      rw [hrot₀] at hm
      exact (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)) hm
  obtain ⟨A,hA₀,hA₂,hA₁⟩ := exists_affine_corner_coordinates (v 2) (v 0) (v 1) ha
  have hvrange : Set.range v = {v 2,v 0,v 1} := by
    ext z
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have hKimage : A '' K = {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} := by
    change A.toAffineMap '' convexHull ℝ (Set.range v) = _
    rw [hvrange,A.toAffineMap.image_convexHull]
    simp only [Set.image_insert_eq,Set.image_singleton]
    change convexHull ℝ {A (v 2),A (v 0),A (v 1)} = _
    rw [hA₂,hA₀,hA₁,← corner_triangle_eq_convexHull]
  have hboundary : Set.range c = ⋃ j, segment ℝ (v j) (v (finRotate 3 j)) := by
    rw [← cyclicPolygon_boundary (by decide : 0 < 3) c hseg]
    change (⋃ j, (cyclicPolygon c).edgeSet ℝ j) = _
    simp_rw [cyclicPolygon_edgeSet]
    rfl
  have hAcurve : A '' Set.range c =
      (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) ∪ segment ℝ (1,0) (0,1) := by
    have hm : A '' Set.range c = ⋃ j, segment ℝ (A (v j)) (A (v (finRotate 3 j))) := by
      rw [hboundary,Set.image_iUnion]
      apply Set.iUnion_congr
      intro j
      exact image_segment ℝ A.toAffineMap _ _
    rw [hm]
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      fin_cases j
      · change z ∈ segment ℝ (A (v 0)) (A (v (finRotate 3 0))) at hj
        rw [hrot₀,hA₀,hA₁] at hj
        exact Or.inl (Or.inr hj)
      · change z ∈ segment ℝ (A (v 1)) (A (v (finRotate 3 1))) at hj
        rw [hrot₁,hA₁,hA₂,segment_symm] at hj
        exact Or.inr hj
      · change z ∈ segment ℝ (A (v 2)) (A (v (finRotate 3 2))) at hj
        rw [hrot₂,hA₂,hA₀,segment_symm] at hj
        exact Or.inl (Or.inl hj)
    · rintro ((hz | hz) | hz)
      · refine Set.mem_iUnion.mpr ⟨2,?_⟩
        rw [hrot₂,hA₂,hA₀,segment_symm]; exact hz
      · refine Set.mem_iUnion.mpr ⟨0,?_⟩
        rw [hrot₀,hA₀,hA₁]; exact hz
      · refine Set.mem_iUnion.mpr ⟨1,?_⟩
        rw [hrot₁,hA₁,hA₂,segment_symm]; exact hz
  let H : ℂ ≃ₜ ℝ × ℝ :=
    { A.toEquiv with
      continuous_toFun := (AffineMap.continuous_linear_iff (f := A.toAffineMap)).mp
        A.linear.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := by
        change Continuous (A.symm : ℝ × ℝ → ℂ)
        exact (AffineMap.continuous_linear_iff (f := A.symm.toAffineMap)).mp
          A.symm.linear.toLinearMap.continuous_of_finiteDimensional }
  have hKpre : H ⁻¹' {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} = K := by
    rw [show {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} = H '' K from hKimage.symm,
      Set.preimage_image_eq _ H.injective]
  have hΓpre : H ⁻¹' frontier {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} = Set.range c := by
    rw [frontier_corner_triangle,show
      (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) ∪ segment ℝ (1,0) (0,1) = H '' Set.range c
      from hAcurve.symm,Set.preimage_image_eq _ H.injective]
  have hKcompact : IsCompact K := (Set.finite_range v).isCompact_convexHull ℝ
  have hint : (interior K).Nonempty := by
    have himage : H '' interior K = interior {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} := by
      rw [H.image_interior]
      exact congrArg interior hKimage
    have hm : (H '' interior K).Nonempty := himage.symm ▸ corner_triangle_interior_nonempty
    obtain ⟨_,z,hz,_⟩ := hm
    exact ⟨z,hz⟩
  refine ⟨hKcompact,convex_convexHull ℝ (Set.range v),hint,?_⟩
  change frontier K = Set.range c
  rw [← hKpre,← H.preimage_frontier,hΓpre]

end LinePackings
