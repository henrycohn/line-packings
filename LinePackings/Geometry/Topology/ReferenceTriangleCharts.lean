module

public import LinePackings.Geometry.Topology.ReferenceTriangleClocks
public import LinePackings.Geometry.Convex.ConvexClockedDiskCharts

/-! # Actual disk charts on both independently parametrized reference halves

Both charts are constructed from the complete reference boundary circles.
Their arbitrary positive outer lengths and literal opposite closing segments
remain visible at every parameter.
-/

public section

namespace LinePackings

theorem exists_reference_triangle_clocked_charts (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ d₁ : AddCircle (a+1) → ℂ, ∃ d₂ : AddCircle (b+1) → ℂ,
      Topology.IsClosedEmbedding d₁ ∧ Topology.IsClosedEmbedding d₂ ∧
      (∀ x ∈ Set.Icc 0 a, d₁ (x : AddCircle (a+1)) = upperReferenceArc (x/a)) ∧
      (∀ x ∈ Set.Icc 0 b, d₂ (x : AddCircle (b+1)) = -upperReferenceArc (x/b)) ∧
      (∀ t : unitInterval, d₁ ((a+(t : ℝ) : ℝ) : AddCircle (a+1)) =
        AffineMap.lineMap (-1 : ℂ) 1 (t : ℝ)) ∧
      (∀ t : unitInterval, d₂ ((b+(t : ℝ) : ℝ) : AddCircle (b+1)) =
        -AffineMap.lineMap (-1 : ℂ) 1 (t : ℝ)) ∧
      Set.range d₁ = frontier upperReferenceTriangle ∧
      Set.range d₂ = frontier lowerReferenceTriangle ∧
    ∃ H₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ upperReferenceTriangle,
    ∃ H₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ lowerReferenceTriangle,
      (∀ x, (H₁ (standardDiskBoundaryPoint (a+1) (ne_of_gt (ha.trans (lt_add_one a))) x)).val = d₁ x) ∧
      ∀ x, (H₂ (standardDiskBoundaryPoint (b+1) (ne_of_gt (hb.trans (lt_add_one b))) x)).val = d₂ x := by
  obtain ⟨d₁,⟨hd₁,hleft₁,hclose₁,hrange₁⟩,_⟩ := existsUnique_upperReferenceTriangle_clock a ha
  obtain ⟨d,⟨hd,hleft,hclose,hrange⟩,_⟩ := existsUnique_upperReferenceTriangle_clock b hb
  let d₂ : AddCircle (b+1) → ℂ := fun x => -d x
  have hd₂ : Topology.IsClosedEmbedding d₂ := (Homeomorph.neg ℂ).isClosedEmbedding.comp hd
  have hrange₂ : Set.range d₂ = frontier lowerReferenceTriangle := by
    have hneg : (Homeomorph.neg ℂ) '' upperReferenceTriangle = lowerReferenceTriangle :=
      lowerReferenceTriangle_eq_neg_image.symm
    change Set.range ((Homeomorph.neg ℂ) ∘ d) = _
    rw [Set.range_comp,hrange,(Homeomorph.neg ℂ).image_frontier,hneg]
  obtain ⟨H₁,_,_,hH₁,_⟩ := exists_convex_clocked_disk_charts upperReferenceTriangle
    isCompact_upperReferenceTriangle convex_upperReferenceTriangle upperReferenceTriangle_interior_nonempty
    (a+1) (ne_of_gt (ha.trans (lt_add_one a))) d₁ hd₁ hrange₁
  obtain ⟨H₂,_,_,hH₂,_⟩ := exists_convex_clocked_disk_charts lowerReferenceTriangle
    isCompact_lowerReferenceTriangle convex_lowerReferenceTriangle lowerReferenceTriangle_interior_nonempty
    (b+1) (ne_of_gt (hb.trans (lt_add_one b))) d₂ hd₂ hrange₂
  refine ⟨d₁,d₂,hd₁,hd₂,hleft₁,?_,hclose₁,?_,hrange₁,hrange₂,H₁,H₂,hH₁,hH₂⟩
  · intro x hx
    exact congrArg Neg.neg (hleft x hx)
  · intro t
    exact congrArg Neg.neg (hclose t)

end LinePackings
