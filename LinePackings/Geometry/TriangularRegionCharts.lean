module

public import LinePackings.Geometry.TriangleCurveHulls
public import LinePackings.Geometry.Convex.ConvexClockedDiskCharts
public import LinePackings.Geometry.ConnectedPolygonRegions
import Mathlib.Analysis.Convex.Topology

/-! # The actual bounded triangular component and both clocked disk charts

The component characterization already proved for the original marked curve
identifies its bounded region with the interior of its actual three-vertex
convex hull. Both disk charts are then constructed, with the complete original
boundary clock retained. No convexity or disk witness is a new geometric input.
-/

public section

namespace LinePackings

theorem triangle_region_eq_convex_hull
    (c : AddCircle (3 : ℝ) → ℂ) (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate 3 i) 0)))
    (U : Set ℂ)
    (hcomponent : ∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U)
    (hbounded : ∀ x, x ∉ Set.range c →
      (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) :
    interior (convexHull ℝ (Set.range (cyclicPolygon c))) = U ∧
      closure U = convexHull ℝ (Set.range (cyclicPolygon c)) := by
  let K := convexHull ℝ (Set.range (cyclicPolygon c))
  obtain ⟨hK,hconv,hne,hfront⟩ := triangle_cyclicPolygon_convex_hull c hc hseg
  have hcover : interior K ∪ Kᶜ = (Set.range c)ᶜ := by
    rw [← hfront,compl_frontier_eq_union_interior,hK.isClosed.isOpen_compl.interior_eq]
  have hdis : Disjoint (interior K) Kᶜ := by
    exact Set.disjoint_left.mpr (fun _ hx hnot => hnot (interior_subset hx))
  obtain ⟨x,hx⟩ := hne
  have hCx : connectedComponentIn (Set.range c)ᶜ x = interior K := by
    rw [← hcover]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint isOpen_interior
      hK.isClosed.isOpen_compl hdis hconv.interior.isPreconnected hx
  have hxnot : x ∉ Set.range c := by
    have hm : x ∈ interior K ∪ Kᶜ := Or.inl hx
    rw [hcover] at hm
    exact hm
  have hxU : x ∈ U := (hbounded x hxnot).mp
    (hCx.symm ▸ hK.isBounded.subset interior_subset)
  have hinter : interior K = U := hCx.symm.trans (hcomponent x hxU)
  refine ⟨hinter,?_⟩
  rw [← hinter,hconv.closure_interior_eq_closure_of_nonempty_interior ⟨x,hx⟩,
    hK.isClosed.closure_eq]

theorem exists_triangular_region_clocked_disk_charts
    (c : AddCircle (3 : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate 3 i) 0)))
    (U : Set ℂ)
    (hcomponent : ∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U)
    (hbounded : ∀ x, x ∉ Set.range c →
      (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) :
    interior (convexHull ℝ (Set.range (cyclicPolygon c))) = U ∧
    closure U = convexHull ℝ (Set.range (cyclicPolygon c)) ∧
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
      E '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
      E '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} ∧
      (∀ t, (E (standardDiskBoundaryPoint 3 (by norm_num) t)).val = c t) ∧
    ∃ G : Metric.closedBall (0 : ℂ) 1 → OnePoint ℂ,
      Topology.IsClosedEmbedding G ∧ Set.range G = ((↑) '' U)ᶜ ∧
      G '' {z | ‖z.val‖ < 1} = ((↑) '' closure U)ᶜ ∧
      G '' {z | ‖z.val‖ = 1} = (↑) '' Set.range c ∧
      ∀ t, G (standardDiskBoundaryPoint 3 (by norm_num) t) = (c t : OnePoint ℂ) := by
  obtain ⟨hK,hconv,hne,hfront⟩ := triangle_cyclicPolygon_convex_hull c hc.injective hseg
  obtain ⟨hinter,hclosure⟩ := triangle_region_eq_convex_hull c hc.injective hseg U hcomponent hbounded
  have hC : IsCompact (closure U) := hclosure.symm ▸ hK
  have hconvC : Convex ℝ (closure U) := hclosure.symm ▸ hconv
  have hintC : interior (closure U) = U := by rw [hclosure,hinter]
  have hneC : (interior (closure U)).Nonempty := by rw [hclosure]; exact hne
  have hfrontC : frontier (closure U) = Set.range c := by rw [hclosure,hfront]
  obtain ⟨E,hEopen,hEsphere,hEclock,G,hG,hGrange,hGopen,hGsphere,hGclock⟩ :=
    exists_convex_clocked_disk_charts (closure U) hC hconvC hneC 3 (by norm_num)
      c hc hfrontC.symm
  rw [hintC] at hEopen hGrange
  rw [hfrontC] at hEsphere hGsphere
  exact ⟨hinter,hclosure,E,hEopen,hEsphere,hEclock,G,hG,hGrange,hGopen,hGsphere,hGclock⟩

end LinePackings
