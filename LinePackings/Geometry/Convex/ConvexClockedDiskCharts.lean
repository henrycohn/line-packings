module

public import LinePackings.Geometry.Convex.ConvexBoundaryDiskCharts
public import LinePackings.Geometry.OnePointConvexCap

/-! # Both disks of a convex curve with the original boundary clock

The bounded chart is a homeomorphism onto the actual convex body. The second
chart fills its compactified exterior, fixes the same boundary point at every
clock parameter, and sends precisely the open disk to the open exterior.
-/

public section

namespace LinePackings

theorem exists_convex_clocked_disk_charts (C : Set ℂ) (hC : IsCompact C)
    (hconv : Convex ℝ C) (hne : (interior C).Nonempty)
    (p : ℝ) (hp : p ≠ 0) (c : AddCircle p → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hrange : Set.range c = frontier C) :
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ C,
      E '' {z | ‖z.val‖ < 1} = {z : C | z.val ∈ interior C} ∧
      E '' {z | ‖z.val‖ = 1} = {z : C | z.val ∈ frontier C} ∧
      (∀ t, (E (standardDiskBoundaryPoint p hp t)).val = c t) ∧
    ∃ G : Metric.closedBall (0 : ℂ) 1 → OnePoint ℂ,
      Topology.IsClosedEmbedding G ∧ Set.range G = ((↑) '' interior C)ᶜ ∧
      G '' {z | ‖z.val‖ < 1} = ((↑) '' C)ᶜ ∧
      G '' {z | ‖z.val‖ = 1} = (↑) '' frontier C ∧
      ∀ t, G (standardDiskBoundaryPoint p hp t) = (c t : OnePoint ℂ) := by
  obtain ⟨g,hg,hgrange,hgopen,hgsphere,hgboundary⟩ :=
    exists_convex_disk_chart_with_clock C hC hconv hne p hp c hc hrange
  let E : Metric.closedBall (0 : ℂ) 1 ≃ₜ C :=
    hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgrange)
  have hEvalue (z : Metric.closedBall (0 : ℂ) 1) : (E z).val = g z := rfl
  have hEimage (S : Set (Metric.closedBall (0 : ℂ) 1)) (T : Set ℂ)
      (hT : g '' S = T) : E '' S = {z : C | z.val ∈ T} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change (E x).val ∈ T
      rw [hEvalue,← hT]
      exact Set.mem_image_of_mem g hx
    · intro hz
      obtain ⟨x,hx,heq⟩ := (Set.mem_image _ _ _).mp (hT.symm ▸ hz)
      exact ⟨x,hx,Subtype.ext ((hEvalue x).trans heq)⟩
  have hEopen := hEimage _ _ hgopen
  have hEsphere := hEimage _ _ hgsphere
  obtain ⟨_,_,_,_,_,_,_,_,_,R,hR,_,hRrange,hRopen,hRfix⟩ :=
    exists_convex_onePoint_cap hC hconv hne
  let G : Metric.closedBall (0 : ℂ) 1 → OnePoint ℂ := R ∘ E
  have hGRange : Set.range G = Set.range R := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨E x,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨E.symm x,congrArg R (E.apply_symm_apply x)⟩
  have hRsphere : R '' {z : C | z.val ∈ frontier C} = (↑) '' frontier C := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,(hRfix x hx).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,frontier_subset_closure.trans hC.isClosed.closure_subset hx⟩,hx,hRfix _ hx⟩
  refine ⟨E,hEopen,hEsphere,?_,G,hR.comp E.isClosedEmbedding,
    hGRange.trans hRrange,?_,?_,?_⟩
  · intro t
    exact (hEvalue _).trans (hgboundary t)
  · change (R ∘ E) '' _ = _
    rw [Set.image_comp,hEopen,hRopen]
  · change (R ∘ E) '' _ = _
    rw [Set.image_comp,hEsphere,hRsphere]
  · intro t
    have heq : (E (standardDiskBoundaryPoint p hp t)).val = c t :=
      (hEvalue _).trans (hgboundary t)
    have hfront : (E (standardDiskBoundaryPoint p hp t)).val ∈ frontier C := by
      rw [heq,← hrange]
      exact Set.mem_range_self t
    exact (hRfix _ hfront).trans (congrArg ((↑) : ℂ → OnePoint ℂ) heq)

end LinePackings
