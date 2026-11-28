module

public import LinePackings.Geometry.Topology.MarkedSplitDiskCharts
public import LinePackings.Geometry.Topology.MarkedDiskInductionSplits
public import LinePackings.Geometry.TriangularRegionCharts

/-! # The actual bounded marked polygon has a clock-preserving disk chart

Strong induction uses the actual interior diagonal and exact filled split.
Both strictly smaller original marked curves receive recursively constructed
charts on their already selected bounded components. The whole closing chord
and all original clocks are retained by the diamond gluing theorem.
-/

public section

namespace LinePackings

theorem exists_marked_region_clocked_disk_chart {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    (U : Set ℂ)
    (hcomponent : ∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U)
    (hbounded : ∀ x, x ∉ Set.range c →
      (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) :
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
      ∀ x, (E (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x)).val = c x := by
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst n
      obtain ⟨_,_,E,_,_,hE,_⟩ :=
        exists_triangular_region_clocked_disk_charts c hc hseg U hcomponent hbounded
      exact ⟨E,hE⟩
    · obtain ⟨W,hW,hWcompact,hWoff,hWcomponent,m,q,hsum,hmlo,hmlt,hqlo,hqlt,v,c₁,c₂,
        hc₁,hc₂,hseg₁,hseg₂,hleft,hright,hreverse,U₁,U₂,hcomponent₁,hbounded₁,
        hcomponent₂,hbounded₂,hinter,hunion⟩ :=
        exists_marked_disk_induction_split (by omega : 4 ≤ n) c hc hseg
      obtain ⟨E₁,hE₁⟩ := ih (m+1) hmlt hmlo c₁ hc₁ hseg₁ U₁ hcomponent₁ hbounded₁
      obtain ⟨E₂,hE₂⟩ := ih (q+1) hqlt hqlo c₂ hc₂ hseg₂ U₂ hcomponent₂ hbounded₂
      obtain ⟨E,hE⟩ := exists_marked_disk_chart_of_split hsum (by omega : 0 < m) (by omega : 0 < q)
        (closure U₁) (closure U₂) c v c₁ c₂ E₁ E₂ hE₁ hE₂ hinter hreverse hleft hright
      obtain ⟨x,hx⟩ := hW
      have hxU : x ∈ U := (hbounded x (hWoff hx)).mp
        ((hWcomponent x hx).symm ▸ hWcompact.isBounded.subset subset_closure)
      have hWU : W = U := (hWcomponent x hx).symm.trans (hcomponent x hxU)
      let H := Homeomorph.setCongr (hunion.trans (congrArg closure hWU))
      refine ⟨E.trans H,?_⟩
      intro r
      rw [Homeomorph.trans_apply]
      exact hE r

end LinePackings
