module

public import LinePackings.Geometry.Topology.MarkedRegionDiskCharts
public import LinePackings.Geometry.Topology.ClockedDiskImages

/-! # The actual bounded component of every original marked polygon is a disk

Only the original closed embedded straight curve and complete edge images
are supplied. Strong induction constructs the chart; all earlier actual
parity/component witnesses and every original boundary parameter are retained.
The nonconvex exterior disk remains a separate construction.
-/

public section

namespace LinePackings

theorem exists_cyclicPolygon_clocked_bounded_disk {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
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
        polygonRayParity (fun i => α*cyclicPolygon c i) (α*z.val)) ∧
      IsConnected U ∧ IsConnected V ∧ IsPathConnected U ∧ IsPathConnected V ∧ U ≠ V ∧
      ¬ Bornology.IsBounded V ∧
      (∀ z ∈ Set.range c, ∀ N : Set ℂ, IsOpen N → z ∈ N →
        ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
          IsPathConnected (U ∩ W) ∧ IsPathConnected (V ∩ W)) ∧
      (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
      (∀ x ∈ V, connectedComponentIn (Set.range c)ᶜ x = V) ∧
      (∀ x, x ∉ Set.range c →
        (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) ∧
      Set.range (fun x : {z : ℂ // z ∉ Set.range c} => connectedComponentIn (Set.range c)ᶜ x.val) =
        {U,V} ∧
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
      E '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
      E '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} ∧
      ∀ x, (E (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x)).val = c x := by
  obtain ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,
    hcompact,hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,
    hne,hVunbounded,hgerms,hcomponentU,hcomponentV,hcharacterization,hcomponentRange⟩ :=
    exists_cyclicPolygon_connected_parity_regions hn c hc hseg
  obtain ⟨E,hE⟩ := exists_marked_region_clocked_disk_chart hn c hc hseg U hcomponentU hcharacterization
  obtain ⟨hEopen,hEsphere⟩ := clocked_disk_chart_images (n : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) c U ho hfU E hE
  exact ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,
    hcompact,hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,
    hne,hVunbounded,hgerms,hcomponentU,hcomponentV,hcharacterization,hcomponentRange,
    E,hEopen,hEsphere,hE⟩

end LinePackings
