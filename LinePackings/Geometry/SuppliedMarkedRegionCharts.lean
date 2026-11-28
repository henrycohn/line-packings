module

public import LinePackings.Geometry.Topology.PolygonBoundedDiskCharts
public import LinePackings.Geometry.Spherical.SphericalBoundedDiskCharts

/-! # Whole clocked disk charts for an already supplied bounded component

The bounded region is the original supplied set, identified through its
actual component at an inside point. Both charts retain the whole supplied
boundary clock and the same sphere-to-plane homeomorphism.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_supplied_marked_region_disk_charts {V : Type*} [NormedAddCommGroup V]
    {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (Φ : AddCircle (n : ℝ) → UnitSphere V)
    (T : UnitSphere V ≃ₜ OnePoint ℂ) (hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ))
    (U : Set ℂ) (hne : U.Nonempty) (hoff : U ⊆ (Set.range c)ᶜ)
    (hbounded : Bornology.IsBounded U)
    (hcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U)
    (S : Set (UnitSphere V)) (hS : S = T ⁻¹' ((↑) '' U)) :
    (IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ frontier U = Set.range c ∧
      interior (closure U) = U ∧
      (∀ y, y ∉ Set.range c →
        (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ y) ↔ y ∈ U))) ∧
    ∃ B : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
      (B '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
        B '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} ∧
        ∀ y, (B (standardDiskBoundaryPoint (n : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = c y) ∧
    ∃ H : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S,
      (∀ z, (H z).val = T.symm ((B z).val : OnePoint ℂ)) ∧
      H '' {z | ‖z.val‖ < 1} = {z : closure S | z.val ∈ S} ∧
      H '' {z | ‖z.val‖ = 1} = {z : closure S | z.val ∈ Set.range Φ} ∧
      (∀ y, (H (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = Φ y) ∧
      T.symm ∞ ∉ closure S := by
  subst S
  obtain ⟨α,hα,hgeneric,W,V,hWform,hVform,ho,he,hW,hV,hd,hu,hf,hfV,
    hcompact,hcompW,hcompV,hinter,hunion,hint,hintV,hconstant,hconn,hCV,hPW,hPV,
    hWV,hVunbounded,hgerms,hcomp,hcomponentV,hchar,hcomponentRange,B,hBopen,hBsphere,hBclock⟩ :=
    exists_cyclicPolygon_clocked_bounded_disk hn c hc hseg
  obtain ⟨y,hy⟩ := hne
  have hyW : y ∈ W := (hchar y (hoff hy)).mp ((hcomponent y hy).symm ▸ hbounded)
  have hWU : W = U := (hcomp y hyW).symm.trans (hcomponent y hy)
  subst hWU
  obtain ⟨H,hHvalue,hHopen,hHsphere,hHclock,hpole⟩ :=
    exists_lifted_clocked_region_disk_chart (n : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) c Φ T hTΦ W ho hf hcompact B hBclock
  exact ⟨⟨ho,hconn,hcompact,hf,hint,hchar⟩,B,⟨hBopen,hBsphere,hBclock⟩,
    H,hHvalue,hHopen,hHsphere,hHclock,hpole⟩

end LinePackings
