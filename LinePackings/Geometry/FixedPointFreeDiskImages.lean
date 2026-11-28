module

public import LinePackings.Geometry.Topology.DiskFixedPoint
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # A fixed-point-free continuous map cannot preserve an actual closed disk

The supplied homeomorphism has the whole ordinary closed unit disk as
domain. Conjugating an actual self-map gives a fixed point by the proved
disk theorem; no contraction or fixed-point principle is a new premise.
-/

public section

namespace LinePackings

theorem not_mapsTo_disk_of_fixedPoint_free {X : Type*} [TopologicalSpace X]
    (f : X → X) (hf : Continuous f) (hfixed : ∀ x, f x ≠ x)
    (C : Set X) (H : Metric.closedBall (0 : ℂ) 1 ≃ₜ C) : ¬ Set.MapsTo f C C := by
  intro hmap
  let g : C → C := fun x => ⟨f x.val,hmap x.property⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  let F : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := H.symm ∘ g ∘ H
  have hF : Continuous F := H.symm.continuous.comp (hg.comp H.continuous)
  obtain ⟨x,hx⟩ := exists_fixedPoint_closed_disk F hF
  have h := congrArg H hx
  change H (H.symm (g (H x))) = H x at h
  rw [H.apply_symm_apply] at h
  exact hfixed (H x).val (congrArg Subtype.val h)

end LinePackings
