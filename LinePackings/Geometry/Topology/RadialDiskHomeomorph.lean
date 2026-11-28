module

public import LinePackings.Geometry.Topology.RadialDiskDescent
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # The unique radial homeomorphism extending an actual boundary homeomorphism

The two whole continuous descents for the boundary map and its inverse
are proved inverse on every radial generator. Norms, the entire open disk
and the entire boundary are preserved. No disk homeomorphism is an input.
-/

public section

namespace LinePackings

theorem existsUnique_radial_disk_homeomorph (h : UnitSphere ℂ ≃ₜ UnitSphere ℂ) :
    ∃! H : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
      (∀ (u : UnitSphere ℂ) (r : unitInterval),
        H (closedBallRadialPoint u r) = closedBallRadialPoint (h u) r) ∧
      (∀ z, ‖(H z).val‖ = ‖z.val‖) ∧
      H '' {z | ‖z.val‖ < 1} = {z | ‖z.val‖ < 1} ∧
      H '' {z | ‖z.val‖ = 1} = {z | ‖z.val‖ = 1} := by
  obtain ⟨F,hF,_⟩ := existsUnique_continuous_radial_disk_extension h h.continuous
  obtain ⟨G,hG,_⟩ := existsUnique_continuous_radial_disk_extension h.symm h.symm.continuous
  have hleft (z : Metric.closedBall (0 : ℂ) 1) : G (F z) = z := by
    obtain ⟨⟨u,r⟩,rfl⟩ := closedBallRadialPoint_surjective z
    rw [hF.2,hG.2,h.symm_apply_apply]
  have hright (z : Metric.closedBall (0 : ℂ) 1) : F (G z) = z := by
    obtain ⟨⟨u,r⟩,rfl⟩ := closedBallRadialPoint_surjective z
    rw [hG.2,hF.2,h.apply_symm_apply]
  let H : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    { toFun := F
      invFun := G
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hF.1
      continuous_invFun := hG.1 }
  have hnorm (z : Metric.closedBall (0 : ℂ) 1) : ‖(H z).val‖ = ‖z.val‖ := by
    obtain ⟨⟨u,r⟩,rfl⟩ := closedBallRadialPoint_surjective z
    change ‖(F (closedBallRadialPoint u r)).val‖ = ‖(closedBallRadialPoint u r).val‖
    rw [hF.2,norm_closedBallRadialPoint,norm_closedBallRadialPoint]
  have hnormInv (z : Metric.closedBall (0 : ℂ) 1) : ‖(H.symm z).val‖ = ‖z.val‖ := by
    have hn := hnorm (H.symm z)
    rw [H.apply_symm_apply] at hn
    exact hn.symm
  refine ⟨H,⟨hF.2,hnorm,?_,?_⟩,?_⟩
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change ‖(H x).val‖ < 1
      rw [hnorm]; exact hx
    · intro hz
      refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
      change ‖(H.symm z).val‖ < 1
      rw [hnormInv]; exact hz
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change ‖(H x).val‖ = 1
      rw [hnorm]; exact hx
    · intro hz
      refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
      change ‖(H.symm z).val‖ = 1
      rw [hnormInv]; exact hz
  · intro J hJ
    apply Homeomorph.ext
    intro z
    obtain ⟨⟨u,r⟩,rfl⟩ := closedBallRadialPoint_surjective z
    exact (hJ.1 u r).trans (hF.2 u r).symm

end LinePackings
