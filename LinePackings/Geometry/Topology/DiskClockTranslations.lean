module

public import LinePackings.Geometry.Topology.RadialDiskHomeomorph
public import LinePackings.Geometry.Circles.StandardCircleClocks

/-! # Actual whole-disk extensions of every original boundary-clock translation

The source is the independent standard disk. Conjugating circle translation
by the canonical clock and using the proved radial extension constructs the
disk homeomorphism, preserving every radius and the whole open/boundary sets.
-/

public section

namespace LinePackings

theorem exists_disk_clock_translation (p : ℝ) (hp : p ≠ 0) (a : AddCircle p) :
    ∃ K : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
      (∀ x, K (standardDiskBoundaryPoint p hp x) = standardDiskBoundaryPoint p hp (x-a)) ∧
      (∀ z, ‖(K z).val‖ = ‖z.val‖) ∧
      K '' {z | ‖z.val‖ < 1} = {z | ‖z.val‖ < 1} ∧
      K '' {z | ‖z.val‖ = 1} = {z | ‖z.val‖ = 1} := by
  let e := standardCircleClock p hp
  let τ : AddCircle p ≃ₜ AddCircle p := Homeomorph.addRight (-a)
  let b : UnitSphere ℂ ≃ₜ UnitSphere ℂ := e.symm.trans (τ.trans e)
  obtain ⟨K,⟨hK,hNorm,hOpen,hSphere⟩,_⟩ := existsUnique_radial_disk_homeomorph b
  refine ⟨K,?_,hNorm,hOpen,hSphere⟩
  intro x
  change K (closedBallRadialPoint (e x) 1) = closedBallRadialPoint (e (x-a)) 1
  rw [hK]
  have hb : b (e x) = e (x-a) := by
    change (e.symm.trans (τ.trans e)) (e x) = _
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e.symm_apply_apply]
    change e (x+ -a) = e (x-a)
    rw [sub_eq_add_neg]
  rw [hb]

end LinePackings
