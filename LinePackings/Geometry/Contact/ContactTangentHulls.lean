module

public import LinePackings.Geometry.Contact.ContactTangentDirections
public import LinePackings.Geometry.StrictCircleStars

/-! # The actual contact tangent hull has the origin in its interior

An isometry of the whole tangent plane carries every outgoing direction
to the unit circle. Finiteness, three distinct rays and the strict unit
direction test are all supplied by the actual contact star. Separation
then proves the origin-interior condition in both complete carriers.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem exists_contactTangentDirections_circle_chart (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    ∃ U : sphereTangentPlane (liftedSpherePoint P u) ≃ₗᵢ[ℝ] ℂ,
      (U '' contactTangentDirections P u).Finite ∧
      3 ≤ (U '' contactTangentDirections P u).ncard ∧
      (∀ z ∈ U '' contactTangentDirections P u, ‖z‖ = 1) ∧
      (0 : ℂ) ∈ interior (convexHull ℝ (U '' contactTangentDirections P u)) := by
  obtain ⟨U⟩ := exists_sphereTangentPlane_complex_isometry (liftedSpherePoint P u)
  have hfinite := (contactTangentDirections_finite P u).image U
  have hcard : 3 ≤ (U '' contactTangentDirections P u).ncard := by
    rw [Set.ncard_image_of_injective _ U.injective]
    exact three_le_ncard_contactTangentDirections P hc hstar u hu
  have hnorm : ∀ z ∈ U '' contactTangentDirections P u, ‖z‖ = 1 := by
    rintro _ ⟨t,ht,rfl⟩
    rw [U.norm_map]
    exact norm_eq_one_of_mem_contactTangentDirections P u ht
  have hcircleStar : ∀ w : ℂ, ‖w‖ = 1 →
      ∃ z ∈ U '' contactTangentDirections P u, 0 < inner ℝ w z := by
    intro w hw
    have hw' : ‖U.symm w‖ = 1 := by rwa [U.symm.norm_map]
    obtain ⟨t,ht,hpos⟩ := contactTangentDirections_strict_star P hc hstar u hu (U.symm w) hw'
    refine ⟨U t,⟨t,ht,rfl⟩,?_⟩
    have hinner := U.inner_map_map (U.symm w) t
    rw [U.apply_symm_apply] at hinner
    rwa [hinner]
  exact ⟨U,hfinite,hcard,hnorm,zero_mem_interior_circleHull_of_strict_star hfinite hcard hnorm hcircleStar⟩

theorem zero_mem_interior_convexHull_contactTangentDirections (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    (0 : sphereTangentPlane (liftedSpherePoint P u)) ∈ interior (convexHull ℝ (contactTangentDirections P u)) := by
  obtain ⟨U,_,_,_,hzero⟩ := exists_contactTangentDirections_circle_chart P hc hstar u hu
  have himage : U '' convexHull ℝ (contactTangentDirections P u) =
      convexHull ℝ (U '' contactTangentDirections P u) :=
    U.toLinearMap.image_convexHull (contactTangentDirections P u)
  have hz : (0 : ℂ) ∈ U '' interior (convexHull ℝ (contactTangentDirections P u)) := by
    change (0 : ℂ) ∈ U.toHomeomorph '' interior (convexHull ℝ (contactTangentDirections P u))
    rw [U.toHomeomorph.image_interior]
    change (0 : ℂ) ∈ interior (U '' convexHull ℝ (contactTangentDirections P u))
    rwa [himage]
  obtain ⟨w,hw,hwzero⟩ := hz
  have hw0 : w = 0 := U.injective (hwzero.trans U.map_zero.symm)
  exact hw0 ▸ hw

end LinePackings
