module

public import LinePackings.Certificates.Map.SupportStatement
public import LinePackings.Certificates.Map.OrientReal
public import LinePackings.Certificates.Geometry.Coordinates
public import LinePackings.Geometry.SpatialDeterminant
import LinePackings.Geometry.Circles.TwoCircleReconstruction
import Mathlib.Tactic.Ring

/-! # Determinants in the packed map and in the Euclidean realization -/

public section

namespace LinePackings.Certificates

theorem det3_eq_tripleDet (a b c : Space 3) :
    LinePackings.Certificates.Map.det3 a.ofLp b.ofLp c.ofLp = tripleDet a b c := by
  rw [← inner_spaceCross_eq_tripleDet]
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  change a 0 * (b 1*c 2-b 2*c 1) - a 1 * (b 0*c 2-b 2*c 0) + a 2 * (b 0*c 1-b 1*c 0) =
    a 0 * (b 1*c 2-b 2*c 1) + a 1 * (b 2*c 0-b 0*c 2) + a 2 * (b 0*c 1-b 1*c 0)
  ring

theorem nz_tripleDet_ne_zero {N t : ℕ} (X : Configuration 3 N)
    (hx : LinePackings.Certificates.Map.Realizes true t (mapCoordinates X)) (i j k : Fin N)
    (hd : LinePackings.Certificates.Map.Nz t i.val j.val k.val) :
    tripleDet (X i) (X j) (X k) ≠ 0 := by
  obtain ⟨s,hs⟩ := hd
  have h := LinePackings.Certificates.Map.der_sign hx hs
  rw [mapCoordinates_fin,mapCoordinates_fin,mapCoordinates_fin,det3_eq_tripleDet] at h
  rcases h with ⟨_,ha⟩ | ⟨_,ha⟩
  · exact ha.ne'
  · exact ha.ne

end LinePackings.Certificates
