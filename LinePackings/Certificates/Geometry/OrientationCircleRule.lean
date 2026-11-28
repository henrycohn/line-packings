module

public import LinePackings.Certificates.Geometry.OrientationCircle
public import LinePackings.Certificates.Geometry.OrientationSigns
public import LinePackings.Certificates.Geometry.OrientationChoice
public import LinePackings.Certificates.Geometry.RotationFaceOrbitsStars

/-! # The neighbor-circle orientation rule on a matched terminal disk -/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census

theorem packed_circle_sign {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N}
    (rows : packedSectorsCheck hN t e = true) (starts : packedStarStarts hN t e = true)
    {reverse : Bool} (hsides : OrientedRotationSides (s.inRotation w) e reverse)
    {a j k l : ℕ} (ha : Dart t a) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdeg : j + k + l = deg t (a/24)) :
    let x := orientRows reverse (mapCoordinates (s.inRotation w))
    SignIs ((a + nxtK t j a + nxtK t (j+k) a) % 2)
      (det3 (x (hd a)) (x (hd (nxtK t j a))) (x (hd (nxtK t (j+k) a)))) := by
  obtain ⟨ρ, _, hρ, _, hanti⟩ := exists_positive_contact_rotation s.packing hc s.stars
  obtain ⟨hn, u, darts, _, hpoint, hstep⟩ :=
    packed_oriented_sector_cycle s hm ht hc hN rows starts ρ hρ hanti hsides ha
  let : Fintype (OutgoingContactDart s.packing u) := Fintype.ofFinite _
  let J : Fin (deg t (a/24)) := ⟨j, by omega⟩
  let L : Fin (deg t (a/24)) := ⟨j+k, by omega⟩
  have pos := positive_contact_neighbor_triple s.packing hc s.stars ρ hρ u hn darts hstep
    (j := J) (k := L) hj (show j < j+k by omega)
  rw [hpoint, hpoint, hpoint] at pos
  dsimp only
  rw [← mapCoordinates_orientation]
  exact signIs_of_signed_triple_pos pos

end LinePackings.Certificates
