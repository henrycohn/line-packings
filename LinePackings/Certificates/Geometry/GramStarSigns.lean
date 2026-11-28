module

public import LinePackings.Certificates.Geometry.RotationFaceOrbitsStars
public import LinePackings.Certificates.Geometry.OrientationSigns
public import LinePackings.Certificates.Geometry.OrientationChoice
import LinePackings.Certificates.Geometry.GramFanOrientation
import LinePackings.Geometry.TangentTwoStepDeterminant

/-! # The degree-five and triangle-fan orientation rules on geometric stars -/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census

private theorem oriented_contacts {N t : ℕ} {X : Configuration 3 N} (H : PackedContacts X t)
    (reverse : Bool) : PackedContacts (if reverse then -X else X) t := by
  let Y := if reverse then -X else X
  have h := congruent_orientation reverse X
  refine ⟨isLinePacking_of_coherence_lt_one Y (h.unit_norm H.packing.1)
    (h.coherence_eq ▸ H.packing.coherence_lt_one), H.fits, H.ends, ?_⟩
  intro d hd
  simpa only [mapGram, mapCoordinates_orientation, dot3_orientRows, ← h.coherence_eq] using H.edge d hd

/-- The second successor in a five-valent star lies to the positive side
of its initial spoke in the handedness of the packed faces. -/
theorem packed_five_sign {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N}
    (rows : packedSectorsCheck hN t e = true) (starts : packedStarStarts hN t e = true)
    {reverse : Bool} (sides : OrientedRotationSides (s.inRotation w) e reverse)
    {a : ℕ} (ha : Dart t a) (degree : deg t (a/24) = 5) :
    let x := orientRows reverse (mapCoordinates (s.inRotation w))
    SignIs ((a+nxtK t 2 a)%2) (det3 (x (a/24)) (x (hd a)) (x (hd (nxtK t 2 a)))) := by
  obtain ⟨ρ, _, hρ, _, hanti⟩ := exists_positive_contact_rotation s.packing hc s.stars
  have h := packed_oriented_sector_cycle s hm ht hc hN rows starts ρ hρ hanti sides ha
  dsimp only at h
  rw [degree] at h
  obtain ⟨_, u, e, ctr, pts, step⟩ := h
  let : Fintype (OutgoingContactDart s.packing u) := Fintype.ofFinite _
  have positive := five_contact_rotation_second_step_det_pos s.packing hc s.stars ρ hρ u e step
  rw [ctr, pts 0, pts 2] at positive
  dsimp only
  rw [← mapCoordinates_orientation]
  simpa only [Nat.zero_add, show (0 : Fin 5).val = 0 from rfl,
    show (2 : Fin 5).val = 2 from rfl, show nxtK t 0 a = a from rfl] using
    signIs_of_signed_triple_pos positive

/-- The turns of a signed triangle fan determine every determinant sign
from the first positive dart successor. -/
theorem packed_fan_sign {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry s.walk.length s.leaf.state) (ht : PackedDartsAgree N t entry)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N}
    (rows : packedSectorsCheck hN t entry = true) (starts : packedStarStarts hN t entry = true)
    {reverse : Bool} (sides : OrientedRotationSides (s.inRotation w) entry reverse)
    {a j : ℕ} (hj : 1 ≤ j) (hfour : j ≤ 4) (fan : ContactFan t a j) :
    let x := orientRows reverse (mapCoordinates (s.inRotation w))
    SignIs ((a+nxtK t j a+fanBit j)%2)
      (det3 (x (a/24)) (x (hd a)) (x (hd (nxtK t j a)))) := by
  let X := s.inRotation w
  let Y := if reverse then -X else X
  have hcX : 0 < coherence X := (s.rotation_facts hm).2.1 ▸ hc
  have hcY : 0 < coherence Y := (congruent_orientation reverse X).coherence_eq ▸ hcX
  have H : PackedContacts Y t := oriented_contacts (packedContacts_of_match s hm ht hcX) reverse
  have ha : Dart t a := (fan.spoke 0 (Nat.zero_le _)).1
  obtain ⟨ρ, _, hρ, _, hanti⟩ := exists_positive_contact_rotation s.packing hc s.stars
  obtain ⟨hn, u, e, ctr, pts, step⟩ :=
    packed_oriented_sector_cycle s hm ht hc hN rows starts ρ hρ hanti sides ha
  let n := deg t (a/24)
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  let : NeZero n := ⟨by omega⟩
  have hz : finRotate n z = o := by
    apply Fin.ext
    rw [finRotate_apply]
    simp only [Fin.val_add, Fin.val_one', z, o, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have turn := ((hρ _ _).mp ((step z).trans (congrArg (fun i => (e i).val) hz))).2.1
  rw [(e z).property] at turn
  have pos := rotation_neighbor_det_pos (e z) (e o) turn
  rw [ctr, pts z, pts o] at pos
  have zero : nxtK t 0 a = a := rfl
  simp only [show z.val = 0 from rfl, show o.val = 1 from rfl, zero] at pos
  have first : 0 < 1 * tripleDet (signedMapPoint Y (a/24) 0) (signedMapPoint Y (hd a) a)
      (signedMapPoint Y (hd (nxtK t 1 a)) (nxtK t 1 a)) := by simpa only [one_mul] using pos
  have h := TriangleFanGeometry.determinant_sign (j := ⟨j, by omega⟩)
    (H.fan_geometry fan) hcY H.packing.coherence_lt_one hj first
  simp only [one_mul, zero] at h
  dsimp only
  rw [← mapCoordinates_orientation]
  by_cases htwo : j ≤ 2
  · rw [ite_eq_left htwo] at h
    have hb : fanBit j = 0 := by
      unfold fanBit
      rw [Nat.ble_eq_true_of_le htwo]
    rw [hb, Nat.add_zero]
    simpa only [Nat.zero_add] using signIs_of_signed_triple_pos h
  · rw [ite_eq_right htwo] at h
    have hb : fanBit j = 1 := by
      unfold fanBit
      cases hh : Nat.ble j 2 with
      | false => rfl
      | true => exact (htwo (Nat.le_of_ble_eq_true hh)).elim
    rw [hb]
    simpa only [Nat.zero_add] using signIs_of_signed_triple_neg h

end LinePackings.Certificates
