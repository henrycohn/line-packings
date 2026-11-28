module

public import LinePackings.Certificates.Geometry.Motion
public import LinePackings.Certificates.Geometry.Placement
public import LinePackings.Certificates.Geometry.RotationDarts
public import LinePackings.Certificates.Geometry.OrientationChoice

/-! # Motion and missing-line rules on a selected, matched packing -/

public section
namespace LinePackings.SelectedPeeling
open Census Certificates LinePackings.Certificates.Map

variable {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)

include hm ht

/-- The actual isolated lines supply every place missing from the packed map. -/
theorem rotation_placed : Placed (nv t) (N - nv t) (coherence (s.inRotation w))
    (mapCoordinates (s.inRotation w)) := by
  apply placed_of_contact_core (s.rotation_facts hm).1.1 (ht.order.trans_le ht.fits)
  intro i hi
  exact ((s.rotation_active_iff hm i).mp hi).trans_eq ht.order.symm

theorem rotation_hasRoom (hsmall : nv t < N) :
    HasRoom (nv t) (coherence (s.inRotation w)) (mapCoordinates (s.inRotation w)) :=
  hasRoom_of_placed (Nat.sub_pos_of_lt hsmall) (s.rotation_placed hm ht)

/-- At most twelve labelled rows fit in the fixed-width dart encoding. Every
actual contact has a signed dart, including when isolated labels remain. -/
theorem rotation_not_hasMotion (hN : N ≤ 12) (hc : 0 < coherence (s.inRotation w)) :
    ¬ HasMotion t (coherence (s.inRotation w)) (mapCoordinates (s.inRotation w)) := by
  obtain ⟨hu, _, _, _, hmin⟩ := s.rotation_facts hm
  apply not_hasMotion_of_isLocalMinOn hu.1 hc hmin
  intro i j hij hcontact
  have hj : j.val < 12 := j.isLt.trans_le hN
  rcases (abs_eq hc.le).mp hcontact with h | h
  · let d := 24 * i.val + 2 * j.val
    have hd := (s.rotation_dart_iff hm ht hc i j false).mpr ⟨hij, h⟩
    refine ⟨d, hd, by dsimp only [d]; omega, ?_, ?_⟩
    · change (24*i.val + 2*j.val) % 24 / 2 = j.val
      omega
    · rw [sgnR, ite_eq_left (show d % 2 = 0 by dsimp only [d]; omega), one_mul]
      exact h
  · let d := 24 * i.val + 2 * j.val + 1
    have hd := (s.rotation_dart_iff hm ht hc i j true).mpr ⟨hij, h⟩
    refine ⟨d, hd, by dsimp only [d]; omega, ?_, ?_⟩
    · change (24*i.val + 2*j.val + 1) % 24 / 2 = j.val
      omega
    · rw [sgnR, ite_eq_right (show d % 2 ≠ 0 by dsimp only [d]; omega), neg_one_mul]
      exact h

/-- Interpret the three special exclusion rules for the same matched packing
and choice of ambient orientation. A no-room rule additionally needs a strict
shortfall in the number of core vertices. -/
theorem rotation_special_exclusions {P : GPar} (hN : N ≤ 12)
    (hc : 0 < coherence (s.inRotation w)) {reverse : Bool}
    (horient : Realizes true t (orientRows reverse (mapCoordinates (s.inRotation w))))
    (hgram : GramSat P t (coherence (s.inRotation w)) (fun i j =>
      dot3 (mapCoordinates (s.inRotation w) i) (mapCoordinates (s.inRotation w) j))) :
    (nv t < N → ¬ GramNoRoom P t) ∧ ¬ GramNoPlace P N t ∧ ¬ GramMotion P t := by
  let x := mapCoordinates (s.inRotation w)
  let y := orientRows reverse x
  have hu (i : ℕ) (hi : i < nv t) : dot3 (y i) (y i) = 1 := by
    rw [dot3_orientRows]
    exact mapCoordinates_unit (s.rotation_facts hm).1.1 i (hi.trans_le (ht.order.trans_le ht.fits))
  have hg := (gramSat_orientRows_iff reverse x).mpr hgram
  refine ⟨?_, ?_, ?_⟩
  · intro hsmall rule
    exact rule _ y hu horient hg ((hasRoom_orientRows_iff reverse x).mpr (s.rotation_hasRoom hm ht hsmall))
  · intro rule
    exact rule _ y hu horient hg ((placed_orientRows_iff reverse x).mpr (s.rotation_placed hm ht))
  · intro rule
    exact s.rotation_not_hasMotion hm ht hN hc ((hasMotion_orientRows_iff reverse x).mp (rule _ y hu horient hg))

end LinePackings.SelectedPeeling
