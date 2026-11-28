module

public import LinePackings.Certificates.Geometry.GramRealization
public import LinePackings.Certificates.Geometry.OrientationChoice
public import LinePackings.Certificates.Geometry.RotationFaceOrbitsStarts
import LinePackings.Certificates.Geometry.OrientationFaceRule
import LinePackings.Certificates.Geometry.OrientationCircleRule
import LinePackings.Certificates.Geometry.GramStarSigns

/-! # A common oriented realization for all determinant and Gram rules

The connected face boundaries fix one ambient handedness for the full map.
Face triples, neighbor circles, five-valent stars and triangle fans all use
that same choice.
-/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census

theorem realizes_of_match {nc : Bool} {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N}
    (rows : packedSectorsCheck hN t e = true) (starts : packedStarStarts hN t e = true)
    {fs : List (List ℕ)} (orbits : FaceOrbits t fs)
    (words : fs.all (fun f => e.faces.any (fun word =>
      decide ((f.map tailLabel).IsRotated (word.map Fin.val)))) = true)
    {reverse : Bool} (sides : OrientedRotationSides (s.inRotation w) e reverse) :
    Realizes nc t (orientRows reverse (mapCoordinates (s.inRotation w))) := by
  intro a b c sign h
  cases h with
  | face f i j k hf simple hij hjk hk =>
      exact packed_face_sign s hm hc orbits words sides hf simple hij hjk hk
  | circle d p q r _ hd hp hq hr deg _ =>
      exact packed_circle_sign s hm ht hc rows starts sides hd hp hq hr deg
  | five d hd hdeg =>
      exact packed_five_sign s hm ht hc rows starts sides hd hdeg
  | fan d j hj hfour hfan =>
      exact packed_fan_sign s hm ht hc rows starts sides hj hfour hfan

/-- A checked signed rotation determines the orientation constraints on the
representatives of the selected packing. -/
theorem exists_oriented_realization_of_match {nc : Bool} {N cap t : ℕ} {r : ℝ}
    {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N} (hwidth : N ≤ 12)
    (rows : packedSectorsCheck hN t e = true) (orbits : FaceOrbits t e.dartFaces)
    {joins : List (RotationFaceJoin N)} (connected : e.checkFaceConnectivity joins = true) :
    ∃ reverse : Bool, Realizes nc t (orientRows reverse (mapCoordinates (s.inRotation w))) := by
  obtain ⟨reverse, sides⟩ := s.leaf.exists_rotation_face_sides hc s.stars hm connected
  have starts := packedStarStarts_of_faceOrbits hN hwidth rows orbits
  exact ⟨reverse, realizes_of_match s hm ht hc rows starts orbits
    (CatalogueRotation.dartFaces_words hwidth e) sides⟩

/-- The same Cartesian representatives witness all three premises of an
oriented Gram certificate, including the complete system of inner products. -/
theorem exists_oriented_gram_of_match {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N}
    (hwidth : N ≤ 12) (rows : packedSectorsCheck hN t e = true) (orbits : FaceOrbits t e.dartFaces)
    {joins : List (RotationFaceJoin N)} (connected : e.checkFaceConnectivity joins = true)
    {P : GPar} (lo : (P.loN : ℝ) ≤ P.loD * coherence s.packing.val)
    (hi : (P.hiD : ℝ) * coherence s.packing.val ≤ P.hiN) :
    ∃ reverse : Bool,
      let x := orientRows reverse (mapCoordinates (s.inRotation w))
      (∀ i < nv t, dot3 (x i) (x i) = 1) ∧ Realizes true t x ∧
        GramSat P t (coherence s.packing.val) (fun i j => dot3 (x i) (x j)) := by
  obtain ⟨reverse, horient⟩ := exists_oriented_realization_of_match s hm ht hc hwidth rows orbits connected
  have hX := s.rotation_facts hm
  refine ⟨reverse, ?_, horient, ?_⟩
  · intro i hi
    rw [dot3_orientRows]
    exact mapCoordinates_unit hX.1.1 _ (hi.trans_le (ht.order ▸ ht.fits))
  · apply (gramSat_orientRows_iff reverse _).mpr
    rw [← hX.2.1]
    exact gramSat_of_match s hm ht rows (hX.2.1 ▸ hc) (hX.2.1 ▸ lo) (hX.2.1 ▸ hi)

end LinePackings.Certificates
