module

public import LinePackings.Certificates.Geometry.GramContacts
public import LinePackings.Certificates.Geometry.RotationFaceOrbits
public import LinePackings.Geometry.Peeling.BoundedCatalogueFaces
import LinePackings.Geometry.Contact.ContactPolygonPerimeter
import LinePackings.Geometry.Contact.NegativeContactCycles
import Mathlib.Tactic.Linarith

/-! # The perimeter exclusion on a matched geometric map

A four-edge walk of negative sign gives a chain of four positive contacts
ending at the antipode of its starting point. Thus its coherence is at most
1/√2. Strict hemispherical perimeter excludes an octagon even at equality.
-/

public section

namespace LinePackings
open Census Certificates

theorem Certificates.PackedContacts.sq_le_half_of_negCycle4 {N t : ℕ} {X : Configuration 3 N}
    (H : PackedContacts X t) (cycle : LinePackings.Certificates.Map.NegCycle4 t) : (coherence X)^2 ≤ 1/2 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd,hda,hodd⟩ := cycle
  apply negative_contact_quadrilateral_sq_bound
    (H.signed_norm _ (H.ends _ ha).1 0) (H.signed_norm _ (H.ends _ hb).1 a)
    (H.signed_norm _ (H.ends _ hc).1 (a+b)) (H.signed_norm _ (H.ends _ hd).1 (a+b+c))
  · exact H.signed_contact ha rfl hab (by omega)
  · exact H.signed_contact hb rfl hbc (by omega)
  · exact H.signed_contact hc rfl hcd (by omega)
  · have h := H.signed_contact (a := a+b+c) (b := 1) hd rfl hda (by omega)
    have hflip : signedMapPoint X (a/24) 1 = -signedMapPoint X (a/24) 0 := by
      simp only [signedMapPoint, show LinePackings.Certificates.Map.sgnR 1 = -1 from rfl,
        show LinePackings.Certificates.Map.sgnR 0 = 1 from rfl, one_smul, neg_one_smul]
    rw [hflip, inner_neg_right] at h
    exact neg_eq_iff_eq_neg.mp h

/-- A negative-four certificate applies to the original selected packing. -/
theorem SelectedPeeling.sq_le_half_of_negCycle4 {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence s.packing.val) (hneg : LinePackings.Certificates.Map.NegCycle4 t) :
    (coherence s.packing.val)^2 ≤ 1/2 := by
  have hcoh := (s.rotation_facts hm).2.1
  rw [← hcoh]
  exact (packedContacts_of_match s hm ht (hcoh ▸ hc)).sq_le_half_of_negCycle4 hneg

theorem BoundedPeelingLeaf.rotation_face_length_le_seven {N cap cycle : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 0 < coherence P.val)
    (hs : StrictContactStars P.val) (hbound : coherence P.val ≤ Real.sqrt 2 / 2)
    {w : RotationWitness N} {e : CatalogueRotation N} (hm : w.Matches e cycle leaf.state)
    {word : List (Fin (2*N))} (hw : word ∈ e.faces) : word.length ≤ 7 := by
  obtain ⟨x, hx⟩ := leaf.exists_rotation_face_length hm hw
  exact hx ▸ contactFace_ncard_le_seven_of_le P hc hs hbound x

/-- Form of the perimeter test shared by the larger catalogues, including
the endpoint of the negative four-cycle bound. -/
theorem SelectedPeeling.no_octagon_of_negCycle4 {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence s.packing.val) (hneg : LinePackings.Certificates.Map.NegCycle4 t)
    {word : List (Fin (2*N))} (hw : word ∈ e.faces) : word.length ≤ 7 := by
  have h := s.sq_le_half_of_negCycle4 hm ht hc hneg
  have hbound : coherence s.packing.val ≤ Real.sqrt 2 / 2 := by
    apply (sq_le_sq₀ hc.le (by positivity)).mp
    nlinarith only [h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact s.leaf.rotation_face_length_le_seven hc s.stars hbound hm hw

/-- An L11 perimeter certificate contradicts a matched selection. Below eleven lines
the coherence cap gives the side-length bound directly. From eleven on the certificate
also supplies the negative four-cycle on this same row. -/
theorem SelectedPeeling.not_perimeter {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    {fs : List (List ℕ)} (ho : LinePackings.Certificates.Map.FaceOrbits t fs)
    (hwords : fs.all (fun f => e.faces.any (fun word =>
      decide ((f.map LinePackings.Certificates.Map.tailLabel).IsRotated (word.map Fin.val)))) = true)
    (hc : 0 < coherence s.packing.val) (hsmall : N ≤ 10 → r ≤ Real.sqrt 2 / 2) :
    ¬ LinePackings.Certificates.Map.Perimeter N t := by
  rintro ⟨hlong, hneg⟩
  obtain ⟨f, hf, hlen⟩ := ho.exists_long_face hlong
  obtain ⟨word, hw, hrot⟩ := ho.exists_word e.faces Fin.val hwords (ho.faces _ hf)
  have he : f.length = word.length := by simpa only [List.length_map] using hrot.perm.length_eq
  have hle : word.length ≤ 7 := by
    by_cases hn : N ≤ 10
    · exact s.leaf.rotation_face_length_le_seven hc s.stars (s.competitive.trans (hsmall hn)) hm hw
    · exact s.no_octagon_of_negCycle4 hm ht hc (hneg (Nat.lt_of_not_ge hn)) hw
  omega

end LinePackings
