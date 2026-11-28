module

public import LinePackings.Geometry.Contact.ContactFaceCornerWeights
import LinePackings.Geometry.Contact.PositiveContactAngleSums
import LinePackings.Geometry.Contact.ContactFaceSideMap
import LinePackings.Geometry.Contact.ContactFaceBoundaryAntipode
import LinePackings.Geometry.Contact.ContactFaceBoundaryProjection
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-! # The strict corner weight of a completed projective contact star -/

public section

namespace LinePackings

open scoped Classical

private theorem face_vertices_eq {N : ℕ} (P : LinePacking 3 N) {x y : ContactFaceBase P}
    (h : contactFace P x = contactFace P y) : contactFaceVertices P x = contactFaceVertices P y := by
  simp only [contactFaceVertices,h]

private theorem face_antipode_vertices_ncard {N : ℕ} (P : LinePacking 3 N) (x : ContactFaceBase P) :
    (contactFaceVertices P (contactFaceBaseAntipode P x)).ncard = (contactFaceVertices P x).ncard := by
  simpa only [Nat.card_coe_set_eq] using (Nat.card_congr (contactFaceBoundaryAntipode P x).toEquiv).symm

/-- A list containing a representative of every antipodal face pair has
weight greater than ten at every supported projective vertex. -/
theorem ten_lt_projective_corner_weight {N : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (hstar : StrictContactStars P.val)
    (faces : List (ContactFaceBase P))
    (hcover : ∀ x : ContactFaceBase P, ∃ y ∈ faces,
      contactFace P y = contactFace P x ∨ contactFace P y = contactFace P (contactFaceBaseAntipode P x))
    (u : LiftedVertex N) (hu : u ∈ (liftedContactGraph P.val).support) :
    let incident := faces.filter (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1))
    10 < (incident.map (fun x => Census.faceCornerWeight (contactFaceVertices P x).ncard)).sum := by
  let incident := faces.filter (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1))
  change 10 < (incident.map _).sum
  have hc0 : 0 < coherence P.val := by linarith only [hc]
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation P hc0 hstar
  obtain ⟨L,hL,_,_,_,_,_,_,_⟩ := exists_contactFace_side_map P hc0 hstar
  have hside (e : OutgoingContactDart P u) {x : ContactFaceBase P}
      (he : L e.val = contactFace P x) : u ∈ contactFaceVertices P x := by
    have hs : e.val.fst ∈ contactFaceVertices P x :=
      ((hL _ _).mp he).2.1 (fst_mem_sphereContactArc P e.val)
    simpa only [e.property] using hs
  have hlocate (e : OutgoingContactDart P u) : ∃ i : Fin incident.length,
      L e.val = contactFace P (incident.get i) ∨
      L e.val = contactFace P (contactFaceBaseAntipode P (incident.get i)) := by
    obtain ⟨x,hx⟩ := ((hL e.val _).mp rfl).1
    have hux := hside e hx.symm
    obtain ⟨y,hy,he | he⟩ := hcover x
    · have huy : y ∈ incident := List.mem_filter.mpr
        ⟨hy,decide_eq_true ⟨u,(face_vertices_eq P he).symm ▸ hux,rfl⟩⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp huy
      exact ⟨i,Or.inl (by rw [hi,he,hx])⟩
    · have huy : y ∈ incident := List.mem_filter.mpr
        ⟨hy,decide_eq_true ⟨liftedAntipode u,(face_vertices_eq P he).symm ▸
          (liftedAntipode_mem_contactFaceVertices_iff P x u).mpr hux,rfl⟩⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp huy
      have hanti := congrArg (fun s => unitSphereAntipode '' s) he
      simp only [antipode_image_contactFace,contactFaceBaseAntipode_involutive P x] at hanti
      exact ⟨i,Or.inr (by rw [hi,hanti,hx])⟩
  choose index hindex using hlocate
  have hsameSide {e f : OutgoingContactDart P u} {x : ContactFaceBase P}
      (he : L e.val = contactFace P x) (hf : L f.val = contactFace P x) : e = f := by
    obtain ⟨_,_,huniq⟩ := existsUnique_positive_face_dart_at_vertex P hc0 hstar L hL x u (hside e he)
    exact Subtype.ext ((huniq e.val ⟨e.property,he⟩).trans (huniq f.val ⟨f.property,hf⟩).symm)
  have hdisjoint (x : ContactFaceBase P) (hx : u ∈ contactFaceVertices P x) :
      u ∉ contactFaceVertices P (contactFaceBaseAntipode P x) := by
    intro hanti
    have hother : liftedAntipode u ∈ contactFaceVertices P x := by
      apply (liftedAntipode_mem_contactFaceVertices_iff P x (liftedAntipode u)).mp
      rw [liftedAntipode_involutive u]
      exact hanti
    let a : contactFaceVertices P x := ⟨liftedAntipode u,hother⟩
    let b : contactFaceVertices P x := ⟨u,hx⟩
    have hab : a = b := contactFaceVertices_label_injective P hc0 hstar x rfl
    exact (liftedAntipode_ne u) (congrArg Subtype.val hab)
  have hinj : Function.Injective index := by
    intro e f hef
    have hf := hindex f
    rw [← hef] at hf
    rcases hindex e with he | he <;> rcases hf with hf | hf
    · exact hsameSide he hf
    · exact False.elim (hdisjoint _ (hside e he) (hside f hf))
    · exact False.elim (hdisjoint _ (hside f hf) (hside e he))
    · exact hsameSide he hf
  let : Fintype (OutgoingContactDart P u) := Fintype.ofFinite _
  let : Nonempty (OutgoingContactDart P u) := by
    obtain ⟨v,hv⟩ := hu
    exact ⟨⟨⟨(u,v),hv⟩,rfl⟩⟩
  let weight (x : ContactFaceBase P) := Census.faceCornerWeight (contactFaceVertices P x).ncard
  let bound (i : Fin incident.length) := (weight (incident.get i) : ℝ)*Real.pi/5
  have hlt (e : OutgoingContactDart P u) :
      Real.arccos (inner ℝ (contactTangent P e.val) (contactTangent P (ρ e.val))) < bound (index e) := by
    rcases hindex e with he | he
    · exact contactFace_corner_angle_lt_weight P hc hstar ρ hρ L hL _ _ he
    · simpa only [bound,weight,face_antipode_vertices_ncard] using
        contactFace_corner_angle_lt_weight P hc hstar ρ hρ L hL _ _ he
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun e _ => hlt e)
  rw [positive_contact_rotation_angle_sum P hc0 hstar ρ hρ u hu] at hsum
  have hsum_le : ∑ e, bound (index e) ≤ ∑ i, bound i := by
    have himage : ∑ j ∈ Finset.univ.image index, bound j = ∑ e, bound (index e) :=
      Finset.sum_image (fun _ _ _ _ h => hinj h)
    rw [← himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num))
  have hupper := hsum.trans_le hsum_le
  have hsum_nat : ∑ i : Fin incident.length, weight (incident.get i) = (incident.map weight).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (fun i : Fin incident.length => weight incident[i.val])).sum = _
    rw [List.ofFn_getElem_eq_map]
  dsimp only [bound] at hupper
  rw [← Finset.sum_div,← Finset.sum_mul,← Nat.cast_sum,hsum_nat] at hupper
  have h := (lt_div_iff₀ (by norm_num : (0:ℝ) < 5)).mp hupper
  have hreal : (10:ℝ) < ((incident.map weight).sum : ℝ) :=
    (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp (by linarith only [h])
  exact_mod_cast hreal

end LinePackings
