module

public import LinePackings.Geometry.Contact.ContactFaceCutSaturation
public import LinePackings.Geometry.Contact.ContactArcAntipodes
import LinePackings.Geometry.Contact.ContactFaceSideMap

/-! # Every actual face pair and edge is represented at exhaustion

The original antipodal cut chooses the inside member of every face pair.
Exhaustion supplies its processed representative, so an edge or its
antipode belongs to a whole processed frontier.
-/

public section

namespace LinePackings

theorem contactFaces_in_cut_not_antipodal {N : ℕ} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3)))
    (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (faces : List (ContactFaceBase P)) (hSub : ∀ x ∈ faces, contactFace P x ⊆ S) :
    ∀ x ∈ faces, ∀ y ∈ faces, contactFace P x ≠ contactFace P (contactFaceBaseAntipode P y) := by
  intro x hx y hy heq
  have hyS := hSub y hy (contactFace_self_mem P y)
  have hyA : unitSphereAntipode y.val ∈ S := by
    apply hSub x hx
    rw [heq,← antipode_image_contactFace]
    exact Set.mem_image_of_mem unitSphereAntipode (contactFace_self_mem P y)
  have hyOutside : unitSphereAntipode y.val ∈ (closure S)ᶜ := by
    rw [← hAnti]
    exact Set.mem_image_of_mem unitSphereAntipode hyS
  exact hyOutside (subset_closure hyA)

theorem projective_face_pair_processed_at_terminal {N : ℕ} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (hTrace : frontier S ⊆ sphereContactTrace P)
    (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (faces : List (ContactFaceBase P))
    (hExhaust : ∀ x : ContactFaceBase P, x.val ∈ S → ∃ y ∈ faces, contactFace P y = contactFace P x)
    (x : ContactFaceBase P) :
    ∃ y ∈ faces, contactFace P y = contactFace P x ∨
      contactFace P y = contactFace P (contactFaceBaseAntipode P x) := by
  rcases contactFace_or_antipode_subset_cut P S ho hS hTrace hAnti x with hx | hx
  · obtain ⟨y,hy,heq⟩ := hExhaust x (hx (contactFace_self_mem P x))
    exact ⟨y,hy,Or.inl heq⟩
  · obtain ⟨y,hy,heq⟩ := hExhaust (contactFaceBaseAntipode P x)
      (hx (contactFace_self_mem P (contactFaceBaseAntipode P x)))
    exact ⟨y,hy,Or.inr heq⟩

theorem exists_processed_contact_edge_at_terminal {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (hTrace : frontier S ⊆ sphereContactTrace P)
    (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (faces : List (ContactFaceBase P))
    (hExhaust : ∀ x : ContactFaceBase P, x.val ∈ S → ∃ y ∈ faces, contactFace P y = contactFace P x)
    (e : ContactDart P) :
    ∃ f : ContactDart P, (f = e ∨ f = contactDartAntipode P e) ∧
      ∃ y ∈ faces, sphereContactArc P f ⊆ frontier (contactFace P y) := by
  obtain ⟨L,hL,_hWeak,_hNeg,_hNegWeak,_hNe,_hRange,_hSides,_hLAnti⟩ :=
    exists_contactFace_side_map P hc hstar
  obtain ⟨x,hx⟩ := ((hL e (L e)).mp rfl).1
  have hArc : sphereContactArc P e ⊆ frontier (contactFace P x) :=
    ((hL e _).mp hx.symm).2.1
  obtain ⟨y,hy,hPair⟩ := projective_face_pair_processed_at_terminal P S ho hS hTrace hAnti faces hExhaust x
  rcases hPair with heq | heq
  · exact ⟨e,Or.inl rfl,y,hy,heq.symm ▸ hArc⟩
  · refine ⟨contactDartAntipode P e,Or.inr rfl,y,hy,?_⟩
    rw [heq,← antipode_image_frontier_contactFace,← antipode_image_sphereContactArc]
    exact Set.image_mono hArc

end LinePackings
