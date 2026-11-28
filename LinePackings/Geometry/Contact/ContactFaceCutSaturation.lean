module

public import LinePackings.Geometry.Contact.ContactFaceExposure
public import LinePackings.Geometry.Contact.ContactFaceBoundaryAntipode
public import LinePackings.Geometry.Spherical.AntipodalDiskCharts

/-! # A sealed old projective vertex has every incident face pair processed

The original antipodal cut selects a representative of each whole face
pair inside S. Whole remaining-region coverage and avoidance of waiting
closures then force every incident representative to be processed.
-/

public section

namespace LinePackings

theorem contactFace_or_antipode_subset_cut {N : ℕ} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (hTrace : frontier S ⊆ sphereContactTrace P)
    (hAnti : unitSphereAntipode '' S = (closure S)ᶜ) (x : ContactFaceBase P) :
    contactFace P x ⊆ S ∨ contactFace P (contactFaceBaseAntipode P x) ⊆ S := by
  by_cases hx : x.val ∈ S
  · exact Or.inl (contactFace_subset_open_boundary_region P S ho hS hTrace x hx).1
  · have hxFront : x.val ∉ frontier S := fun h => x.property (hTrace h)
    have hxOutside : x.val ∈ (closure S)ᶜ := by
      intro hxClosed
      have hUnion : x.val ∈ S ∪ frontier S := closure_eq_self_union_frontier S ▸ hxClosed
      exact hUnion.elim hx hxFront
    have hImage : x.val ∈ unitSphereAntipode '' S := hAnti.symm ▸ hxOutside
    obtain ⟨z,hz,hzeq⟩ := hImage
    have hAx : (contactFaceBaseAntipode P x).val ∈ S := by
      change unitSphereAntipode x.val ∈ S
      rw [← hzeq,unitSphereAntipode_involutive z]
      exact hz
    exact Or.inr (contactFace_subset_open_boundary_region P S ho hS hTrace
      (contactFaceBaseAntipode P x) hAx).1

theorem contactFace_processed_of_sealed_incidence {N : ℕ} {ι : Type*} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (faces : List (ContactFaceBase P))
    (waiting : List ι) (region : ι → Set (UnitSphere (Space 3)))
    (ho : ∀ i ∈ waiting, IsOpen (region i))
    (hConn : ∀ i ∈ waiting, IsPreconnected (region i))
    (hTrace : ∀ i ∈ waiting, frontier (region i) ⊆ sphereContactTrace P)
    (hCover : ∀ z, (z ∈ S ∧ z ∉ sphereContactTrace P) ↔
      (∃ x ∈ faces, z ∈ contactFace P x) ∨
        ∃ i ∈ waiting, z ∈ region i ∧ z ∉ sphereContactTrace P)
    (u : LiftedVertex N)
    (hSealed : ∀ v : LiftedVertex N, v.1 = u.1 →
      ∀ i ∈ waiting, liftedSpherePoint P v ∉ closure (region i))
    (x : ContactFaceBase P) (hx : contactFace P x ⊆ S)
    (hu : ∃ v ∈ contactFaceVertices P x, v.1 = u.1) :
    ∃ y ∈ faces, contactFace P y = contactFace P x := by
  rcases (hCover x.val).mp ⟨hx (contactFace_self_mem P x),x.property⟩ with
    ⟨y,hy,hxy⟩ | ⟨i,hi,hxi,_hOff⟩
  · exact ⟨y,hy,contactFace_eq_of_mem P y x hxy⟩
  · obtain ⟨v,hv,hvu⟩ := hu
    have hSub := (contactFace_subset_open_boundary_region P (region i) (ho i hi)
      (hConn i hi) (hTrace i hi) x hxi).2
    exact False.elim (hSealed v hvu i hi (hSub
      (frontier_subset_closure ((mem_contactFaceVertices P x v).mp hv))))

theorem projective_face_pair_processed_of_sealed {N : ℕ} {ι : Type*} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (hoS : IsOpen S) (hS : IsPreconnected S)
    (hTraceS : frontier S ⊆ sphereContactTrace P)
    (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (faces : List (ContactFaceBase P)) (waiting : List ι)
    (region : ι → Set (UnitSphere (Space 3)))
    (ho : ∀ i ∈ waiting, IsOpen (region i))
    (hConn : ∀ i ∈ waiting, IsPreconnected (region i))
    (hTrace : ∀ i ∈ waiting, frontier (region i) ⊆ sphereContactTrace P)
    (hCover : ∀ z, (z ∈ S ∧ z ∉ sphereContactTrace P) ↔
      (∃ x ∈ faces, z ∈ contactFace P x) ∨
        ∃ i ∈ waiting, z ∈ region i ∧ z ∉ sphereContactTrace P)
    (u : LiftedVertex N)
    (hSealed : ∀ v : LiftedVertex N, v.1 = u.1 →
      ∀ i ∈ waiting, liftedSpherePoint P v ∉ closure (region i))
    (x : ContactFaceBase P) (hu : ∃ v ∈ contactFaceVertices P x, v.1 = u.1) :
    ∃ y ∈ faces, contactFace P y = contactFace P x ∨
      contactFace P y = contactFace P (contactFaceBaseAntipode P x) := by
  rcases contactFace_or_antipode_subset_cut P S hoS hS hTraceS hAnti x with hx | hx
  · obtain ⟨y,hy,heq⟩ := contactFace_processed_of_sealed_incidence P S faces waiting region
      ho hConn hTrace hCover u hSealed x hx hu
    exact ⟨y,hy,Or.inl heq⟩
  · obtain ⟨v,hv,hvu⟩ := hu
    have hAntiInc : ∃ v ∈ contactFaceVertices P (contactFaceBaseAntipode P x), v.1 = u.1 :=
      ⟨liftedAntipode v,(liftedAntipode_mem_contactFaceVertices_iff P x v).mpr hv,hvu⟩
    obtain ⟨y,hy,heq⟩ := contactFace_processed_of_sealed_incidence P S faces waiting region
      ho hConn hTrace hCover u hSealed (contactFaceBaseAntipode P x) hx hAntiInc
    exact ⟨y,hy,Or.inr heq⟩

end LinePackings
