module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryGraph
public import LinePackings.Geometry.Contact.ContactFaceAntipodalGeometry

/-! # The literal antipodal isomorphism of actual boundary graphs

Both directions act by the original lifted antipode on every boundary
label. This transports the graph carriers and adjacency; no oriented
cyclic order or rotation compatibility is asserted by this isomorphism.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem liftedAntipode_mem_contactFaceVertices_iff (P : LinePacking 3 N)
    (x : ContactFaceBase P) (u : LiftedVertex N) :
    liftedAntipode u ∈ contactFaceVertices P (contactFaceBaseAntipode P x) ↔ u ∈ contactFaceVertices P x := by
  rw [mem_contactFaceVertices,mem_contactFaceVertices,liftedSpherePoint_antipode,
    ← antipode_image_frontier_contactFace P x]
  constructor
  · rintro ⟨z,hz,hzeq⟩
    exact (unitSphereAntipode.injective hzeq) ▸ hz
  · intro hu
    exact ⟨liftedSpherePoint P u,hu,rfl⟩

@[expose] noncomputable def contactFaceBoundaryAntipode (P : LinePacking 3 N) (x : ContactFaceBase P) :
    contactFaceBoundaryGraph P x ≃g contactFaceBoundaryGraph P (contactFaceBaseAntipode P x) where
  toFun u := ⟨liftedAntipode u.val,(liftedAntipode_mem_contactFaceVertices_iff P x u.val).mpr u.property⟩
  invFun v := ⟨liftedAntipode v.val,(liftedAntipode_mem_contactFaceVertices_iff P x (liftedAntipode v.val)).mp (by
    rw [liftedAntipode_involutive]
    exact v.property)⟩
  left_inv u := Subtype.ext (liftedAntipode_involutive u.val)
  right_inv v := Subtype.ext (liftedAntipode_involutive v.val)
  map_rel_iff' := fun {u v} => liftedContactGraph_antipodal_iff P.val u.val v.val

theorem contactFaceBoundaryAntipode_val (P : LinePacking 3 N) (x : ContactFaceBase P)
    (u : contactFaceVertices P x) : (contactFaceBoundaryAntipode P x u).val = liftedAntipode u.val := rfl

theorem contactFaceBoundaryAntipode_symm_val (P : LinePacking 3 N) (x : ContactFaceBase P)
    (u : contactFaceVertices P (contactFaceBaseAntipode P x)) :
    ((contactFaceBoundaryAntipode P x).symm u).val = liftedAntipode u.val := rfl

end LinePackings
