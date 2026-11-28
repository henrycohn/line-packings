module

public import LinePackings.Certificates.Geometry.IsolatedFace
public import LinePackings.Geometry.BoundedPeelingLeaves
public import LinePackings.Census.CatalogueRotation
import LinePackings.Geometry.Contact.ContactFaceBoundaryAntipode
import Mathlib.Data.List.Forall2

/-! # Transport of the isolated-line test through the disk and rotation match -/

public section
namespace LinePackings
open Census

private theorem contactFace_ncard_eq_of_face_eq {N : ℕ} {P : LinePacking 3 N}
    {x y : ContactFaceBase P} (h : contactFace P x = contactFace P y) :
    (contactFaceVertices P x).ncard = (contactFaceVertices P y).ncard := by
  simp only [contactFaceVertices,h]

/-- If some line is absent from the contact core, one of the faces of the
very disk that represents this packing has at least six sides. -/
theorem BoundedPeelingLeaf.exists_disk_face_six {N cap cycle : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 1/2 < coherence P.val)
    (hs : StrictContactStars P.val) (hsmall : leaf.state.nextVertex - cycle < N) :
    ∃ f ∈ leaf.state.faces, 6 ≤ f.length := by
  have hex : ∃ i : Fin N, i ∉ (projectiveContactGraph leaf.indexed.val).support := by
    by_contra! h
    rw [leaf.next_vertex_eq, Nat.add_sub_cancel_left, Set.eq_univ_of_forall h,
      Set.ncard_univ, Nat.card_fin] at hsmall
    exact hsmall.false
  obtain ⟨i,hi⟩ := hex
  let u : LiftedVertex N := (leaf.permutation.symm i,false)
  have hiso : (liftedContactGraph P.val).IsIsolated u := by
    intro v hv
    have h := (leaf.lifted_adj_iff u v).mpr hv
    have hmem := (lifted_contact_projective_adj leaf.indexed.property.1 h).mem_support_left
    exact hi (by simpa [u] using hmem)
  obtain ⟨x,_,hx⟩ := isolated_liftedPoint_in_face_interior P u hiso
  have h6 := six_le_contactFace_ncard_of_isolated P hc hs x u hiso (interior_subset hx)
  obtain ⟨faces,cover,correspond⟩ := leaf.face_representatives
  obtain ⟨y,hy,he⟩ := cover x
  have hsize : (contactFaceVertices P y).ncard = (contactFaceVertices P x).ncard := by
    rcases he with h | h
    · exact contactFace_ncard_eq_of_face_eq h
    · apply (contactFace_ncard_eq_of_face_eq h).trans
      simpa only [Nat.card_coe_set_eq] using
        (Nat.card_congr (contactFaceBoundaryAntipode P x).toEquiv).symm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hy
  let k : Fin leaf.state.faces.length := ⟨j.val,by rw [correspond.length_eq]; exact j.isLt⟩
  have hlen := (correspond.get k.isLt j.isLt).1
  refine ⟨leaf.state.faces.get k,List.get_mem ..,?_⟩
  rw [hlen,hj,hsize]
  exact h6

/-- Relabelling, rotation of a face word and simultaneous reversal all
preserve its length, including on the antipodal copy of a disk face. -/
theorem Census.RotationWitness.Matches.exists_face_of_disk_length {N cycle : ℕ}
    {w : RotationWitness N} {entry : CatalogueRotation N} {state : RawState}
    (hm : w.Matches entry cycle state) {f : List ℕ} (hf : f ∈ state.faces) :
    ∃ word ∈ entry.faces, word.length = f.length := by
  let lifted := f.map fun j => (quotient cycle j,sheet cycle j)
  let raw := lifted.map (fun v => 2*v.1 + v.2.toNat)
  have hg : lifted ∈ gluedFaceWords cycle state.faces :=
    (mem_gluedFaceWords_iff ..).mpr ⟨f,hf,Or.inl rfl⟩
  have hr : raw ∈ rawLiftedFaces cycle state := List.mem_map_of_mem hg
  have hm' := hm.2.2.2.mem_iff.mp (List.mem_map_of_mem (f := startAtLeast) hr)
  obtain ⟨mapped,hmap,he⟩ := List.mem_map.mp hm'
  obtain ⟨word,hw,rfl⟩ := List.mem_map.mp hmap
  have hstart (l : List ℕ) : (startAtLeast l).length = l.length := by
    unfold startAtLeast
    split
    · rfl
    · exact List.length_rotate ..
  have hl := congrArg List.length he
  simp only [hstart,List.length_map, raw, lifted] at hl
  exact ⟨word,hw,by cases hb : w.reverse <;> simpa [hb] using hl⟩

/-- A matched small core must contain a word of length at least six. -/
theorem BoundedPeelingLeaf.exists_rotation_face_six {N cap cycle : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 1/2 < coherence P.val)
    (hs : StrictContactStars P.val) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry cycle leaf.state) (hsmall : entry.order < N) :
    ∃ f ∈ entry.faces, 6 ≤ f.length := by
  obtain ⟨f,hf,h6⟩ := leaf.exists_disk_face_six hc hs (hm.1 ▸ hsmall)
  obtain ⟨word,hw,he⟩ := hm.exists_face_of_disk_length hf
  exact ⟨word,hw,he ▸ h6⟩

end LinePackings
