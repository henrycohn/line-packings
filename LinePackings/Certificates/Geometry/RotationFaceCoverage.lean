module

public import LinePackings.Certificates.Geometry.RotationDiskCover
public import LinePackings.Certificates.Geometry.RotationLabelling
public import LinePackings.Certificates.Geometry.RotationCatalogueFaces

/-! # Reading an arbitrary packed face on the selected geometric disk -/

public section
namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map

/-- Every primitive packed face is one of the two oriented lifts of an
actual disk face, under the same signed labelling used for the contacts. -/
theorem SelectedPeeling.packed_face_coverage {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hn : N ≤ 12) {l : PS} {t : ℕ}
    (he : SameLeaf s.leaf.state l) (L : Labelling N s.walk.length l t)
    (hclosed : ∀ d, Dart t d → Dart t (nxt t d))
    (hrev : ∀ d, Dart t d → Dart t (rev d))
    (hdet : ∀ ⦃d e e'⦄, FStep t d e → FStep t d e' → e = e') {f : List ℕ} (hf : Face t f) :
    ∃ g ∈ s.leaf.state.faces,
      (f.map tailLabel).IsRotated (List.ofFn (diskLabels L.orientation.val L.labels g)) ∨
      (f.map tailLabel).IsRotated (List.ofFn (oppositeLabels (diskLabels L.orientation.val L.labels g))) := by
  let o := L.orientation.val
  let LT := L.labels
  have ho : o ≤ 1 := by have := L.orientation.isLt; dsimp only [o]; omega
  have hlen g (hg : g ∈ s.leaf.state.faces) : g.length < 32 := by
    have := s.leaf.disk_face_length_le hg; omega
  have hsmall g (hg : g ∈ s.leaf.state.faces) v (hv : v ∈ g) : v < 32 := by
    have := s.leaf.disk_label_lt hg hv
    have := s.leaf.next_vertex_le
    have := s.length_le_order
    omega
  have hlabels g (hg : g ∈ s.leaf.state.faces) (i : Fin g.length) : labelAt LT (g.get i) < 24 := by
    obtain ⟨hp,hL⟩ := L.label (g.get i) (he.fresh ▸ s.leaf.disk_label_lt hg (List.get_mem _ _))
    change labelAt L.labels (g.get i) < 24
    rw [hL]
    have := (L.permutation ⟨_,hp⟩).isLt
    have := Bool.toNat_le ((sheet s.walk.length (g.get i)).xor (L.switches ⟨_,hp⟩))
    omega
  have hfaces g (hg : g ∈ diskDartFaces o LT s.leaf.state.faces) : Face t g := by
    obtain ⟨v,hv,hg⟩ := List.mem_flatMap.mp hg
    have hp := s.packed_faces_of_labeling hn ho he L.permutation L.switches L.label
      L.darts L.successor hclosed hv
    rcases List.mem_cons.mp hg with rfl | h
    · exact hp.1
    · obtain rfl := List.mem_singleton.mp h
      exact hp.2
  have hm (j) : Dart t j ↔ j ∈ (allSeq (s.leaf.state.faces.reverse.map packFace)).map (cornerE o LT) :=
    he.encoded ▸ L.darts j
  obtain ⟨g,hg,hrot⟩ := exists_rotated_disk_face ho hlen hsmall hlabels hm hfaces hrev hdet hf
  obtain ⟨v,hv,hg⟩ := List.mem_flatMap.mp hg
  have flip : ∀ a : Fin 24, ∀ b : Fin 2, a.val ^^^ b.val < 24 := by decide +kernel
  have hval (i : Fin v.length) : diskLabels o LT v i < 24 :=
    flip ⟨_,hlabels v hv i⟩ L.orientation
  refine ⟨v,hv,?_⟩
  rcases List.mem_cons.mp hg with rfl | h
  · exact Or.inl ((faceDarts_tailLabels hval) ▸ hrot.map tailLabel)
  · obtain rfl := List.mem_singleton.mp h
    have hop (i : Fin v.length) : oppositeLabels (diskLabels o LT v) i < 24 := flip ⟨_,hval i.rev⟩ 1
    exact Or.inr ((faceDarts_tailLabels hop) ▸ hrot.map tailLabel)

end LinePackings
