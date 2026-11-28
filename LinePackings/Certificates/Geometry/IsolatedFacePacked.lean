module

public import LinePackings.Certificates.Geometry.IsolatedFaceSelection
public import LinePackings.Certificates.Geometry.RotationDiskFacesPacking
public import LinePackings.Certificates.Geometry.RotationLaws
import LinePackings.Geometry.Contact.ContactGirth

/-! # The isolated-line certificate on a matched contact packing -/

public section
namespace LinePackings
open Census

/-- The small-face certificate on the actual leaf of the packed census.
The inverse rotation from the independently checked table audit proves
that any lifted dart has a unique successor. -/
theorem SelectedPeeling.not_isoFace_of_packedLeaf {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hlo : 7 ≤ N) (hhi : N ≤ 12)
    {l : PackedDisk.PS} {tab : List ℕ} {i inverse : ℕ}
    (he : PackedDiskBridge.SameLeaf s.leaf.state l)
    (hm : PackedDisk.LeafIsoAt tab s.walk.length l i)
    (hrot : LinePackings.Certificates.Map.Rot (PackedDisk.entry tab i) inverse) : ¬ LinePackings.Certificates.Map.IsoFace N (PackedDisk.entry tab i) := by
  intro hiso
  obtain ⟨_,_,_,hn,_,_,_,_,_⟩ := hm.exists_rotation
  have hsmall : s.leaf.state.nextVertex-s.walk.length < N := by
    simpa only [hn,he.fresh] using hiso.1
  have hc := half_lt_coherence_of_seven_le hlo s.packing.val s.packing.property.1
  obtain ⟨f,hf,h6⟩ := s.leaf.exists_disk_face_six hc s.stars hsmall
  obtain ⟨o,LT,_,_,_,_,hfaces⟩ := s.exists_packedDiskFaces hhi he hm hrot.nxt_closed
  have h5 := (hfaces f hf).1.length_le_five_of_isoFace
    (fun ⦃_ _ _⦄ hd he => hrot.step_right_unique hd he) hiso
  simp only [PackedDisk.faceDarts,List.length_ofFn] at h5
  omega

end LinePackings
