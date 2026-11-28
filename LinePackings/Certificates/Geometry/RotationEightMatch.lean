module

public import LinePackings.Certificates.Geometry.RotationMatch
public import LinePackings.Certificates.Geometry.RotationEightFaces
public import LinePackings.Census.PackedDiskBridge.Certificates

/-! # A successful packed census match is the original eight-line match -/

public section
namespace LinePackings.Census.EightPackedRows
open PackedDisk PackedDiskBridge LinePackings.Certificates.Map

private theorem sizes : ∀ i : Fin ntab8,
    (((rotation i).faces.map (List.map Fin.val)).map startAtLeast).Nodup ∧
    ((rotation i).faces.map List.length).sum =
      2 * ((List.range 288).filter (dartB (entry tab8 i.val))).length := by
  decide +kernel

theorem match_of_packed {cap : ℕ} {r : ℝ} {S : Set (Configuration 3 8)}
    (s : SelectedPeeling 8 cap r S) (hc : 0 < coherence s.packing.val)
    (h : Matched tab8 ntab8 s.walk.length s.leaf.state) :
    ∃ w : EightCatalogueWitness, ∃ e : EightCatalogueCase,
      eightCatalogue[w.which]? = some e ∧ w.Matches e s.walk.length s.leaf.state := by
  obtain ⟨he,i,hi,hm⟩ := h
  let n : Fin ntab8 := ⟨i,hi⟩
  obtain ⟨w,hw,hM⟩ := s.exists_packedRotationMatch_of_fields (by decide) hc he hm
    (darts n) (faces n) (sizes n).1 (sizes n).2
  let v : EightCatalogueWitness := ⟨w.which,w.permutation,w.switches,w.reverse⟩
  have hi' : i < eightCatalogue.size := hi
  refine ⟨v,eightCatalogue[i],?_,?_⟩
  · change eightCatalogue[w.which]? = _
    rw [hw,Array.getElem?_eq_getElem hi']
  · exact eight_matches_iff_rotation.mpr hM

end LinePackings.Census.EightPackedRows
