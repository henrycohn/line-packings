module

public import LinePackings.Certificates.Direct.Catalogue
public import LinePackings.Certificates.Geometry.RotationPackedContacts

/-! # Real packings on the signed rows excluded by four-cycle certificates -/

public section

namespace LinePackings.DirectSubgraphs
open Census Census.PackedDisk Census.PackedDiskBridge Certificates

theorem carriesDarts_of_packedContacts {N row : ℕ} (hn : N ≤ 12)
    {X : Configuration 3 N} (H : PackedContacts X row) : CarriesDarts row X := by
  intro i j b hd
  have hj := j.isLt.trans_le hn
  have hb : b.toNat < 2 := by cases b <;> decide
  have he := H.edge _ hd
  have hh : LinePackings.Certificates.Map.hd (24*i.val+2*j.val+b.toNat) = j.val := by
    change ((24*i.val+2*j.val+b.toNat)%24)/2 = j.val
    omega
  rw [show (24*i.val+2*j.val+b.toNat)/24 = i.val by omega, hh,
    mapGram, dot3_mapCoordinates X i j, LinePackings.Certificates.Map.sgnR,
    show (24*i.val+2*j.val+b.toNat)%2 = b.toNat by omega] at he
  cases b <;> simpa only [SignedEntry, gram, Matrix.gram_apply, Bool.toNat_false, Bool.toNat_true, ite_true, one_mul,
    one_ne_zero, ite_false, neg_one_mul] using he

theorem impossible_of_packed_leaf {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    {I : ScaledIntervals.Bounds} {bank : Array (CheckedTemplate I)} {table : List ℕ}
    {batches : Array (Batch bank N table)} (s : SelectedPeeling N cap r K) (hn : N ≤ 12)
    {l : PS} {i : ℕ} (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt table s.walk.length l i)
    (hit : covered batches i = true)
    (hI : RationalBounds.Mem (ScaledIntervals.interval I) (coherence s.packing.val)) : False := by
  obtain ⟨w, _, hcongr, H, _⟩ := s.exists_packedContacts hn he hm
  exact not_carriesDarts_of_covered hit H.packing (hcongr.coherence_eq ▸ hI)
    (carriesDarts_of_packedContacts hn H)

theorem mem_of_window {b : ScaledIntervals.Bounds} {l u : ℚ} {c : ℝ}
    (hl : (ScaledIntervals.interval b).1 ≤ l) (hu : u ≤ (ScaledIntervals.interval b).2)
    (hlo : (l : ℝ) ≤ c) (hhi : c ≤ (u : ℝ)) : RationalBounds.Mem (ScaledIntervals.interval b) c :=
  ⟨(Rat.cast_le.mpr hl).trans hlo, hhi.trans (Rat.cast_le.mpr hu)⟩

end LinePackings.DirectSubgraphs
