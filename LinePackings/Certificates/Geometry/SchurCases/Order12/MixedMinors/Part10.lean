module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch2
import LinePackings.Certificates.Cases.Order12.SupportBatch92
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row29686

private noncomputable def row := entry tab12 29686

private def minors : MinorPrograms :=
  ⟨⟨2, 0xf0ac87ca54000000807a44a0f7c8716, 2, 0xc84193d100000000014c808dc9⟩, [
    (0x28040080a040810040040210200210200410401004028004140001015001000501000054, ⟨⟨0xa72b91865430, 0xfffff56f0ff3, true, false⟩, 0xb8765430, .shortPaths⟩),
    (0x28040080a040810040040210200210200410401004028004140005015001000541000054, ⟨⟨0xa72b91865430, 0xfffff56f0ff3, true, false⟩, 0xb8765430, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨4, 0x168f68f4ef4000000807a44a0f7c8716000000001e189d13fc5c500000000020c094210225, 31, 0xb07018300894540d0060282c3007a44b8d0020005c2603504b0d0020085c260450490d0000000000931254aa00000000009262438a0000000000944a548a0000000000a2480c8200000000009202190a0000000000c4039dc900000000008403d5c9000000000150828ac900000000014c828dc900000000010c82adc9000000000150428ac100000000014c428dc1000000000148420cc1000000000108422cc100000000014c020da1000000000148028ca100000000010802aca10000000000c802dca1000000000144028c2100000000010c818a3900000000010c410a51000000000108418bd100000000010c0001090000000001080003090000000001040002890000000000c4001289000000000084003289⟩, [
    (0x28040080a000810040040210200210200410401004028004040004015000000540000000, ⟨0x8c34656290009002000c002002, 0x210⟩),
    (0x28040080a000810040040210200210200410401004028004040005015001000541000054, ⟨0x11988c9465e32d2130050014008000, 0x210⟩),
    (0x28040080a040810040040210200210200410401004028004140004015000000540000000, ⟨0xacbe54e30d195cd90028002000, 0x210⟩)]⟩

private def hint := SupportBatch92.hints17[1]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 1) SupportBatch92.ok17 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 29686) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 29686) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row29686

namespace Row30124

private noncomputable def row := entry tab12 30124

private def minors : MinorPrograms :=
  ⟨⟨3, 0x703823b718cd50000606062322212f45670000000000008301f0224, 14, 0xc058240c03b1c9c50020282c0e034358c500000000009496dc1a0000000000a2949c12000000000092624c0a0000000000c8424db100000000010802a5c10000000000c802cdc1000000000150c10a410000000001948180d100000000014c010c1900000000010c0124190000000000c801c5190000000000c8000109⟩, [
    (0x85000028400800500202100600040420050140014050004005001001401000501000054, ⟨⟨0xb96a10875432, 0xfff4ff28f5ff, false, true⟩, 0xa9165740, .pivots ⟨0xc1d60e7062006002801c008000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok13 30124 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30124) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30124) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30124

namespace Row30135

private noncomputable def row := entry tab12 30135

private def minors : MinorPrograms :=
  ⟨⟨4, 0x3a251ed4648e500000000201e8fa3b07250000606062322392fc5670000000000008301f0224, 12, 0x6038101205a45c8d0000000000947a158a0000000001127a5d0a0000000000c40335a9000000000108420d49000000000108020d21000000000104020ca1000000000150818a5900000000014c818c59000000000190410239000000000148018d990000000000c8000109⟩, [
    (0x28400048400102100802100a000400a0050500014050004005001001401000501000054, ⟨⟨0xb65740a98321, 0xf9afffffffff, true, true⟩, 0x93865740, .pivots ⟨0x8dcec4e370006002801c008000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok14 30135 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30135) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30135) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30135

namespace Row30176

private noncomputable def row := entry tab12 30176

private def minors : MinorPrograms :=
  ⟨⟨1, 0x3a251144188c5, 2, 0x92c6a51a0000000001080015a9⟩, [
    (0x181000420400808100200140080840400050108014050004015001001401000501000054, ⟨⟨0xa43b52987610, 0xff7f9fffff01, false, false⟩, 0xa9876210, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨6, 1000000, 705⟩], [⟨1, 1000000, 500⟩], [⟨9, 1000000, 705⟩], [⟨4, 1000000, 500⟩], [⟨64, 1000000, 500⟩], [⟨128, 1000000, 500⟩], [⟨16, 1000000, 500⟩], [⟨32, 1000000, 500⟩]]⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok14 30176 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30176) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30176) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30176

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
