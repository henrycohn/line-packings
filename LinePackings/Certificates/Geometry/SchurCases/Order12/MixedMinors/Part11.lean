module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch2
import LinePackings.Certificates.Cases.Order12.SupportBatch92
import LinePackings.Certificates.Cases.Order12.SupportBatch93
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row30203

private noncomputable def row := entry tab12 30203

private def minors : MinorPrograms :=
  ⟨⟨2, 0x1c0e08ecd74000000003a2520546c8e5, 4, 0x92c6a59a00000000009202190a00000000008401cdc100000000010c001329⟩, [
    (0xa0400000000802100800140000000080050400014050004011001001401000501000054, ⟨⟨0x9873216540, 0xffffffffff, false, false⟩, 0x875321, .shortPaths⟩),
    (0xa040000a100802100800140200840280010408014150004014001001401000501000054, ⟨⟨0xb43652a98710, 0xf7ffafffffff, false, false⟩, 0xba987210, .shortPaths⟩),
    (0xa040000a100802100800140200840280050408014150004015001001401000501000054, ⟨⟨0xb43652a98710, 0xf7ffafffffff, false, false⟩, 0xba987210, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch92.hints40[3]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 3) SupportBatch92.ok40 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30203) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30203) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row30203

namespace Row30242

private noncomputable def row := entry tab12 30242

private def minors : MinorPrograms :=
  ⟨⟨5, 0x542ba1f474a65000000e8944520f7c889600000000201e9d33fc7450000001818188e03485860000000000008301f0224, 33, 0x1f0203430164258c501b070103a1661a14501d09060180564584500301048160590324501b09064340661d0450130a84828067030c5010060441e14b754350090a820140474540d000000000092e0dc22000000000092941d920000000000947a940a0000000001127a438a0000000001125443b20000000000944843820000000000a24843020000000000c804bd310000000000c4043db100000000008404d5b100000000015043934100000000014c4395c100000000010c43b5c10000000001084334c1000000000108428bd1000000000108028ba1000000000104020d210000000000c4022d210000000001504100c100000000014c41024100000000010c410a410000000001484104c10000000000c84124c1000000000104010c190000000000c8000109⟩, [
    (0x281000808100810100040840200840400050028014140004015001001401000501000054, ⟨⟨0xa54b32987610, 0xff89ffffff01, true, true⟩, 0xb3a95640, .pivots ⟨0x8c5c60f0158090028018008000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok14 30242 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30242) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30242) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30242

namespace Row30302

private noncomputable def row := entry tab12 30302

private def minors : MinorPrograms :=
  ⟨⟨4, 0x158c68e626830bb6000000003a251144188c50000000004120ae2783c50000000000008301f0224, 19, 0x6020340e05a2badd010068301002b0c13d00101834120232583d0000000000a299dba200000000009494ba120000000000a2943d9200000000009248438200000000009230328200000000010c4345c900000000014c039db900000000010c03c5b90000000000c8035d390000000001084215d10000000001080215a9000000000084025d2900000000010c8101b90000000001080103910000000000c8011b910000000000c8000109⟩, [
    (0x121000440400108100800140081040404210100014052004014001001401000501000054, ⟨⟨0xb98650a74321, 0xffff3ff17f4f, false, false⟩, 0xa0856931, .pivots ⟨0xbdd5ec2e517b50030024006001, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨4, 0x158c68e626830bb60000000006060623205850000000004120ae2783c50000000000008301f0224, 22, 0x140803c0e069038c5004028401a0631c8450120883c1402b0c13d00101844160232583d0000000000a2943d920000000000a2624c0a000000000092484382000000000150839c51000000000150439c49000000000150031c3900000000014c039db900000000010c03c5b900000000010803c5390000000000c8035d3900000000010403c4b900000000010c4200c10000000001040204190000000000c4020c1900000000010c8101b90000000001080103910000000000c8011b910000000000c8000109⟩, [
    (0x121000440400108100800140081040404010100014050004014001001401000501000054, ⟨0x17b8c3961c70738730030014008000, 0x210⟩)]⟩

private def hint := SupportBatch93.hints15[0]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 0) SupportBatch93.ok15 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30302) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30302) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row30302

namespace Row30307

private noncomputable def row := entry tab12 30307

private def minors : MinorPrograms :=
  ⟨⟨4, 0x1c0e070e1c474d6600000000201e9d339c72500000010482ba0728c3c60000000000008301f0224, 21, 0x13078341002b2d1cd0030083c120263594d011080300e06b142cd0040302820055458cd0000000000a2b34daa0000000000a2aedc9a000000000112ae2c9a00000000009294cd12000000000092624c0a00000000009202190a0000000001504324d900000000010c43cb5900000000010843cd59000000000104034dc100000000010c420ac9000000000104020ca10000000000c4022ca1000000000108419cb1000000000108019c9100000000008401cb110000000000c8000109⟩, [
    (0x21400080140000a100400140480840180010108014050004014001001401000501000054, ⟨⟨0xba9321876540, 0xfff45f78ffff, false, false⟩, 0x21a87640, .pivots ⟨0xcd966c72755980038018008000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨4, 0x1c0e070e1c474d6600000000201e9d339c72500000010482ba0728c3c60000000000008301f0224, 18, 0x10068301202b2d1cd00300834140263594d0040302c1c055458cd0000000000a2b34daa0000000000a2aedc9a00000000009294cd120000000001504324d900000000010c43cb5900000000010843cd5900000000010803cd41000000000104034dc100000000010c420ac9000000000104020ca10000000000c4022ca1000000000108419cb1000000000108019c9100000000008401cb110000000000c8000109⟩, [
    (0x21400080140000a100400140480040180010100014050004014001001401000501000054, ⟨0x1a98d49e6c73640070030014008000, 0x210⟩)]⟩

private def hint := SupportBatch93.hints15[2]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 2) SupportBatch93.ok15 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30307) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30307) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row30307

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
