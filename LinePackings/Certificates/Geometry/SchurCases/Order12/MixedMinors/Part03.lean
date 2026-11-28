module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch0
import LinePackings.Certificates.Cases.Order12.SupportBatch4
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row1302

private noncomputable def row := entry tab12 1302

private def minors : MinorPrograms :=
  ⟨⟨3, 0x3c2b18f800a35000000807a3e9f57606f600000000020c094210225, 15, 0xd060240406a2432500504030020676d125000000000094e03522000000000094dea31a0000000000a2dea51a000000000092acc21200000000010c8293a100000000010c4293c90000000001080292310000000000c802ba3100000000014c818d4100000000014c010d210000000000c801d4210000000000c401d3a100000000010c000109⟩, [
    (0x21400002140204040010210180410101004048004050001005001000501000054, ⟨⟨0x972a8165430, 0xfffffff0ff3, true, false⟩, 0xa975321, .shortPaths⟩),
    (0x21400002140204040010210180410101004048004050005005001000541000054, ⟨⟨0x972a8165430, 0xfffffff0ff3, true, false⟩, 0xa985420, .shortPaths⟩),
    (0xa0400202140204040010210080410101004048004050001005001000501000054, ⟨⟨0x972a8165430, 0xffff56f0ff3, true, false⟩, 0xa765430, .shortPaths⟩),
    (0xa0400202140204040010210080410101004048004050005005001000541000054, ⟨⟨0x972a8165430, 0xffff56f0ff3, true, false⟩, 0xa765430, .shortPaths⟩),
    (0xa1400202140204040010210180410101004048004050001005001000501000054, ⟨⟨0x972a8165430, 0xffff56f0ff3, true, false⟩, 0x2189750, .pivots ⟨0x690b483648004801c00a000, 0⟩⟩),
    (0xa1400202140204040010210180410101004048004050005005001000541000054, ⟨⟨0x972a8165430, 0xffff56f0ff3, true, false⟩, 0x2189750, .pivots ⟨0x690b483648004801c00a000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨6, 0x160de88cd54000000003c2b18f800a35000000807a3e9f57606f60000000000078623805a40000000004120c62e03e500000000020c094210225, 49, 0x2b048404e2321a0450190f0a81c1a76d1250161585c2a0185d10d0161185c2a0285d00d0020008c2c0350430d0020088c2c0450410d000000000094e035220000000000a2dea51a000000000092c6d39a000000000092acc2120000000000927a350a0000000000944a4c0a000000000094480c820000000000a2480c02000000000112484c0200000000009202190a0000000000c4059d4100000000008405cd4100000000010c8493a100000000010c4493c90000000001084412490000000000c8443a490000000001080492310000000000c804ba310000000000840424b1000000000150c30ad1000000000150838ac100000000014c838d4100000000014c438d39000000000148430c390000000000c843543900000000014c030d21000000000148038c210000000000c803d4210000000000c403d3a10000000000c8420a4900000000008402249900000000010c8101c10000000001084104390000000001080104110000000000c8011c110000000001040103910000000000c4011b9100000000008401439100000000010c0001090000000001080003090000000001040002890000000000c4001289000000000084003289⟩, [
    (0x21000002140204040010210180010000000048004050001005001000101000054, ⟨0x421a30b8040018008012001, 0x210⟩),
    (0x21000002140204040010210180010000000048004050005005001000141000054, ⟨0x60870110868828010000009, 0x210⟩),
    (0xa0400202100204040010210080410101004048004010005005001000541000054, ⟨0xd0b60674874920040014008000, 0x210⟩),
    (0xa1000200100204040010210100010000000048004010005005001000141000054, ⟨0x520ae478210030000010005, 0x210⟩),
    (0xa1400200100204040010210100410101004048004010005005001000541000054, ⟨0xa41520620d2130038014000009, 0x210⟩),
    (0xa1000200140204040010210100010000000048004050001005001000101000054, ⟨0x491ee41109003000c00a001, 0x210⟩),
    (0xa1000200140204040010210100010000000048004050005005001000141000054, ⟨0x5e87151a420038010000005, 0x210⟩),
    (0xa1400200140204040010210100410101004048004050001005001000501000054, ⟨0xbd0e2a74851060040014008000, 0x210⟩),
    (0xa1400200140204040010210100410101004048004050005005001000541000054, ⟨0xbd0e2a74851060040014008000, 0x210⟩),
    (0xa1000202100204040010210180010000000048004010005005001000141000054, ⟨0x684b031a430038014008000, 0x210⟩),
    (0xa1400202100204040010210180410101004048004010005005001000541000054, ⟨0xd0b60674874920040014008000, 0x210⟩),
    (0xa1000202140204040010210180010000000048004050001005001000101000054, ⟨0x421a30b804004800c004001, 0x210⟩),
    (0xa1000202140204040010210180010000000048004050005005001000141000054, ⟨0x60870110868848014008000, 0x210⟩)]⟩

private def hint := SupportBatch4.hints26[2]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 2) SupportBatch4.ok26 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1302) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1302) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row1302

namespace Row1381

private noncomputable def row := entry tab12 1381

private def minors : MinorPrograms :=
  ⟨⟨1, 0x158c6885ac808bb6, 2, 0x9230328200000000010c404549⟩, [
    (0x21400008500200140081040104210140014052004014001001401000501000054, ⟨⟨0xa9865074321, 0xfff3ff17f4f, false, false⟩, 0xa987210, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨4, 0x158c6885ac808bb60000000006060623205850000000004120ae2783c50000000000008301f0224, 20, 0x12070340e069038c500402838180631c845010078341002a0c13d0010183c120232503d0000000000a2943d120000000000a2624c0a000000000092484382000000000150439c4900000000010c434549000000000150031c3900000000014c039d3900000000010c03c53900000000010403c4b900000000010c4200c10000000001040204190000000000c4020c1900000000010c8101b90000000001080103910000000000c8011b910000000000c8000109⟩, [
    (0x21400008500200140081040104010140014050004014001001401000501000054, ⟨0xcc3e1cb0e38730028018008000, 0x210⟩)]⟩

private def hint := SupportBatch4.hints32[3]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 3) SupportBatch4.ok32 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1381) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1381) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row1381

namespace Row1382

private noncomputable def row := entry tab12 1382

private def minors : MinorPrograms :=
  ⟨⟨2, 0x5631a216b0b3500000010482ba0728c3c6, 2, 0xc841452900000000014c8083c9⟩, [
    (0x2140000a100200140080840180010108014050004014001001401000501000054, ⟨⟨0xa8597064321, 0xffffff1ff4f, false, true⟩, 0xa764321, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch0.ok6 1382 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1382) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1382) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row1382

namespace Row1384

private noncomputable def row := entry tab12 1384

private def minors : MinorPrograms :=
  ⟨⟨1, 0x807a3e9dd39c726, 2, 0x9248438200000000010c402d49⟩, [
    (0x2840000a1002021402800400a0010100014050004014001001401000501000054, ⟨⟨0xa9587064321, 0xffff2f1f64f, false, false⟩, 0xa764321, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch0.ok6 1384 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1384) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1384) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row1384

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
