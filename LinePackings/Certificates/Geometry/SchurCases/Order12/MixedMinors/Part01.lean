module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.SupportBatch4
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row1092

private noncomputable def row := entry tab12 1092

private def minors : MinorPrograms :=
  ⟨⟨5, 0x58379c3870d55000000003c2b18f800a35000000807a3e9f57606f60000000004120c62e03e50000000000008301f0224, 24, 0x15070482c0282b00d011080540e12a2430d00100038100250410d00000000009494cd120000000000947c35120000000000947a130a0000000000a27a150a0000000001127a350a000000000094480c820000000000a2480c02000000000112484c02000000000108441b510000000000c8444b5100000000008404354100000000010c4393c9000000000150828ac100000000014c828d4100000000010c42ad39000000000148420c390000000001084104390000000001080104110000000000c80001090000000000c4000289000000000084001289⟩, [
    (0x21400002140204040010210180010100014048004050001005401000501000054, ⟨⟨0xa7598064321, 0xffff2f1f64f, false, true⟩, 0x9876510, .shortPaths⟩),
    (0x21400002140204040010210180010100014048004050005005401000541000054, ⟨⟨0xa9287165430, 0xfffffff0ff3, false, false⟩, 0x9876510, .shortPaths⟩),
    (0x21400002140204040010210180410101004048004050001005001000501000054, ⟨⟨0x972a8165430, 0xfffffff0ff3, true, false⟩, 0xa975321, .shortPaths⟩),
    (0x21400002140204040010210180410101004048004050005005001000541000054, ⟨⟨0x972a8165430, 0xfffffff0ff3, true, false⟩, 0xa985420, .shortPaths⟩),
    (0x21400002140204040010210180410101014048004050001005401000501000054, ⟨⟨0x972a8165430, 0xfffffff0ff3, true, false⟩, 0x7653a40, .pivots ⟨0x421e20d105b518028008000, 0⟩⟩),
    (0x21400002140204040010210180410101014048004050005005401000541000054, ⟨⟨0x972a8165430, 0xfffffff0ff3, true, false⟩, 0x7653a40, .pivots ⟨0x421e20d105b518028008000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨4, 0x3c2b18f800a35000000807a3e9f57606f60000000004120c62e03e50000000000008301f0224, 47, 0x2710094520282b00d027030304c2021a04502b0f088261061cabd00a080503c0b5430bd01a0d874141940b9ad0241189c2225a2430d02710090220282d00d00100080240250410d000000000092acc2120000000000947a130a0000000000a27a150a0000000001127a350a00000000009262bc8a000000000094480c820000000000a2480c02000000000112484c020000000001123a3b2a0000000000a2303a820000000001123032820000000001121e2a1a000000000094182a020000000000a218298200000000009202190a00000000010c8393a100000000010c4393c90000000001084312490000000000c803ba310000000000c403bcb1000000000150828ac100000000014c828d41000000000150428ab900000000010c42ad39000000000148420c39000000000108422c39000000000148028c21000000000144028ba100000000010402aba100000000010c8101c10000000001084104390000000000c8411c390000000001080104110000000000c8011c110000000001040103910000000000840143910000000000c80001090000000000c4000289000000000084001289⟩, [
    (0x21400002140204040010210180010100014048004050004005400000540000000, ⟨0x55d6ea5053004001c002000, 0x210⟩),
    (0x21400002140204040010210180400101010048004050001004401000101000054, ⟨0xbac5d42215804003000c004001, 0x210⟩),
    (0x21400002140204040010210180400101010048004050005004401000141000054, ⟨0xc10e02610f10a8830014008000, 0x210⟩),
    (0x21400002140204040010210180400101014048004050001004401000501000054, ⟨0xbacdd4eea38720040018008000, 0x210⟩),
    (0x21400002140204040010210180400101014048004050004004400000540000000, ⟨0x5d62ea57530038014000001, 0x210⟩),
    (0x21400002140204040010210180400101014048004050005004401000541000054, ⟨0xbacdd4eea38720040018008000, 0x210⟩),
    (0x21400002140204040010210180410101010048004050001005401000101000054, ⟨0x9245c822151060038014006001, 0x210⟩),
    (0x21400002140204040010210180410101010048004050005005401000141000054, ⟨0xc10e02610f10a8830014008000, 0x210⟩),
    (0x21400002140204040010210180410101014048004050004005400000540000000, ⟨0x55d6ea5053004001c002000, 0x210⟩)]⟩

private def hint := SupportBatch4.hints0[2]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 2) SupportBatch4.ok0 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1092) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1092) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row1092

namespace Row1192

private noncomputable def row := entry tab12 1192

private def minors : MinorPrograms :=
  ⟨⟨3, 0x58199b9870d55000000104831a092ec3e60000000830250fc230226, 13, 0xa262b98a00000000011262b18a00000000009202190a0000000000c402a5410000000001484184b9000000000108419cb9000000000150010191000000000148018491000000000144010391000000000150c001310000000001508001510000000001500001090000000000c8003509⟩, [
    (0x2140002840028004008021010021014000400a044010101005001000501000054, ⟨⟨0xa8497065321, 0xffff21ff65f, true, true⟩, 0x8765321, .shortPaths⟩),
    (0x2140002840028004008021010021014000400a044010105005001000541000054, ⟨⟨0x973a6185420, 0xffffffff0f2, true, true⟩, 0xa924850, .pivots ⟨0x40aa053132002002000a000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨4, 0x58199b9870d5500000000201e8e276c6f5000000104831a092ec3e60000000830250fc230226, 21, 0xa0282c121086d39d007078200c0075cb0d000000000092c6549a0000000000927a548a000000000112663b1a000000000094623b0a0000000000a262b98a00000000011262b18a00000000009202190a000000000108431b51000000000108039b41000000000104039d4100000000010c820ac900000000010c428ab9000000000108428cb900000000010c411c39000000000108419cb9000000000104011b910000000001500001090000000000c80035090000000000c4003289⟩, [
    (0x2140002840028004008021010021014000400a004010005005001000541000054, ⟨0xd0b584ec2f1320040014008000, 0x210⟩),
    (0x2140002840028004008021010021014000400a040010105005001000441000054, ⟨0xc9bcdca6ed3710040014008000, 0x210⟩)]⟩

private def hint := SupportBatch4.hints10[2]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 2) SupportBatch4.ok10 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1192) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1192) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row1192

namespace Row1201

private noncomputable def row := entry tab12 1201

private def minors : MinorPrograms :=
  ⟨⟨3, 0x8a3e9f5760e750000000058199b9870d550000000830250fc230226, 13, 0x600014080aa3c0b500000000009462cb0a00000000011262b18a0000000001124824020000000000c802d4490000000000c402d3c9000000000108411b51000000000108019b4100000000008401354100000000015000010900000000014c00030900000000010c0013090000000000c8003509⟩, [
    (0x21400008500204040090010100210140004042040010105005001000441000054, ⟨⟨0xa9861075432, 0xfff2ff347ff, false, false⟩, 0x8765410, .shortPaths⟩),
    (0x21400008500204040090010100210140004042044010101005001000501000054, ⟨⟨0xa9784065321, 0xffff21ff65f, true, false⟩, 0x9865321, .shortPaths⟩),
    (0x21400008500204040090010100210140004042044010105005001000541000054, ⟨⟨0xa9861075432, 0xfff2ff347ff, false, false⟩, 0xa284750, .pivots ⟨0x45aac25618002001c00a000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨2, 0x58199b9870d550000000830250fc230226, 14, 0x200820180360410d006000140809a3c0b50000000000927a548a00000000009462cb0a00000000011262b18a0000000000a2480c0200000000009202190a000000000108411b51000000000108019b4100000000008401354100000000015000010900000000014c00030900000000010c0013090000000000c8003509⟩, [
    (0x21400008500204040090010100210140004042004010005005001000541000054, ⟨0xd0b5862c252130038014008000, 0x210⟩)]⟩

private def hint := SupportBatch4.hints12[0]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 0) SupportBatch4.ok12 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1201) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1201) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row1201

namespace Row1296

private noncomputable def row := entry tab12 1296

private def minors : MinorPrograms :=
  ⟨⟨2, 0x21cfa7d5d840000000058379c3870d55, 4, 0x9262bc8a000000000112484c020000000000c801ad39000000000108401b51⟩, [
    (0x21400002140204040010a10180010108004048004050001005001000501000054, ⟨⟨0xa7598064321, 0xffff2fff6ff, false, true⟩, 0x8654321, .shortPaths⟩),
    (0x21400002140204040010a10180010108004048004050005005001000541000054, ⟨⟨0xa6397185420, 0xffffffff0f2, false, true⟩, 0xa985420, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch4.hints25[0]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 0) SupportBatch4.ok25 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1296) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1296) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row1296

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
