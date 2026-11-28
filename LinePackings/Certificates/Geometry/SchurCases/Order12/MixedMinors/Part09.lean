module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.SupportBatch90
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row27692

private noncomputable def row := entry tab12 27692

private def minors : MinorPrograms :=
  ⟨⟨3, 0x5837a3b898d55000000807a3e9f57606f600000000020c094210225, 15, 0x7050200c0285d00d002000280e0350430d0000000000944a4c0a000000000094480c820000000000a2480c020000000000c802cdc1000000000150c10ad1000000000150818ac100000000014c818d41000000000148410c3900000000010c0001090000000001080003090000000001040002890000000000c4001289000000000084003289⟩, [
    (0x181000420400800140204040010210400410101004048004050001005001000501000054, ⟨⟨0xb98521a76430, 0xffff4ff70ff3, true, false⟩, 0x76ab5432, .pivots ⟨0x8c3c61a21400b0028010006002, 0⟩⟩),
    (0x181000420400800140204040010210400410101004048004050005005001000541000054, ⟨⟨0xb98521a76430, 0xffff4ff70ff3, true, false⟩, 0x76a3b542, .pivots ⟨0x8c3c61a2140030058014008002, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch90.hints2[0]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 0) SupportBatch90.ok2 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 27692) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 27692) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row27692

namespace Row27695

private noncomputable def row := entry tab12 27695

private def minors : MinorPrograms :=
  ⟨⟨4, 0x2309a4510640000000058379c38d0d7500000000201e8fa7746f50000000004120c62e03e5, 6, 0x9262bc8a0000000000c8432b59000000000108421b590000000000c402cdc100000000010c418ab900000000010c4001b9⟩, [
    (0x121000408400000000804040210010400410101004000000010005005001000441000054, ⟨⟨0x9546308721, 0xffffffffff, true, true⟩, 0x875321, .shortPaths⟩),
    (0x121000408400002140804040210200480400101004048004050004000000000540000000, ⟨⟨0x9765308421, 0xffffffffff, false, false⟩, 0x864321, .shortPaths⟩),
    (0x121000408400002140804040210210480410101004048004050001005001000501000054, ⟨⟨0xb63971a85420, 0xf5ffffaff0f2, false, true⟩, 0xba985420, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨2, 1000000, 500⟩], [⟨1, 1000000, 500⟩], [⟨32, 1000000, 500⟩], [⟨64, 1000000, 500⟩], [⟨128, 1000000, 500⟩], [⟨4, 1000000, 500⟩], [⟨136, 1000000, 705⟩], [⟨80, 1000000, 705⟩]]⟩⟩),
    (0x121000408400002140804040210210480410101004048004050005005001000541000054, ⟨⟨0xb63971a85420, 0xf5ffffaff0f2, false, true⟩, 0xba985420, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨2, 1000000, 500⟩], [⟨1, 1000000, 500⟩], [⟨32, 1000000, 500⟩], [⟨64, 1000000, 500⟩], [⟨128, 1000000, 500⟩], [⟨4, 1000000, 500⟩], [⟨136, 1000000, 705⟩], [⟨80, 1000000, 705⟩]]⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch90.hints2[2]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 2) SupportBatch90.ok2 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 27695) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 27695) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row27695

namespace Row27700

private noncomputable def row := entry tab12 27700

private def minors : MinorPrograms :=
  ⟨⟨2, 0x58379c38d0d7500000000201e8fa7746f5, 2, 0x108411b59000000000108408d39⟩, [
    (0x21400028400002140a00040200210480010500004048004050001005001000501000054, ⟨⟨0xb63a71985420, 0xff4ffff9f0f2, true, true⟩, 0xba985420, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨2, 1000000, 500⟩], [⟨1, 1000000, 500⟩], [⟨32, 1000000, 500⟩], [⟨192, 1000000, 705⟩], [⟨192, 1000000, 705⟩], [⟨4, 1000000, 500⟩], [⟨24, 1000000, 705⟩], [⟨24, 1000000, 705⟩]]⟩⟩),
    (0x21400028400002140a00040200210480010500004048004050005005001000541000054, ⟨⟨0xb63a71985420, 0xff4ffff9f0f2, true, true⟩, 0xba985420, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨2, 1000000, 500⟩], [⟨1, 1000000, 500⟩], [⟨32, 1000000, 500⟩], [⟨192, 1000000, 705⟩], [⟨192, 1000000, 705⟩], [⟨4, 1000000, 500⟩], [⟨24, 1000000, 705⟩], [⟨24, 1000000, 705⟩]]⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch90.hints3[2]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 2) SupportBatch90.ok3 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 27700) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 27700) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row27700

namespace Row27936

private noncomputable def row := entry tab12 27936

private def minors : MinorPrograms :=
  ⟨⟨5, 0x8e26a1d8311b5000000807a449f77606f6000000001e188f83b05a50000000004120c62e03e500000000020c094210225, 20, 0x60801c0a0894540d00b07030140185d80d00100038160250430d0000000000944a4c0a000000000094480c820000000000a2480c0200000000010804ad59000000000150c30ad9000000000150838ac100000000014c838dc1000000000148430c39000000000148038c2100000000010c820a5100000000010c420a49000000000108420d4900000000010c4101b900000000010c000109000000000108000309000000000104000289000000000084003289⟩, [
    (0xa0400042100900040804040010210200410401004108004050001005001000501000054, ⟨⟨0xba5730986421, 0xfffff2f1f64f, true, false⟩, 0x76ba5432, .pivots ⟨0x8c3c61a21781a0028010006002, 0⟩⟩),
    (0xa0400042100900040804040010210200410401004108004050005005001000541000054, ⟨⟨0xba5730986421, 0xfffff2f1f64f, true, false⟩, 0x76ba3542, .pivots ⟨0x8c3c61a21781a0018014008002, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch90.hints30[3]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 3) SupportBatch90.ok30 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 27936) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 27936) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row27936

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
