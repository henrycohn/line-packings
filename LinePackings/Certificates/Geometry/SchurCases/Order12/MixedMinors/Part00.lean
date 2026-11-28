module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch0
import LinePackings.Certificates.Cases.Order12.SupportBatch3
import LinePackings.Certificates.Cases.Order12.SupportBatch4
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row705

private noncomputable def row := entry tab12 705

private def minors : MinorPrograms :=
  ⟨⟨2, 0x1e188e034858500000008301f0fa1d0206, 2, 0x84014c19000000000108401521⟩, [
    (0x8500012100040840201040084010120010140004014005001401000141000054, ⟨⟨0x983a4276510, 0xfff67ffff01, false, false⟩, 0x8765410, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch0.ok5 705 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 705) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 705) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row705

namespace Row852

private noncomputable def row := entry tab12 852

private def minors : MinorPrograms :=
  ⟨⟨3, 0x58379ab868d550000000004120c62e03e500000008301f0fa1d0206, 11, 0x401808120570219500000000009494ba1200000000011294249200000000009202190a0000000000c402cd4100000000010c0101910000000001040103910000000000c4011b91000000000150400121000000000108401521000000000150000109⟩, [
    (0x20500002840204040011010084200180010102004050005004401000141000054, ⟨⟨0xa9843276510, 0xfff67ffff01, false, false⟩, 0x9875410, .shortPaths⟩),
    (0x20500002840204040011010084210180010102004050005005401000141000054, ⟨⟨0xa9843276510, 0xfff67ffff01, false, false⟩, 0x9875410, .shortPaths⟩),
    (0x2050000284020404001121008420018001010a004050005004401000141000054, ⟨⟨0xa9843276510, 0xfff67ffff01, false, false⟩, 0xa986210, .shortPaths⟩),
    (0x2050000284020404001121008421018001010a004050005005401000141000054, ⟨⟨0xa9843276510, 0xfff67ffff01, false, false⟩, 0xa361850, .pivots ⟨0x50aa486006990802000a000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨6, 0x1bcf87d5d840000000058379ab868d5500000000000e8948148b4000000001e189b93945a50000000004120c62e03e500000008301f0fa1d0206, 35, 0x5020083c07702195000000000092de329a000000000092c6d39a000000000094acc21200000000009494ba120000000001129424920000000000a262d30a000000000112623b0a00000000009202190a0000000000c405243900000000008405543900000000010c849ca900000000010c449cd1000000000108441ad100000000010c041cc1000000000108049ac1000000000104049d410000000000c843934900000000008403b4a9000000000108428b490000000000c842a349000000000108028b190000000000c802a319000000000104020c990000000000c402249900000000008402b4990000000000c8411c3900000000010c0101910000000000c8011c110000000001040103910000000000c4011b91000000000084014391000000000150400121000000000108401521000000000150000109⟩, [
    (0x2050000284020404001021008021018001010a004050005005401000141000054, ⟨0x924c922487321003801800a000, 0x210⟩),
    (0x20500002840204040011000084210180010102004050005001401000141000054, ⟨0x9b0e4eb2c55380048010000007, 0x210⟩),
    (0x20500002840204040011200084010180010108004050005001401000141000054, ⟨0x9b0e4eac2f9620048020008000, 0x210⟩),
    (0x20500002840204040011210084000180010108004050005004401000141000054, ⟨0x9b960e70e93210040014000006, 0x210⟩),
    (0x20500002840204040011210084010180010108004050005005401000141000054, ⟨0x9b960e70e9321004001800a000, 0x210⟩),
    (0x2050000284020404001120008421018001010a004050005001401000141000054, ⟨0x9b24e632c5321005002400e000, 0x210⟩)]⟩

private def hint := SupportBatch3.hints9[3]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 3) SupportBatch3.ok9 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 852) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 852) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row852

namespace Row1043

private noncomputable def row := entry tab12 1043

private def minors : MinorPrograms :=
  ⟨⟨2, 0x3a2520540c8c5000000807a3e9f57606f6, 2, 0x1084194d1000000000148400c39⟩, [
    (0xa040020204020404001021008021010001400a004050001005401000501000054, ⟨⟨0xa9287165430, 0xffff4f60ff3, false, false⟩, 0x9876510, .shortPaths⟩),
    (0xa040020204020404001021008021010001400a004050005005401000541000054, ⟨⟨0xa9287165430, 0xffff4f60ff3, false, false⟩, 0x9876510, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨1, 0x807a3e9f57606f6, 10, 0x40281c000340b9ad0000000001123a3b2a0000000000a2303a820000000001123032820000000001121e2a1a000000000094182a020000000000a218298200000000009202190a00000000010c40ad3900000000010400aba1⟩, [
    (0xa040020204020404001021008021010001400a004050004005400000540000000, ⟨0x55d6ea5053004001c002000, 0x210⟩)]⟩

private def hint := SupportBatch3.hints44[1]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 1) SupportBatch3.ok44 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1043) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1043) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row1043

namespace Row1089

private noncomputable def row := entry tab12 1089

private def minors : MinorPrograms :=
  ⟨⟨1, 0x807a3e9f57606f6, 4, 0x9294cd12000000000112484c0200000000010c40ad39000000000148400c39⟩, [
    (0x21400002140204040010210180010100014048004050001005401000501000054, ⟨⟨0xa7598064321, 0xffff2f1f64f, false, true⟩, 0x9876510, .shortPaths⟩),
    (0x21400002140204040010210180010100014048004050005005401000541000054, ⟨⟨0xa9287165430, 0xfffffff0ff3, false, false⟩, 0x9876510, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨1, 0x807a3e9f57606f6, 10, 0x40281c000340b9ad0000000001123a3b2a0000000000a2303a820000000001123032820000000001121e2a1a000000000094182a020000000000a218298200000000009202190a00000000010c40ad3900000000010400aba1⟩, [
    (0x21400002140204040010210180010100014048004050004005400000540000000, ⟨0x55d6ea5053004001c002000, 0x210⟩)]⟩

private def hint := SupportBatch4.hints0[0]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 0) SupportBatch4.ok0 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 1089) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 1089) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row1089

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
