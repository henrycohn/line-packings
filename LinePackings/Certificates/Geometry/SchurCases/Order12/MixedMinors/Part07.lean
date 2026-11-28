module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch2
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row12106

private noncomputable def row := entry tab12 12106

private def minors : MinorPrograms :=
  ⟨⟨2, 0x723e1dd8d8ef500000010482b9162983c6, 2, 0x10c012549000000000108001d91⟩, [
    (0x85000008500812100040840600040480010120010140004014005001401000141000054, ⟨⟨0xa94b32876510, 0xfff5ff8fffff, true, false⟩, 0xb8765410, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok10 12106 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 12106) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 12106) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row12106

namespace Row12116

private noncomputable def row := entry tab12 12116

private def minors : MinorPrograms :=
  ⟨⟨1, 0x723e23d718e55, 2, 0x9202190a0000000000c800d5c9⟩, [
    (0x205000800500012100040840401040484010120010140004014005001401000141000054, ⟨⟨0xba9321876540, 0xfff5ff8fffff, false, false⟩, 0xba987210, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok11 12116 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 12116) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 12116) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row12116

namespace Row12904

private noncomputable def row := entry tab12 12904

private def minors : MinorPrograms :=
  ⟨⟨4, 0xe894815f24648e6000000001e188e034858500000010482ba1f2943c600000000020c07c1a8205, 14, 0xc0482c0a0353d8cd004010240c0381a9cd000000000092c6cd9a0000000000946a54aa0000000000a2622c8a00000000011262548a00000000014c0394a90000000000c8034c290000000000c403cda9000000000108420cc1000000000108020c99000000000084024c190000000001508181d100000000010c000109⟩, [
    (0x2840000a100012100840040a00040280010400110140404014005001401000141000054, ⟨⟨0xb95a30876421, 0xfffff2f1f64f, false, false⟩, 0x32b48760, .pivots ⟨0xac9d64b236004004001c00c000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok11 12904 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 12904) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 12904) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row12904

namespace Row12916

private noncomputable def row := entry tab12 12916

private def minors : MinorPrograms :=
  ⟨⟨6, 0x1d08044906400000000723e1dd6f8e55000000e894815f24648e6000000001e188e03485850000000004120ae2783c500000000020c07c1a8205, 22, 0x14078401608a23acd0070483c140865d14d012070440a0353d8cd004010380c0381a9cd000000000092c6cd9a00000000009294bc920000000000946a54aa0000000000a2622c8a00000000011262548a0000000000c40525d10000000000c804d3c90000000000c404d349000000000150c3934900000000014c0394a900000000010c03b4a90000000000c8034c290000000000c403cda9000000000108420cc1000000000108020c99000000000084024c190000000000c4011b1100000000010c000109⟩, [
    (0x120400408100012100840040201040084010400110140404014005001401000141000054, ⟨⟨0xba4632987510, 0xff89ffffff01, true, false⟩, 0x32b74860, .pivots ⟨0xac9d64b237597002002000c000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok11 12916 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 12916) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 12916) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row12916

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
