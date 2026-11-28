module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch3
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row30313

private noncomputable def row := entry tab12 30313

private def minors : MinorPrograms :=
  ⟨⟨2, 0x8a3e9dd8d8ef5000000000606062320585, 2, 0x10c41ad59000000000108400241⟩, [
    (0x85000028400800500202140600040420010140014050004014001001401000501000054, ⟨⟨0xba5840976321, 0xffff32ff76ff, true, false⟩, 0xa9764321, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch3.ok0 30313 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30313) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30313) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30313

namespace Row30321

private noncomputable def row := entry tab12 30321

private def minors : MinorPrograms :=
  ⟨⟨2, 0x3a251144188c5000000000606062320585, 2, 0xc4013529000000000108000219⟩, [
    (0x12100040840000a100800140280040480010100014050004014001001401000501000054, ⟨⟨0xa65430b98721, 0x8f7b9fffffff, false, true⟩, 0xb9875210, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨6, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨6, 1000000, 705⟩], [⟨64, 1000000, 500⟩], [⟨128, 1000000, 500⟩], [⟨16, 1000000, 500⟩], [⟨32, 1000000, 500⟩]]⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch3.ok0 30321 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30321) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30321) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30321

namespace Row30326

private noncomputable def row := entry tab12 30326

private def minors : MinorPrograms :=
  ⟨⟨2, 0x231127dd01400000010482ba0728c3c6, 2, 0xc841adc100000000014c8083c9⟩, [
    (0x2140002840000a100a00140280040480010500014050004014001001401000501000054, ⟨⟨0xb85970a64321, 0xfffffff1ff4f, false, true⟩, 0xba764321, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch3.ok0 30326 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30326) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30326) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30326

namespace Row30330

private noncomputable def row := entry tab12 30330

private def minors : MinorPrograms :=
  ⟨⟨2, 0x201e8fa3b07250000000004120ae2783c5, 2, 0xc8012d210000000000c4001b11⟩, [
    (0x21400048400102100800140201040484010500014050004014001001401000501000054, ⟨⟨0xa54632b98710, 0x8ffbffffff01, true, true⟩, 0xba987210, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch3.ok0 30330 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30330) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30330) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30330

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
