module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch2
import LinePackings.Certificates.Cases.Order12.SupportBatch71
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row13227

private noncomputable def row := entry tab12 13227

private def minors : MinorPrograms :=
  ⟨⟨2, 0x10482ba1f2943c600000008301f1121d8206, 2, 0x104011b110000000000c8402da1⟩, [
    (0x850000a100012100040840a00040280010420010540004014005001401000141000054, ⟨⟨0xb54632a98710, 0xff89ffffff01, true, true⟩, 0xba987210, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok12 13227 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 13227) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 13227) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row13227

namespace Row14805

private noncomputable def row := entry tab12 14805

private def minors : MinorPrograms :=
  ⟨⟨2, 0x1e188f83b05a5000020c07c7ad191d8207, 2, 0x840154990000000001484015a1⟩, [
    (0x281000421001008408008408010402040100a0010500004054005001401000141000054, ⟨⟨0xa93b42876510, 0xffff67ffff01, false, false⟩, 0x98765410, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok12 14805 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 14805) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 14805) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row14805

namespace Row14880

private noncomputable def row := entry tab12 14880

private def minors : MinorPrograms :=
  ⟨⟨2, 0x1e188f83b05a500000008301f1121d8206, 2, 0x840154990000000001084015a1⟩, [
    (0x8500042100110040040840801040204010420010500004054005001401000141000054, ⟨⟨0xa93b42876510, 0xffff67ffff01, false, false⟩, 0x98765410, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok12 14880 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 14880) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 14880) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row14880

namespace Row19920

private noncomputable def row := entry tab12 19920

private def minors : MinorPrograms :=
  ⟨⟨5, 0xe894815f24648e6000000807a449df3fc746000000001e188e034858500000010482ba1f2943c60000000000008301f0224, 16, 0x304808020ca030bd0060681c0a08844b8d0000000000944a438a0000000000a2480b820000000000c404cda9000000000150838ab9000000000148438bd1000000000148038ba100000000010c820a4900000000010c420a41000000000108420cc10000000001508181d100000000014c8183d100000000014c4103b10000000000c841bd310000000000c8000109⟩, [
    (0x2840000a100012100840040a00040280010400014140004014001001401000501000054, ⟨⟨0xb95a30876421, 0xfffff2f1f64f, false, false⟩, 0xa596b432, .pivots ⟨0xb8d45d6e331760058010006002, 0⟩⟩),
    (0x2840000a100012100840040a00040280010400014140004014005001401000541000054, ⟨⟨0xb95a30876421, 0xfffff2f1f64f, false, false⟩, 0xa5963b42, .pivots ⟨0xb8d45d6e33176001802c008002, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch71.hints38[0]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 0) SupportBatch71.ok38 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 19920) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 19920) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row19920

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
