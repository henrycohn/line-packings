module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch2
import LinePackings.Certificates.Cases.Order12.SupportBatch44
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row11984

private noncomputable def row := entry tab12 11984

private def minors : MinorPrograms :=
  ⟨⟨2, 0x1e188e034858500000010482b9162983c6, 2, 0x10c410a410000000000c8003d91⟩, [
    (0x205000800500012100040840400840480010128010140004014005001401000141000054, ⟨⟨0xb72841a96530, 0xf56ff9afffff, true, true⟩, 0xba987210, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok10 11984 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 11984) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 11984) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row11984

namespace Row12081

private noncomputable def row := entry tab12 12081

private def minors : MinorPrograms :=
  ⟨⟨4, 0x723e1dd8d8ef50000000056319a9868bd500000010482b9162983c600000008301f0fa1d0206, 22, 0x80581c1210765a9d00b04030141075d31d000000000092e0dc22000000000094c6cb1a0000000000a2c6ca9a000000000112c6329a0000000001084323d90000000000c84353d9000000000084033dc9000000000108421ad1000000000108029ab9000000000104029d3900000000010c811bd900000000010c411bb1000000000108411db100000000010c011b910000000000c8013d91000000000104011b1100000000010c8012d10000000000c8402d210000000001500001090000000000c8002d09⟩, [
    (0x85000008500810100042800600040420010120010140004004005001401000141000054, ⟨⟨0xb84732a96510, 0xf5ffffafffff, true, true⟩, 0xa2b41870, .pivots ⟨0x9b54d8aa777b4ad0802000e000, 0⟩⟩),
    (0x85000008500810100042840600040420010120010140004014005001401000141000054, ⟨⟨0xb84732a96510, 0xf5ffffafff01, true, true⟩, 0xa2b48170, .pivots ⟨0x9b54d8aa777b4004568400e000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch44.hints25[3]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 3) SupportBatch44.ok25 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 12081) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 12081) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row12081

namespace Row12099

private noncomputable def row := entry tab12 12099

private def minors : MinorPrograms :=
  ⟨⟨4, 0x1c8f88f5de6f8e56000000003a252057c8895000000001e188e034858500000008301f0fa1d0206, 19, 0x11078301005b23acd0040303c0e0565594d0010183414024358cd0000000000a2cbdcaa000000000094c6ca9a0000000000a2c64d9a00000000009294bc9200000000009202190a00000000014c03a5c900000000010c03d5c90000000000c8035bc90000000000c4035b4900000000010c8293490000000001080294a90000000000c802b4a900000000010c810a49000000000108010c990000000000c8012499000000000150000109⟩, [
    (0x214000800500012100440840401040084010120010140004014005001401000141000054, ⟨⟨0xba9321876540, 0xfff5678fffff, false, false⟩, 0xa2718640, .pivots ⟨0xcdd66cab2f9b10040018008000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨4, 0x1c8f88f5de6f8e56000000003a252057c8895000000001e188e034858500000008301f0fa1d0206, 20, 0x403844120565594d001018401c024358cd0000000000a2cbdcaa0000000000a2c64d9a00000000009294bc9200000000014c03a5c900000000010c03d5c900000000010803d3c90000000000c8035bc900000000010403d3490000000000c4035b49000000000084033b4900000000010c8293490000000000c84234c10000000001080294a90000000000c802b4a900000000010c810a49000000000108010c990000000000c8012499000000000150000109⟩, [
    (0x214000800500012100440800401040084010120010140004004005001401000141000054, ⟨0x1972b4c66c736600b0030014008000, 0x210⟩)]⟩

private def hint := SupportBatch44.hints29[1]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 1) SupportBatch44.ok29 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 12099) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 12099) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row12099

namespace Row12105

private noncomputable def row := entry tab12 12105

private def minors : MinorPrograms :=
  ⟨⟨2, 0x723e23d718e5500000010482b9162983c6, 2, 0x10c012549000000000108001d91⟩, [
    (0x205000808500012100040840600040480010120010140004014005001401000141000054, ⟨⟨0xa94b32876510, 0xfff5ff8fffff, true, false⟩, 0xb8765410, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok10 12105 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 12105) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 12105) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row12105

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
