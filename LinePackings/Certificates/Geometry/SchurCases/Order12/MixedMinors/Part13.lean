module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch3
import LinePackings.Certificates.Cases.Order12.SupportBatch93
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row30350

private noncomputable def row := entry tab12 30350

private def minors : MinorPrograms :=
  ⟨⟨2, 0x807a449df3fc7460000001818188e0348586, 2, 0x10c412dd1000000000148000499⟩, [
    (0x2840000a100012100840040a00040280010400014140004014001001401000501000054, ⟨⟨0xba5930876421, 0xfffff2f1f64f, false, false⟩, 0xa9875210, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨6, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨6, 1000000, 705⟩], [⟨128, 1000000, 500⟩], [⟨64, 1000000, 500⟩], [⟨32, 1000000, 500⟩], [⟨16, 1000000, 500⟩]]⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch3.ok0 30350 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30350) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30350) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row30350

namespace Row30360

private noncomputable def row := entry tab12 30360

private def minors : MinorPrograms :=
  ⟨⟨3, 0x1b4f8775be40000000000160de8ecd74000000003a251147dc895, 8, 0x92dea59a0000000000a2c65d1a000000000092aed31a0000000000927a940a0000000000840253b10000000000c8419cd900000000008401cdc10000000000c400b429⟩, [
    (0x28100000000200840201040004210020014102004014001001401000501000054, ⟨⟨0x9638217540, 0xffffffffff, false, true⟩, 0x874321, .shortPaths⟩),
    (0xa1000000000800140800840000000400210020014042004050001001401000501000054, ⟨⟨0x9437218650, 0xffffffffff, false, false⟩, 0x876321, .shortPaths⟩),
    (0xa1000028100800140a00040201040404200000000142000054000000000000000000000, ⟨⟨0x75463210, 0xffffffff, false, false⟩, 0x4210, .shortPaths⟩),
    (0xa1000028100800140a00800201040404010020014140004044001001401000501000054, ⟨⟨0xba3821976540, 0xff4f67f9ffff, false, false⟩, 0xba975210, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨6, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨6, 1000000, 705⟩], [⟨64, 1000000, 500⟩], [⟨128, 1000000, 500⟩], [⟨16, 1000000, 500⟩], [⟨32, 1000000, 500⟩]]⟩⟩),
    (0xa1000028100800140a00840201040404010020014140004054001001401000501000054, ⟨⟨0x865b93a74210, 0xf7ffaffff0f2, false, false⟩, 0xba975210, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨6, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨6, 1000000, 705⟩], [⟨64, 1000000, 500⟩], [⟨128, 1000000, 500⟩], [⟨16, 1000000, 500⟩], [⟨32, 1000000, 500⟩]]⟩⟩),
    (0xa1000028100800140a00800201040404210020014142004044001001401000501000054, ⟨⟨0xba3821976540, 0xff4f67f9ffff, false, false⟩, 0xba975210, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨6, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨6, 1000000, 705⟩], [⟨64, 1000000, 500⟩], [⟨128, 1000000, 500⟩], [⟨16, 1000000, 500⟩], [⟨32, 1000000, 500⟩]]⟩⟩),
    (0xa1000028100800140a00840201040404210020014142004054001001401000501000054, ⟨⟨0x865b93a74210, 0xf7ffaffff0f2, false, false⟩, 0xba975210, .scaled ⟨[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000], [[⟨6, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨9, 1000000, 705⟩], [⟨6, 1000000, 705⟩], [⟨64, 1000000, 500⟩], [⟨128, 1000000, 500⟩], [⟨16, 1000000, 500⟩], [⟨32, 1000000, 500⟩]]⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨7, 0x1c9b98d0ef400000000001b4f8775be40000000000160de8ecd740000000000158c6884bd40000000006060623805a50000000004120ae2783c50000000000008301f0224, 15, 0x927a940a0000000000a26dcd32000000000112564c3a0000000000c806a3490000000000840635c90000000000c805a5310000000000c40523b10000000000c8041cc100000000008404cdc10000000000c8439c510000000000c8031c390000000000840224990000000001040103110000000000c8000109000000000084001289⟩, [
    (0xa1000028100800140a00000201040404000000000140000044000000000000000000000, ⟨0x1983c1b0008002000, 0x510⟩),
    (0xa1000028100800140a00040201040404000000000140000054000000000000000000000, ⟨0x1983c1b0000004001, 0x510⟩),
    (0x840000000000210020014002004010001001401000501000054, ⟨0x121090bc818008003, 0x210⟩),
    (0xa1000028100800140a00000201040404200000000142000044000000000000000000000, ⟨0x1966b218004008000, 0x510⟩)]⟩

private def hint := SupportBatch93.hints24[2]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 2) SupportBatch93.ok24 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 30360) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 30360) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row30360

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
