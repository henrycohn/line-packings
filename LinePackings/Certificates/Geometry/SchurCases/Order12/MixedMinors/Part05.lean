module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPrograms
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Cases.Order12.StressBatch2
import LinePackings.Certificates.Cases.Order12.SupportBatch28
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Checked mixed-minor stress forms
-/

public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur StressMinor
open LinePackings.Certificates.Cases.Order12

namespace Row8142

private noncomputable def row := entry tab12 8142

private def minors : MinorPrograms :=
  ⟨⟨5, 0x8a3e9dd8d8ef5000000003a251ed4048c50000007862322212f456600000010482b9162983c600000008301f0e21c8206, 22, 0xe090341e028552150050200c2607b0219500000000009494da1200000000011294241200000000009202190a0000000000c404d5c90000000001084394510000000001080394290000000001040315290000000001040223990000000000c402439900000000008402d39900000000010c811bd900000000010c411bb100000000015001019100000000010c011b91000000000148010591000000000108011d9100000000015040012100000000010c4012a10000000001084014a1000000000150000109⟩, [
    (0x85000028400800500202100600040420010140010050004004005001401000141000054, ⟨⟨0xba9432876510, 0xfff6f8ffff01, false, false⟩, 0x98317650, .pivots ⟨0xa14dce2487321003801800a000, 0⟩⟩),
    (0x85000028400800500202100600040420210140010052004004005001401000141000054, ⟨⟨0xba9432876510, 0xfff6f8ffff01, false, false⟩, 0x96318750, .pivots ⟨0xa14cdda487321004001c00a000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private def pivots : Programs :=
  ⟨⟨0, 0x0, 0, 0x0⟩, [
    ]⟩

private def hint := SupportBatch28.hints43[3]!

private theorem support_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 3) SupportBatch28.ok43 (by rfl) (by rfl)

private theorem pivots_checked : pivots.check 12 row = true := by decide +kernel

private theorem routed : SupportMask.check row hint (fun m => SupportMask.twoRegularB m ||
    ((pivots.covers m || minors.covers m) && StressBranchCheck.check row m)) = true := by
  decide +kernel

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 8142) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 8142) _ = true from hr)
  exact impossible_of_minor_programs s hw hr hg support_checked pivots minors pivots_checked minors_checked routed

end Row8142

namespace Row8329

private noncomputable def row := entry tab12 8329

private def minors : MinorPrograms :=
  ⟨⟨6, 0x8a3e9dd8d8ef500000000703823b718cd5000000003a251ed4048c50000007862322212f456600000010482b9162983c600000008301f0e21c8206, 23, 0x92aed59a00000000010c85ad3900000000010c45ad5900000000010c052d490000000001084425b10000000000c8444db1000000000084045b4100000000010843945100000000010403152900000000008403c529000000000150c20a41000000000150828a5100000000014c828c5100000000010c82a451000000000150420a390000000000c802c519000000000108411db10000000000c8413db1000000000084015b110000000001084014a1000000000150000109000000000104001209000000000084004a09⟩, [
    (0x85000028400800500202100600040420010140010050004004005001401000141000054, ⟨⟨0xba3942876510, 0xfff6f8ffffff, false, false⟩, 0xba431650, .pivots ⟨0xd2dd06b6c9b63d40801800a000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok2 8329 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 8329) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 8329) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row8329

namespace Row10568

private noncomputable def row := entry tab12 10568

private def minors : MinorPrograms :=
  ⟨⟨2, 0x158c68e5ae868bd600000008301f0fa1d0206, 2, 0x14c019db9000000000108401521⟩, [
    (0x2140000850000a100800140280040480010500010150004014005001401000141000054, ⟨⟨0xb73a42986510, 0xff6ff9ffff01, false, true⟩, 0xba987210, .shortPaths⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok7 10568 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 10568) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 10568) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row10568

namespace Row11393

private noncomputable def row := entry tab12 11393

private def minors : MinorPrograms :=
  ⟨⟨4, 0x3a250fc7d489500000078623822335458600000010482b9162983c600000000020c07c1a8205, 18, 0xa0782c120286d395006028041a077021950000000000947c43920000000000a27cc2120000000001127cba1200000000009202190a00000000010c83135100000000010c43934100000000010843954100000000010842a54100000000015001019100000000014c01039100000000010c011b91000000000108011d910000000000c8013d910000000000c4013b1100000000010c40012100000000010c000109⟩, [
    (0x850000a1000a00100200840400840500010028110040404014005001401000141000054, ⟨⟨0xa84b32976510, 0xffff5f7fff01, true, true⟩, 0xba351960, .pivots ⟨0x93dc9ea486005990802400c000, 0⟩⟩)]⟩

private theorem minors_checked : minors.check row = true := by decide +kernel

private theorem stress_checked : PosStress row :=
  stress1Chunk_sound StressBatch2.ok8 11393 (by decide)

theorem impossible {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 11393) : False := by
  obtain ⟨_, _, hr, hg⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨_, _, hw⟩ := s.exists_packedRotationMatch le_rfl hc he hm
    (show checkRotation 12 (entry tab12 11393) _ = true from hr)
  exact impossible_of_positive_minor_program s hw hr hg stress_checked minors minors_checked
    (by decide +kernel) (by decide +kernel)

end Row11393

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
