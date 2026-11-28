module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part00
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part01
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part02
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part03
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part04
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part05
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part06
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part07
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part08
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part09
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part10
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part11
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part12
public import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors.Part13

/-! # The twelve-line rows resolved by the checked mixed-minor forms
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
open Census.PackedDisk Census.PackedDiskBridge

def indices : List ℕ := [705, 852, 1043, 1089, 1092, 1192, 1201, 1296, 1297, 1298, 1299, 1300, 1302, 1381, 1382, 1384, 1387, 1388, 1394, 1401, 8142, 8329, 10568, 11393, 11984, 12081, 12099, 12105, 12106, 12116, 12904, 12916, 13227, 14805, 14880, 19920, 27692, 27695, 27700, 27936, 29686, 30124, 30135, 30176, 30203, 30242, 30302, 30307, 30313, 30321, 30326, 30330, 30350, 30360]

theorem impossible {cap i : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l i) (hi : i ∈ indices) : False := by
  simp only [indices, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Row705.impossible s he hm
  · exact Row852.impossible s he hm
  · exact Row1043.impossible s he hm
  · exact Row1089.impossible s he hm
  · exact Row1092.impossible s he hm
  · exact Row1192.impossible s he hm
  · exact Row1201.impossible s he hm
  · exact Row1296.impossible s he hm
  · exact Row1297.impossible s he hm
  · exact Row1298.impossible s he hm
  · exact Row1299.impossible s he hm
  · exact Row1300.impossible s he hm
  · exact Row1302.impossible s he hm
  · exact Row1381.impossible s he hm
  · exact Row1382.impossible s he hm
  · exact Row1384.impossible s he hm
  · exact Row1387.impossible s he hm
  · exact Row1388.impossible s he hm
  · exact Row1394.impossible s he hm
  · exact Row1401.impossible s he hm
  · exact Row8142.impossible s he hm
  · exact Row8329.impossible s he hm
  · exact Row10568.impossible s he hm
  · exact Row11393.impossible s he hm
  · exact Row11984.impossible s he hm
  · exact Row12081.impossible s he hm
  · exact Row12099.impossible s he hm
  · exact Row12105.impossible s he hm
  · exact Row12106.impossible s he hm
  · exact Row12116.impossible s he hm
  · exact Row12904.impossible s he hm
  · exact Row12916.impossible s he hm
  · exact Row13227.impossible s he hm
  · exact Row14805.impossible s he hm
  · exact Row14880.impossible s he hm
  · exact Row19920.impossible s he hm
  · exact Row27692.impossible s he hm
  · exact Row27695.impossible s he hm
  · exact Row27700.impossible s he hm
  · exact Row27936.impossible s he hm
  · exact Row29686.impossible s he hm
  · exact Row30124.impossible s he hm
  · exact Row30135.impossible s he hm
  · exact Row30176.impossible s he hm
  · exact Row30203.impossible s he hm
  · exact Row30242.impossible s he hm
  · exact Row30302.impossible s he hm
  · exact Row30307.impossible s he hm
  · exact Row30313.impossible s he hm
  · exact Row30321.impossible s he hm
  · exact Row30326.impossible s he hm
  · exact Row30330.impossible s he hm
  · exact Row30350.impossible s he hm
  · exact Row30360.impossible s he hm

end LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
