module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0851

private def images : List Nat := [
  0x4c807184862a15710103090c54aa28cd86011c8552927808a88d2c3008c820469add51220a200d37328022a0811a8c74cd0a9002435f25008c408ce9aeb001188119cb9d60022902332349b84a930803410ea2a919b080408ce1220e3009253286755020122c54a6c5008ea8d30340ce200486ca8a9aa20232a34b8d3644047546959a347808c98d2b3468f011531a5868d140232634b8c2012ac33a4882dd580d336008a3c24f55102698044080d3424aa3caca464a201c6122b27808a88d2c308c05ca0e65525a8090408d263962201f24299489ccc98804545f4409543008c8a66e142a4019cb4cd921214401a8e64404538c2455b09824e1a62c01147955e022a234b0c093c0454469618d0710024365450a08200ce5d66c12204019cb9d182548c023131a3814888cc9956e40291119d32ada8332220114fa490282c0675133610cea900243612509d3200cc4c68a1224e3009153282440c0229f2a324024102351cb6808a61848ac1d30090a200d37322011a4a222906bc04538c24560d98048610069b9719090a200d57322a1218401ab074d4024902351d06ca8f011511a58690090408d463960ac48a93c676a27470d316008a3aa91011931a5c6008d251114741afa440454c6961a705b28e320402280492046aba0d0518233a655c11464573718801226c8aeae310024000482046931cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34040 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34041 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34042 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (44, 0x1161af1161b51c43a61c1d351e116a1c62941c439811426311426c1142531b1cc2190df9111c70111c5d171058171055171057171056140d331317dc1317da1317db1317d911189811188701006b0f0aff0d13790b240b0b240c0b240d0b240f0b240e091d85070d34022010022011042007042006042009042008022014022015010098)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34043 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (92, 0x1161b01c61b71c426e1c1c721e0e021c61b01c426411426411426e1c42541c1c5e190e02111c72111c5e5230451c61661c6174515e01114299111c844e61c84e427f2b17f92b17f62b17f82b17f72b35282b35252b35272b35262b359d4c0d39140d442b355d2b18391e0d741c421e2b355c2b18381c1c34111c341317f91317f71317f81317f64a0d3b131839131837131838490118470d39190d74450078433045405e011161741161661c42991c1c843628c83328c83e59161c61943d5916300fc1070d3b3b0b0c390ca72d0b9d3628c9341ace3328c9300b9d2f1ace1c61c81c427f2d0fc12b355b2b1837133528133526133527133525280b0c13355d13355b13355c260078250d4413359d220ca720024c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34044 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34045 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (32, 0x11421d1b1cdd1e1164190dfc111c3313181113181013180f190d725b0d3b13353e13353d13353c1c1cd4591da31335ac1335ab17105c17105b17105e570eb71118ce1118c50d137a1136b81136b11335951335931335941335920f0b2354158c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34046 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34047 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (80, 0x860e8c860e81860e458b0e008916f8850d95850d19861111860fc1850f4a850eca850e1c850dab850f88332bb42f3995332bac832e75811b01773917743831111ca4332bb67f3a057d0b0c6717bd6717bc631f066f1d9e690fec6910047130446f63a86f63a77a59006f63a02f5a43742bb17a59167861947759167428c867358967358867358767358663508f63508e63508d73508d63508c7140a66f44946f44936f44866f44856350776b266c6b266b6b266a6d49166d49156d49146d49136d491263507b6b26606717bb6717ba631f05690feb67358167358067357f6428c563508763508660497f5e497f5d2a19)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34048 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 3, 0, 5, 5, 2, 1] 7 6 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (1, 0x8d0b99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34049 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 5, 5, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34050 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34051 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 3, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34052 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 0, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34053 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34054 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 3, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34055 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 3, 0, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34056 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34057 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34058 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 3, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34059 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 3, 0, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34060 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34061 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34062 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 3, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0x8e15a48e15b0900f6f8e15a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34063 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34064 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34065 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34066 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34067 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34068 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34069 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34070 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34071 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34072 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 6 54 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34073 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34074 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 0, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34075 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34076 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34077 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34078 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34079 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 2, 0, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0851
