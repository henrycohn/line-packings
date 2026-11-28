module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0621

private def images : List Nat := [
  0x4892880838cc1214401a7163e2b1a5f201187930697400451e4f011501a5861220a2026e3324c1a5f0011470122e40a4c32c725a62e200cd6194400a7043c407c1046494703c8a84c676a0ed8be4a1008983c0454869618cc408049c54f70a2c3024a225f1011521a5865b8698c80461c407c90464547989ec3020a2262c1a5f201147730698c80451c0c1a5f00114733880121b382848200ce5c64c138803313192851200cc4be4a04446648ab720d11008a7b64833402449f1510d0200486be4a70a6c3022922c483008a7c64c121860126f544cc408048bd52129c60122964d51011921a5c671a081026c2280f011501a586]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24840 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 3, 0, 1, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24841 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 4, 5, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24842 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24843 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 1, 4, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24844 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 4, 5, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24845 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24846 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24847 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 4, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24848 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24849 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24850 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24851 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24852 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24853 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24854 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (34, 0x10f827c9a038d04021f0010f846822230045970250b812e5c096284ef93525810f7c087b010603912b887acd815b7c043de821ebc10f7e087b11a0cc821ef010f5c2c0941055e873ad829f7414fb3043dd81c3d80e1ea070f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24855 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (51, 0x3419a04180815b8e043f5821fb010fd420abc56718821fa598272cc1366609ab304999824acc121562632b131d58984bc6145e309a717ad38bd49c5ed4e2f63031fd78c66acce8043f6af18016859ab42cb5a161ad0afd68580ac40656201ab101d6858cac400561fea80410b81349c5e90387ca50061181e68c0f0460792303c5181fa870e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24856 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (55, 0x3b280c4119aace3276500b304e99826ecc12766091ab132158992cc11f5626233047528042940204a00fa5003128016940104a0152b38cd98244ac4ca4a00f3b3ac5e1c5eacce6765012b338d6859cb42cc5a1622d0b0568584ac4045a163ab1009587fcb42cf4607ca303d9181f08c0f74607aa30401181fc8c0ff46080a303ed280528c0fa7007e021a05b00dc870e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24857 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24858 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (33, 0x12807c6608a3304619821f2439d6609db304e198250cc11e820014100220801d0400582001ca02c998226cc11766087490e72080010400482006c703ae10223141118a08842043210220fc0017e0024100060800efc00d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24859 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 5, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24860 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24861 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24862 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24863 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24864 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24865 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24866 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24867 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24868 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 5, 4, 1] 4 8 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (2, 0x26006930140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24869 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 2, 0, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24870 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 0, 5, 5, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24871 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 0, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24872 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24873 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24874 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24875 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 5, 5, 4, 1] 6 54 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24876 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24877 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24878 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24879 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0621
