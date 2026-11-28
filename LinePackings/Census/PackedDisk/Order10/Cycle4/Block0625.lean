module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0625

private def images : List Nat := [
  0x5161804721529400453c6961804720468adb31214401a2e64804720469317112080332717a848200ce5ce2c0110233a6b6c152011911a5c612080332327a8ce200486c24a011c6121b05cc04408ce5cdb001102332335ba2a011931a5c67c80454469619f2011911a5668b00474c69599d31a62c0114771802441b251048718048a992339020124c5420833a4c1ac80339020122c54a2b33a6c1a4808acce930692026f011503b50293c04540ed40a4c011503bd02540ef9300448cf16be4a0090583c48928ec200704be4c0196573004548f140a2993080508ce8a66c201423384e200cc4c64a144066492f510cc1008a8be4834002449af511c2618048a5731bd319300659629930807184a7026c226271ac483008a7c66c82cce9b0692000d3be0a011230400453c696180a011911a5c6044697b00451e2a93080408ce33802441b2511af9c102200cb719020124c54191011523bd028aa6c20102339c6408048b152709860124a4c4483008a7ca2c33040229f282006408047b150010c2441b35b9b03be4a011231020822a4f3b40e3b60a0112313986012085488071848829b31380664931511c2618048215288986011c8548026180472150]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25000 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25001 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 5, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25002 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25003 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25004 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 0, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25005 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25006 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 3, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25007 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 3, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25008 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25009 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 5, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25010 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 3, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25011 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 3, 0, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25012 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25013 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25014 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25015 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 3, 0, 3, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25016 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 0, 5, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25017 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25018 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25019 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 5, 5, 4, 1] 7 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25020 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25021 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25022 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25023 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25024 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25025 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 3, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25026 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 3, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25027 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 0, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25028 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25029 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 4, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25030 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 4, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25031 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 4, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0x800c82011b0503e80c0290503ec0c02a0603f014101030040070e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25032 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 4, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (9, 0x2c1da0b07582c1d90b07602c1d40b088c2c21e0b08842c220)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25033 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 0, 0, 4, 0, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x101cf06c61e1b186c6c61d1b1871300081b18f8887e11b181480a0c1b18ed293f61b18f4708351c202c6c604101a786c63c101a744069c1b180c407391b18e840738221ee8589a1485db8887b920296880a55465dc1102390607e108083403020fcaca3d59b8e66d8221ee0e805220297080a5d20295c80a58399b40dd7cc350370589a20602645317d3509d8c878a321e0cc874e321d28c874d30c5d4bf0eb2dc4f4af125221f98589a3283458887e520296480a541e352c78d491e35307080e0607dc9c8921b18e4948f2221f886c60220282c6c6371e363478d8a1b18e078d8e1c20d87080c1b1804640c31626901809814c61c481f710185c40618101858406150e013033144),
      (15, 0x100c05515d74887e420296c80a564f4adce668f399ab8708381c2034406a5101a90406a3101cec4073d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25034 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 0, 0, 4, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25035 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 4, 0, 5, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25036 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 4, 0, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (75, 0x2181188604521810f8b01f22439d85000a140058604ee181288604e21811e8500221400e820389e4ae6653a9200552202979fc53e5a1cddf44f87a0285e4ae7763a11d450c7302c1c451871145dc451671144dc45126f0241bc08f6f0239b43c36d0f09b43c169178da45e2691785ac5e16917819c89167223d95a3162267d509415425195094554250d509424f4a8981694605a55816965e2b35789dd5a1c656871a5a1c6d687175c1cc5707325c1ccd6872a5a1cad6872c5817b9585f15617c14921e524885492205448814921f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25037 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 4, 0, 5, 5, 4, 1] 4 1 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (5, 0x2340cf8d033a340cd8d02323408a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25038 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 0, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25039 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 4, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0625
