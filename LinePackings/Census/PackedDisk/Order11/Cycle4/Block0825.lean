module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0825

private def images : List Nat := [
  0x80540c2436ae9a050518047c99440a123008da29e402a46121f5834041218aa424f3900ca08ce4c66b1220e200cb9b28243a8401971648403408a436b27808a620468d1d312a48200cd83a8201904551b093c403388882e7568910518047c994619d4100898aa5012240338abab006730402262a90004608ce4c66b3328e2004b8224243a8401973644488388032eac98952410066c1d55080445192838e202204549b579e93719b041002500467288c85269331d02004b9228252204019b574c14611c6149488380681195449631224a3008fa322274106011b255040548c88328f28a08518047d193acdc66c1040094e34ea0120ad829c6ac002415b250a002564873147819d5009056c95413a60330ab8a4ce00ab09314828a48540c0a308e855c66c90400942449503028c23850921c60514464248136ae200cb40a15019c56cd6814a00338adaac4801a92831cb2894035112741a59d5c66c1040094e142a0330ab9a4022310674693580ce800482b64a009d3019855c5206284e20248340003388c9a20b19012530c2ac10e40950200cdaba6402a48119f464480531023468e9895243080ac0ce0114c9205471a10a38cd92080128066388012e0890048710065cd9100a08718125118813a06011b25504894144055c66100ca18487c950509123008fa3230919c0120ada2880629c61564880006700482b60a7018481854522530308e30a8a44280611c61494880204a890e3b66b038552220b9b4e00308e30a4a44080628c2445f2a900c518487ca15acc6e4c5855981313906011b05504c04cceaaa2928092520467c59400a083008d7aa4024148119f265002720c02360a93850418046c954a4c6e4c58559813a8dc98b0ab3000c991c61514881010520467c994150113326a7a4a00448c30a4a43a20a11861494874e8f60d31019650184c82094929f4645c34cc065966c8b869a80cb2804624dcc821540440471852521b38808e30a8a43691011c6149486ba60240c2a290d009d3019854c5549bd834c4065948053248151c6800823490aa39910000471850521a4042a2438ed9ae5463869880cb2c68c70d3301965a498e1a62032ca40315030a9243e9163869980cb280462468c72152]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (1, 0x10b92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 0, 4, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 3, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (10, 0xa1f94081f9f081fa1061f96061f95041331021fa3021fa2021fa4021fa0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 0, 4, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (27, 0x281f29260ac5241faa221faf21126b211b7a1812da1812d81a0cc21812d91e00631c0cdb1c0cda1c0cd61812d71a0ccf1812db1812ba1812bc1812bb1812b9160054141f281315091012030e911d0c0932)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0x2a0b7e2a0b802f09422c00442c00462a0a85)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 3, 0, 4, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (21, 0x4a15464a159e480ee6480f6b471fb6471fae3915a7450f72430c69371fb3410bac3f00c9371fa93d0b3b3b00a53915b2371faa321b7a351faf32126b310b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (37, 0x56147f54122654122a54122b5614705614715412165412175614995411ee5614985614b354124554124954122c5411ef541246540db45613b2540db35613ad4c00804c007f520da24c0083540fb2561575540fb1540fb6561568561569540f97520f344c00a15009034f09044c00a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 3, 0, 4, 5, 2, 1] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 3, 0, 4, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (29, 0x763a08732aa2780b7a780b82761a7e310ae2310b82750a7f730fb070651d6f15506c81776b028b68004367015e5f5a7b650f7662134b6215b3600cf05f5a70480ee9480f6f482a635d26f31315aa5a121f5a2cb759913b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0xd55b189681c2d30eab931b66d1599cce2b4c6215bdce2b4bce2b4a9126499f3a13968178cc3ef0957153931d8e912648912646ca02d8c903abb7305bb7305cc7289b9125e49125ef912663c40b23968164b45e96b45fc29681b29681b1c2119cc0595e896eb59681c5be7c1dbd57fbba8155b85a3db740c9912661b43f81b055f2b055f3b21a8d9681c4b057079681c3af5aa0ad1239aa68bfa94038a681569f26aa6213b9a525549f26ac9f26a8a5254ca52555912665a32590a3259ba3259d841f90a018fa9f26139c1f659a7ed48420a199769f968179957134931d869125e584205d9125f08420a29126629126648e814f84205c8e814784209f8c815484209d8b1936896f1384209b86815784205a8359af81025a7e01a97c07507a051a),
      (20, 0x650af0ea0a69ea0ae0e91a818b370ee70b5de41b03e31c9ce1391ae1272cb7305dc7289ec7289fde0b56912647dc0a62db5f969681b0d90f18d65952)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0825
