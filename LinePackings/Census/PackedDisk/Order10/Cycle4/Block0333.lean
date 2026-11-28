module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0333

private def images : List Nat := [
  0x718402424a43440819a8595f27b63251c0448c404115079db3008c023a2962c4081972495af011cc9986b822279314f0090512804722703354201a0c9a48e01848911f153040919a8595f1101067a9a58cc0412a467b5101010454a277b4085081171187120803424c53c04408ca9ba0d0104672a70436060090e9288c72e3360c0449dcb8c983011270124a1320879cc0509048c98e101c681173624046284e922278357370c0449c80129868c90f2004a919f0434043090a9b991008803222c53c803090c941cb008c023a0a624002004c7214701102329b093d638cdc90118748e5163c0451c4042a462b60e3020e988ad42840822462adcc44942045c461c0411a0a6c90f6488013e0851e2a011829b8c83408013a4a6258a011c29c0c8338402424a434049284c7a2277400461a6a120064094f64a250124a145a879c408190e2b66b101c6830ab9a480839861ae48201cc9986b82152011828b8c89add03304022404129867c9103024c2386b82180718532a20b019d09106962848300909b1cb3400243a4a23050019c89b08a508803492e64448200ca9b9911024a220ec83dd2011868a84800944430f19384a300889ba0d010c24317074c02200ca4b9910114c889f24188c54a207a04630102540ad93a06100927a90d10144620ef9404801a0a9b88c23153881e811806122047c94c10206720ad9280412a466c10e019d09906962802522443c58e0280460a2e3204041a0a2be4c92142045c461c00711861ae089410203d8451e4c2004f82147011c6830699a98454a207a04630048811f25304033a644c58a2004a919b043800119c46c10a611d34817030840442643bd4c0088a9193163804119ca6c11220046729b0448ce2004c8215234080131e8548f193d4d009057188013208549a271811511331c1f2624065954f442422b4c053d10988ad301c26181151133429d0908ad30048200ca8b9925300470a703204a300889b1d0138803224c5400c119c49c10a044466126e42813119c46c10a140803292e64951011829b8c87098604d245c14c442422bcc071902041845480e11a046c90a13a603122c520488100c599d2011481418674c488100a71992,
  0x2026c4b8e35c004408d25b60f48e7172c06694043090e6ae13010c2441ed92c8063a6a19e28201938a8677a1932004f8214774c801320851dcc012025c8c82026e4c0e35b4809322a19de8508c024269734064094f64e251288033250724049284f821a7102066cde55a64e2004c82147638801464851e06100889314f009c6830ab9a60e011869a8481024a63d2789410611ca19e6863804809723204a011889b8d05b63370c0449dd3011868a8480194241233639ea8c987011230104a91a2f4344830090931cb128c0242697340a30910795b36bd7380c0449c0222a6e89d89011023426b734026115379e290357170c0449d02300909adcd101c65c1256c9e78cd4d0090579e5153402415c06113338d70710c014da882c006112e38d70]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 6, 3, 0, 5, 5, 2, 0, 1] 7 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x12380c2250184020005f40820a810d170002f40305e8060be80022501848e0008040015f0002a500048c030858060fd00017c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 5, 5, 2, 0, 1] 8 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x180d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 2, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 5, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 5, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 5, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 5, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 5, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1, 5, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 5, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 5, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 5, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 5, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 5, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 5, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 5, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 5, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 5, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 5, 5, 2, 0, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 5, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 5, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (31, 0xa209050ce08999bf1333800a208c4a3078287d0050f9c170354443e58887ca110f6820680022f1d07e29e0eb4440ca4e4143e506822d0c83321703482a15682437908bc8e12717822f22045e4807acd40c81b4143e6024378)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0xc575718aeb02f346c5a90c8a800f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0xd4a4b19967a332cec6a53a0ccb5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 6, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x253aca486dec8ed171109cc21345c41c4547eeb28e4af81e97da3b27207215f0dcb07)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x511d78a240d1606011c8aa75a53d6a23af4e45552b512959b7f2b0303d5aea2aba98b56a282ad752d56423288a1a54b514a58d5d4b1ab29eb3e52d67a8571b14450da860dd4f5af09c966136d66a6291c4b0efc95630926bfb24d8860fd6d41fadd506a419923dd3636f291680122cfd87e3853ac7488fbb05191ee86422245acf0885a1c3f1cda1a48e428a448352103228115f30e428a4683520106a40a0054f048b94648f98fcdc39f1e473d40d678a708ee16f9d63c23904f070ccd4e191b1baa570fd6e0190898c91fd1b1b7a30b4c05f4354d55c7971a2b34222c66431caf9861563fe2e5e1051d0c4c914f989e7e30b3fa5f2160ab4a5971a212d36c0595138af97b1560da29530251cb949c490934847),
      (8, 0x3e3ade7c45996e44a9f1d853e2314bb4659734a9adc87e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0x1bc117b742056e8456db0611aab9cb557376aae70a226d5b2a44b5d7356bae68d55ccdaab98b5573269b3a6d1977d9c3d333632565dc409c97699118e3199bb6201888352098588790714020e252c008ed7f87c2f709f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (68, 0x7f1028fd82983f5b2c369017f102afd82ca161f23cde1c83b29107651e12ccf41d94683b28b0765103210e9a085b0fc72f056084b51bb192394048b8d02baf2039663e992f7d3260fe1fddf4c993e99337d3268fd4ae9f4cc7be99907c007af7c554a539b87e02b294e64529cd9e71dc3a62cd7a88eaf37781e2fd5989e6575bb3cf17ea5e2fd53c5fa80c80ba5a76d43f01787e0282d46dc648a2c1225994a7307067c2ef88e0a539cbb256b3244c4529cd1d71afba55d073dbbae47719c42383833e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0xab26b15b60beb2722c4c02651204f4441e2ac9b2a89028a23899543d0aa129c54162ba220175058c8c90d8511be7a957a95094429a42a5390aba690ab4b49b936f95526dfaa04c2b479fd28934ca15ce8a1befecb9d4a81331cfa40565cea31d762e7ac84b2e7509d2af44d2106729361348429ba52c4d210e6e94b9348449ba52afe22e022d45845a870fc6b61fad02694b43f88b99253cd24a796616b9492b8692570b326599e6cce87e354985ae32ea30e596924aedfb04871f2977ca4f394bf889d512052648d164f393bae2973e388324a792473271d6b7f905c671e8858122dc474f848dcd8f187f062f63d4564147be5df1321b6226ce43f3d8)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0333
