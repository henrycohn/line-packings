module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0506

private def images : List Nat := [
  0x5008c11a2974c4c30232229e9749865c40448dd361971011236008a30a4f4418674c025951079993009654422f48e6c3a880121d3011a75400c2020f32d23828809bccc48c0a2020f331236c9e782869201d269e0a1a480719931022922800228467a591110064299193c403310493d50709103024a23046011cc54a29100cc4125153cc4009cc44951138c04408c9acc20118e549101100672192540c810212229ed1ba698b0ab3006e8a64c2acc0310029311053c4c301d222a29320407408a935e022902930d0789102026b3314c2025133923628808c84879e02438809accc0115030a6d439d16197301123341d3009654360022902930ce509102026d33a6f61971011230090e2022b3304401a0a74989110068219253c0233144939103004883a4a231d3619100116311804839526254023102938d0741026c80451c0022902830ce14080428cc93dcc3400259512340026110f54dd0330409a48a4404a3024c2380411a08649cb64c043094f4426c33802595106380430951448482014c33a712020a93d0d38e4e330408a48a838483024a2318030a4e44165638d00096544992338025951080de9930ab302277b66a2a040834483024a23a234ae4e2b4c0418409288c8be0610248229ed48e6b8b8ad301e38a64c2acc0018026111053c0c010c253d1001ded8a8a8101913380259512030ce00965440037a60c2acc0301028494f69510338409ac8c808c07308a9a60e330409a48a64cce202081280c1188872e13320027115164c505200479d9212152011e76444e4400469d52020ce1022b2300e330408a48a121d0019a55cde79362a2a040301027415269404128c893e0d708c09b08a8a5c61020822a4d408c08388c9ac023010e2322b0104861a1372c4a01106645d39b1c65c00241402301cc22a29018407208a835638a66e3b08064cce00965441cc010c2545123418e011634ccce64c0458d3174c483020a231d3330408a48a12006511d36452393e2c3a88048e2f9b0ea201e78a64c1ac8050880638d09a5d0120c09288c33802611125444e0190464552038483020a23048011c654991010c29310e8ac483020e2326b50880930ce8a4043098e4426b,
  0x3080823a4d82c06131049454f0100a30a0f434525208083ccd0288c40a4e341c0219921220b1180822a0d93c061310474d5111810221cb934c0139102326b1100a3219193c023120e42993100ca8208c93d44048c26450f0100a3099143c40321d022a4d0104642a0e64c00120c07288c00886629d04484051984441d3008865218e84c041310a33a511200a3408c93c8053102938d00104a3310f9440460a6e520d03008e50990448c01394444193011c29b0c8544403218474152100886195074c0021942639105090c3024e24142030c823a51018444414c74c80628c29450f01a04409cc54c043310274d510104c4195174c403226e22a0d0104a71912644000196c00905008c48b1c854804540467a592121f32022b3322a2024f33123121d32022b3300454102930ce8090e019a55cc727a60c2acc0719921022922a00228467a592]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20240 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20241 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20242 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x5880f112ed8205c503e3f004480a0b102015a3a02241a04a3f40e0c581c18ac383148705f70e0bec1120c4382fd009a620b100a1a68a804d2f0607de08900c1620182b47484a3f80890580514441e4f00300c205e30a0008d81211a009ac803011605142c04d60000244)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20243 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x102e922444805104689c692138e6602693c4888f8a208b138c182444884e399091121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20244 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x34809c611a54d2027901749202e96405d28a20fa901748202dec405d1c920269931c92fe2c45fc5cc80b8a1d176c21101e405c5c80b8a9d176d39a4f4405c6080b8b1a401835b394690140e2ceb1baa1136191a244438d6ce59a405133e33864c720c595e18460f2fe2905dc38044bb6881715102e2e382b1822404969dfe08906658a3d46eee70ddbbd0e0c541c18a0a833b0705f5248030382b207605e8448302b84ca377014a832e0705f918b49e1a6af4a77569441f627d4224d675896ce51240501563380bc6188da0d11315022628c3169786ed151088050d34b240bab06ed2c8448051f34543c6978704f00ec0c21c15b41120ac6ee340ab1c205e30835cc445b8888c820718b5802eba8c5b8768ab1c3),
      (61, 0x8174a102e96382b1c4888e1626f41bbbd83770b0f23479ec6f03d8ece791cac5d7568ddabd1c15b024446cb13798dde201bb93c791828f63339f01f52b8704570e04f80fb15c3841c15923b02f84888f15c2661bb86c7b1d88f23950e0ad91d8182244474ae1380ddcda202e14405c2040b851b0c8439a4f6405c2c4888a901709308d36611a58c239b1a4015348028690058d200b9240153b800e205d1cd20268816f6102e906c3214488879ad9bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20245 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20246 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (67, 0x53b2c1e564a18ca502a0de405f7c1e563a28aeb202f0e933215145769017834a8ec8951e712a3d6a4cc844515d86b38a8c234d1847350d1d720f2b210c6520150c9202f3a0f2b19145751ace4b308c26053ae41e56c9fc85002a0608fa4f81e56c07c7e72c51d69332343e3f19628ee480cba90190d20303068511029d9c0f2b68fe427000a7d47d27a8d029834285814ecc00151686329d08857228aee448e628632990885f9ac4cf4182387f2144fe41907c7e8400be67f213cfe4169fc7d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20247 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 8 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1805f0300bd06018296066d2c0cc25819a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20248 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 2, 0, 0, 0, 3, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20249 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 2, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20250 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (63, 0xae38cd620912b84ca5c003cbc3ac55c717aeca03571c64bb280562091ab84c958823eae1311700102e001f5c00169a1a056c0372ab0e15a8c28b5184d5a2f5ab45ea568bdaad17b166334275b8e4d0fd69a1fb1343f52b8e314d0fd2b104855c263ab84c2528134ad17a53387caab0e04d0f82a86821343e02687c2530444a502514a04b28d4964d0f7c9a1ec13adbe28566c4d0f7a9a1ebd343dfa687b14f83329a1ef1343d7274fb34e9f749a1eed3387aa670f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20251 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 4, 2, 0, 0, 0, 3, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x2b8ce6608582ae10117c07b2f80fe5a8c66c10afd5c201af80f05719c6ae0ff97c07aad46005707fabb2809821613042c7570804be03e17c07baf80ff5719d09a1fb5821602b840760858cae10017c0792f80f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20252 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 4, 2, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20253 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 2, 0, 0, 0, 3, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x1821663042c460859ebe03e57c0802f81015f01f6be03e99207e330c7f608596c10b0d5c20332c1045f01e6c903f584466ac413758824eae13216208eae00215c0018b80041700152e0029611808c22af16209aac412557098cb800618e4d0308c07628128c22af5821673042cd588274b104e56209b2c4126)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20254 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 2, 0, 0, 0, 3, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1aa57134ceb652812ed0277d3387b33808b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20255 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 4, 4, 2, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x39c690738d22f918b5e62f5b9c72d738e5ee71cb9ea348b9c7307d8be8f917edf22fe3e45f85d9408f51a41ea3973d472f4d0fe6f62815343f8a687f27a8c16f317b5e62f53c03bb77800cbc13bdd403b3b31236e0014bc13c5d403bba30ea738c16e217e1ca2f63945ea728bdae517ad7650336c7f26d8fe2bb2815c4316b885fc710bf6e1c3a9bc11b3700824d0fe0db1fbd343f72687ef6c846cd90349343e1b58095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20256 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 4, 4, 2, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20257 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 4, 4, 2, 0, 0, 0, 3, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x7a8e5b0101d9fe277c183bb82800cf62819e62f636c7f3810be90101ddfe278bf400a6d8fe0fd0209b63e1b14095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20258 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 4, 2, 0, 0, 0, 3, 4, 1] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x3780d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20259 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 4, 2, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20260 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 4, 2, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x8880e2ea01add4038ba80738880e70900ca120184380ec86011b0900c612017c2411b8500130a003e1208e424112)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20261 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 2, 0, 0, 0, 3, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20262 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 3, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20263 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 3, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20264 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20265 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20266 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20267 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20268 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20269 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20270 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 0, 0, 3, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20271 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20272 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 1, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x44c0d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20273 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 3, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20274 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x8c0a17172c1e2e15f45308e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20275 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x143a876725a24e4b499e17c140a87e7e5f94f0be69d26e9390bc26e5ebcdcbda9a54a13368ee60d244bea519693752a270253a3949e5d79005cb24b43a40599c8e3c49016791e8fb638d4fc6daba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20276 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20277 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20278 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20279 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x2cca4b590096b161eb6081aebe16fd55480ae53855b8f0ab013c55c523aaa90352791ea22e553a3e6a6370f4ac8da9599ad2054f9c967f390ba68c1bcd17095)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0506
