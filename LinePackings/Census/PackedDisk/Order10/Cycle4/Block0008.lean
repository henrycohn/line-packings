module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0008

private def images : List Nat := [
  0x5008c119d38204c302327a4ab7cda754102011f269d50408046008a309109b98674c024414479993009105122f48e6c200cb121d3011506180c2020f48cea53080945233be0a2026f48ced0288083d233b5b279e0a20048749a782880121c664c4022a080008a11991720440190a93db0100cc411509b9c2440c02326b11804732295cc403310453e7031002731514cc4e301109acad30804639105cc44019c8541b332040849ed2ac6e9a62c3008a1ba29930c0228c400a4c53d31130c074a292acc8101d0934ab7808a408d09b5e2440803324a628808c9e71a602438803324a011503090e931f069d5240804341d30090d512002290233a6d50910200ce9324e69d50408040090e200cc8284401a0a625f3110068214f6cc02331444426f300488388c9adf269d315080411804839895cd40231023426f7c52364d66010002290233a2d1408042a4f3b5cc340024494434002611534b9d03304022a484404a3008e9b40411a0872db364c04309105ba6c338024414463804309125c0482014c9c4ef2020a93ce34b24e3304022a08838483008c9ad8030a4e59531638d00091251192338024414480de9930c022a277b66a10089834483008e9ade79362a1008988d2b938c0231061024a8bcad81840921ed2ad239ae2e3008c78e29930c0228060098453d3103004309105b8077b62a10089644ce009125100c338024414400de9830c0228c040a126956e440ce1008c92a02301cc9a4ab838cc1008a921933388012a2903046222137a8c8009c464d7014148011927184854804645c6139100115261808338402320a038cc1008a82048740065cd8430102741a55cc04128c88366e708c09b2292adc610208934ab408c083a6b2b4023010e8acad01048619cb8c84a0110674db0935e75452400802301cc8a4ab018407220d2ad638a66e200cd64cce00910511cc010c2449703418e01133508ce64c044c54274c483008c8add33304022a0812006511917c92393e2c200cb48e2f9b08032de78a64c2004a5088063a693c5d0120c02326b33802611514cc4e01904549b0038483008c8ac48011c664573010c29322b4bc483020e9acad50880932293bc043098e9ad31,
  0x41394c9a4f110106511938bd426208033e7050a48200cd8b9028388032e6c0104c33a695c08061942449f10004a711874c44022a0643db330050611cb4cc001198472d310100a732271a4c024142435f3100ca711914cc403218453e331008871a0d5cc02520803362e71010531233cc8033102545f271a0c100899a880540c24366e019cc100898a802428c023a2d2300e54d233c48c029d289c690100e531233c4806384682e483080823a0b9b0061310453e700100a3090d8b852520803362e0288c408d09bdc02199282c691180822a4f8b00613104545f2118102224d7a8c0139109acad1100a3224f6c0023120e64d2b100ca8224f2b544048c243db00100a3090f6c040321d0934ab01046429938bc00120c0231eb00886629127c4405198474d3100886522136bc041310a944ef1200a3424f2b480531023426f0104a332514b80460a6e341693008e509126c4c01394464d31011c29b1513a44032184549f110088619d35c40021942441af5090c300909bd42030c8944af01844441d35b480628c243e7001a04409537b40433102545f20104c419d35c0403226e834ab0104a719914cc0001d4d49002008c48b1527a40454046649c8121f3200cc82a2a2024f48ced121d3200cc828045410233a6d8090e01973610727a60c3008a719921008a8220022846649c8]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x5880f112ed8205c503e3f004480a0b102015a3a02241a04a3f40e0c581c18ac383148705f70e0bec1120c4382fd009a620b100a1a68a804d2f0607de08900c1620182b47484a3f80890580514441e4f00300c205e30a0008d81211a009ac803011605142c04d60000244)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x102e922444805104689c692138e6602693c4888f8a208b138c182444884e399091121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x33809c5f1a54ce0279c1749382e96705d289e0fa9c1748382dec705d1c8e02698b1c92ee2c45dc5cce0b8a1d176c20101e705c5ce0b8a9d176d39a4f4705c60e0b8b19c01834b394670140deceb1b2a1135191a244438d2ce599c05132e33862c720c195e17c60f2ee2905bc38044bb6881715102e2e382b1822404961dfe08906656a3d46eee70ddbbd0e0c541c18a0a433b0705f5238030382b207605e8448302a84ca377014a432e0705f918b49e1a6af4a375693c1f626d4224b675892ce511c0501563380bc61889a0d10b15021628c3169786ed151008050d34b22fbab06ed2c8448051f34543c6978704f00ec0c21c15b41120ac6ee340ab1c205e30835cc445b8888c820718b5802fba8c5b8768ab1c3),
      (61, 0x8174a102e96382b1c4888e15a6f41bbbd83770b0f23479ec6f03d8ece791cac5f7568ddabd1c15b024446cad3798dde201bb93c791828f63339f01f52a8704550e04f80fb1543841c15923b02f84888f1542661bb86c7b1d88f23950e0ad91d8182244474aa1380ddcda382e14705c2040b851a8c8439a4f6705c2c4888a9c17092f8d365f1a58be39b19c015338028670058ce00b91c0153b800e205d1cce0268816f6102e906a3214488879a59bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (67, 0x53b2c1e564a18ca502a0de705f7c1e563a28aeb382f0e933215145769c17834a8ec8951e712a3d6a4cc844515d86938a8be34d17c7350d1d720f2b210c6520150c9382f3a0f2b19145751a4e4b2f8c26053ae41e56c9fc85002a0608fa4f81e56c07c7e72b51d69332343e3f195a8ee480cba90190d20303068511029d9c0f2b68fe427000a7d47d27a8d029834285814ecc00151686329d08857228aee448e628632990885f9a44cf4182387f2144fe41907c7e8400be67f213cfe4169fc7d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0] 8 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1805f0300bd06018296066d2c0cc25819a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 2, 0, 0, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (63, 0xae38cd620912b84ca5c003cbb3ac55c717aeca03571c64bb280562091ab84c958823eae1311700102e001f5c00169b1a056c0372ab0e15a0c28b4184d582f5ab05ea560bdaac17b166334275b8e4d8fd69b1fb1363f52b8e314d8fd2b104855c263ab84c2528134ac17a53387caab0e04d8f82a86821363e026c7c2530444a502514a04b28d4964d8f7c9b1ec13adbe28166c4d8f7a9b1ebd363dfa6c7b14f83329b1ef1363d7274fb34e9f749b1eed3387aa670f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x2b8ce65f8582ae10117807b2f00fe5a0c66bf0afd5c201af00f05719c6ae0ff97807aad06005707fabb28097e1612fc2c7570804bc03e17807baf00ff5719d09b1fb57e1602b84075f858cae1001780792f00f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 2, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x17e1662fc2c45f859ebc03e5780802f01015e01f6bc03e98e07e328c7f5f8596bf0b0d5c2033241045e01e6c703f580466ac413758824eae13216208eae00215c0018b80041700152e0029601808c02af16209aac412557098cb800618a4d0300c07618128c02af57e1672fc2cd588274b104e56209b2c4126)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 2, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1a6571344eb652812ece277d3387b33008b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 4, 4, 2, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x394690728d22f818b5e62f5b9472d728e5ee51cb9ea348b947307d0be8f817edf02fe3e05f85d9408f51a41ea3973d472f4d8fe6f62815363f8a6c7f27a8c16f317b5e62f53c03bb77800cea13bdd003b3b31236d0014ea13c5d003bb9b0ea728c16e017e1c62f638c5ea718bdae317ad765033647f26c8fe2bb2815c0316b805fc700bf6dfc3a9b811b3680824d8fe0d91fbd363f726c7ef6b846cd70349363e1b50095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 4, 4, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 4, 4, 2, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x7a8e5b0101d9fe277c183bb82800cf62819e62f63647f3810be90101ddfe278bf400a6c8fe0fd0209b23e1b0c095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 4, 2, 0, 0, 0, 0, 0, 0] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x3700d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 4, 2, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 4, 2, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x8880e2e801add0038ba00738880e70900ca120184380ec86011b0900c612017c2411b8500130a003e1208e424112)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 2, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 0, 0, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 1, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x44c0d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x8c0a17172c1e2e15f45708e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x143a876725a24e4b499e17c140a87e7e5f94f0be69d26e9390bc26e5ebcdcbda9a54a13368ee60d244bea519693752a270253a3949e5d79005cb24b43a40599c8e3c49016791e8fb638d4fc6daba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x2cca4b590096b161eb6081aebe16fd55480ae53855b8f0ab013c55c523aaa90352791ea22e553a3e6a6370f4ac8da9599ad2054f9c967f390ba68c1bcd17095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (62, 0x3283e75b5b7cca0f7b941eff34603e62cc79c9671392cfb39529d02a25cd188791a806dce86e625d2cb40d9940e8e7216d4e42e7b73a6793a93b2379a5b9d34c8bc078fd09269525e32b75c5575d2fa9570286fdf90e9c3e66988d0d30f99acd2a4ec2c7dd83a8965f529e04c43bf295d7cd1faecb6b49e5d29005cf7a91daf1820480fb7bb2d6f27b31e4059c480fb990167d1e900e3d1f75b9d36bb2d1974251ae594e5c7251b73a716d6dfed59945a5d38)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0008
