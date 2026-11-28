module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0756

private def images : List Nat := [
  0x342ae408136114022a4811a34638403408a43eb260806411547c24c008cc41151a49e201146441f493542448c02468c751ea61e33011237008c11a0bac902449503028c23802428c02464c70004518487ca0d120048ca8e628f0a204d9b88032e15730699808a380824458a951e7010487aa90934e02299240a8e34293730698808a38806728889d20d9d5cc1a620228e00118811a3272c13730698808a380023288c941c91225051015719828490e3028a2328a8cc0460d2e33850a10065cd89849026d5c4019608204d9b88032c0411aaa64a0e4d60e60d33011470088a71992a452054660230697188053248151c68100c538c2ac91000151011834b8c0a45e4548676a00e654468157241802641d351135a496c341c349000a448c30a4a43a555b0d070d240080643a12611543004caba2a226606389030a8a44840322ae8308a9566b61a0e1a480a4d6c341c34900c33a820123252206748024368a2199371002ac10a12a48200d58398674d8201234520ceac0024364a251919008a3bd02012066284f9228243d52302ac242040258eaac679a99313880a20d063a74011478a04675604009b24284aa20803365072a9113080920ce1224a30091a31cc20132a45633be2f6a8f3a80891d2507808a1a586a2a51011834b8d3aadc34c40461e556a8ef880891cab051daf011239d56c341c349007a454d7c802414f27a9b58004829df1536b2009051c52e5cea0334a0511f0954676a20c7500451e68101844ba9338d709aa2261014419cd7d1478cc0448c0612dd0ab4a999802251cc929310184ba3a6d2a6300088e3328a4cc717b133a80cb28e92625f1019658d26c1a5e0228f0acde022869618714b1f59008a38a08a00ce5cd84800c4409547324081aa2448ad7aa02428c02564c740ce608049d14830044a399152672a4582428ee200c01120e64d49ab94c14080a20d262a627101441a100188812a6e651cc9d00451e28100c293a152ad2ca2a2261012419c27428033133511b4928ef880891808a620469d1d003264718545220fa35478cc0448e926a8ef880891d64d51df101123049aa3be20224607b5478cc0448e92828ed780891d65051daf0112304a0a3b5e0224730308e30a8a440747b131980cb2b80c240c2a2912a018471852522000308e30a4a442b25b0d070d240504e418049c14ca3daa3c660224602494811a3463802820c023e4a6385041804ac94c,
  0xa1468023133718043414243eb2630d1a08047c948819b20090fa28906a053ab88032dc69b0402468a4204d900d05d5c4409b501a0b9b88663a0400ab242a0d40a747100658948810069d1cc835c6a4904009556b8d2820801280434142436b27980e809122b68a301d5122056c940208d5639728240223206726755a852a18044c58e50a8c300899ba068004f9518a41448019b493a0b2c9b033e882004a0088e41a0b9d5a403a82530f1920808384a61e744100e609543c6482019412a477c10e35604009b2429029408032eae6090024e8a839878aa75011834b8cc89013a390232cc084942415f460082445546c9e7122123008fa29868398201274520046504672e7041991a08047c948341b20090fa288282ea0339336100c9d4467157041804641d41ae480091022a477d18274e8401931628d09208013e8a60a15710064cd8a1008a822477d1a01214e230f3a40024498451e34749840468e408cb0118e408cbac24244a0401975731d48198404902500467288c4ce9130048742456d166855c2011336284034148915f460804621523c68f011523090dac1cc54ea0238698185242a060518470914540c09b08e93d026d6040196033a04009b2428024408032e6e60006828482be4c70a74200c98b150155c401933629809d446715704000c988ce2ae0888275119855b90402a46121b583880628c243e9282050918047d14c0104862a9093ce402a46121f5834806504672e70419d0910026d10a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30240 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 2, 0, 1, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30241 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 2, 0, 5, 2, 1] 8 223 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30242 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 5, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30243 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30244 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30245 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30246 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30247 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30248 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30249 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x289510022b58090f5e03116b0142fac0601f60115ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30250 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30251 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30252 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30253 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30254 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30255 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30256 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x202750140daf0a06d885036c820274c1013a70a06d805036b8202752140dad0809d284824bc1c1b001013a10706bf8404e8020273e10139e0a06c484826841800fc0c007d0706cd8404ed81c1b340e0d9c0809da0404ed41c1b320c0081)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30257 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30258 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30259 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2f33451799a1054445c2a22311511190a888b454445e2a222c1511181708b7cb845c05a1bda2c91960a88efc5447802a23be2b0c3115489bcaa44da55226e15111984824c424126052094c28047293c5a9c9a143a4669041732e70b996fc86bac62e65da2017c012c97507649c64864b8242eaa0d9e82c8cd2064564f31732e48b996f88abc924364c021aeb10b997508065763f20eb1f91340fc913c7aa85a324cff1926808ec939070f6cc367a061b3d048d1a56c6486a62e65c51732de8b99708609c962e65d3160a9e0a883245441942a20c815106388082cc40417a2020bc11106108082c44041722220c6111062818847c523678261b6b12109189084944842482220c411106188082c83c03701e01b70e00e00607e14303f16181f8a0d0fc68687e30303f0816018f),
      (29, 0x6d551936aa8c1ad5168d6a8b869550e35aa2c9ad516cd6a8b06b545734aa87998df3ccc6f3a66379420195d1909dd07e47f43d542e1926800c9340870f6b23678ff3129cc0d1a5686486a85e66761921a91799a4cbccd2e615c93)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30260 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30261 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x453ec1221e72532520a96592c4032c19fd6c2528556c932ee848151c240a8dd20546c864cfe432682219340d14fae68f7cd346be6da29f60d10f38e853066431946218ca2d0a81ba8643564321aaa152f9504e3008065804032c61fd7ca4f8c9647222273911159c88898e4444a72222a3911121c888a4e444500622d903116f0188b600c45ba0622dc03116b8188b6c0c45b40624cf03126a01893380c49a60624d203126681893440c49a07a24fd3911dc9c88ef4e447707223b73911de1c88ed8e447767223ba3c85259dc6944ee349e751f0239105b9c88304e4416c7220b53910601c882d0e4417e7220be03109101884a80c424206212903109401884800c424e062126380fc19c07e24dc4a686e25330512a28289518dc4a7a6e253c3712971b894b4144a806e2539),
      (8, 0x4c948325964c100cb087f59884a1442a70bb85365f608d7cda)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30262 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 3, 0, 5, 2, 1] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x16244a0a0252b4f1294ab894fd581738aa25425512a0a905301502f06a0252c4f129509849944c24d0a72153520a5fa885b9d404a709e2537)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30263 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30264 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30265 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30266 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 1, 0, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30267 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 1, 0, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30268 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 3, 0, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30269 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 0, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x2028fa141229080a588404ec4281b6c1013af0809d60404ea82027561013ae5a06ba8404ee16627200c0082080aba0503ed4202ae41015ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30270 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30271 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30272 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 1, 0, 0, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30273 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1, 0, 0, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30274 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30275 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30276 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 0, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30277 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (90, 0x21222510c0efc860861c2875e21487cd090cbb820cebc1c68060870370354a580a7943f92eb1fc975c291ad26393293f42af9f6d25cf07e4914884da09c705f2d1c0f07e467b071c3346da5e8afe4f35cfa670ae8bcd747de6b9eac72654799ec4bc1f921deae70ed7154668ec8b1c994d8e4ca2eb05dd7401c7b986f45ca4bb4e33abc708f4837c4f19b66a1add153f6d9a8136cd405b21d50d735b56981a4b14091daa04d8d3034868018332cda759c2734cb36a5659b4d32cda6d8e4beec72677659b5132cda8d966d1ac13af8609d7cb04ebe98275f6cd1d876392fb31c99d58e4cecc13af7609d7b3087691966d4ec820b36392fc31409397a06f0c215f6609d7aafc3a557a06ecbb32c55d8ac22e0487570596ab7915b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30278 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xadb4fbd646f8ab276a75b69a2acadaed5c2f02ae16d5261aee3f8db0d50c869285a227f3a3daa215ad4ce6a6a652d9502883a8143ed3d2e9a9e974f4c1b2ca60d955306ca2983652942fdb4a201f52c6c992880774956a2a393d2214bf690a5a17440b8e4296854d18ba68709bf4012689a300c4f960be7b09fd3b2e6c80a36ca1500b90a805e853a4280a280ce0d2f65d052b2e82ac9ba1eda0a1eea68805f2e828599c2184c10c6d9a36d12e823096420d1fd7b12590f527f3fe395b4caca219564c5636cb6170670b2fb2d85b596c2dd1f48f165b0b0495e12e46ed392172be668ec847d23ca3e91e11d03058e817046817d17a0c6ebd06345e831cc641a3a2c1f41160f948a0ae4c4c45d62622f51311798988b944c45ba261beb130df48986f844401d61e179b0f0bcc),
      (72, 0xc697c062c975310bac79d65daceb2e767596ff36d20998287fca92e765d2e8f2e97499071a3ca92e7e39c31320e34992403cc83915e39becb1a5efd8b25c8c42ead61a06eb0d038d848159c1af1fe059812feb34b652d08b12d81570d68196c3497c4dd865b0d2b2d866eb86b42cb619765b0cc495e162b86b4d5b729592bc2b5f1167ab6eeb77b3df5bcac94570d68aeee2db777188ba4547d70d69ee115fb708b19b9a8505c22c7adf0d4d014f2aae1ad45b1c1bed4f9756870a6b32c54d9962c6a61b36e61b94b2964c570d6a6c4cccd605304b00f8f570d6aabed0795c35ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30279 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0756
