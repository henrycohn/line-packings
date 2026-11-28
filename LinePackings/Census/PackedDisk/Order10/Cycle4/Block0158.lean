module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0158

private def images : List Nat := [
  0x2882019306bc007118958cf10380c2291138dcc8100242a6774180224679a8061388c9452b1314401a2f9a40a1308e84d27011461222f6cc04708d04adb263a60224678a880518487b6710104c54a0f3a52b1b670710068bced9a56400804520467426d100c4549af8a4023208a9c5ed6100a93a0919c040298e824672281263a0919c023288c9c52f12904019ed9c600311d26ac69238136291138c02220ce8cd6d201861222f9ac02410066ae2f0088e332514ac003b5e9590020000a231c919c80518488bdb3000861222f6ad028008a3be4c40940230f19b880509113bdb27c5b3508c02264c7100242a2733a420112a83404508cc4c66e33a00128ad9a404508ce4c66d008c454d317b5424008c3c66e13a060114c9a4024008a3be2c00900230ef8ac4a400cf2b67001182339335c24f545823008964dc40090a89cd0708044aa4d02882341336bd429008c3c52e04888119d05b448518047426d03886122326ac025008c3c52e9bdb1508c022480518486ba7171a00120ad92880608ce4cd7084dab71840225ed3ca2959002122040196c93e136bd4230089100c4441736bde91c64c51006019c20112a834091c5ec510069b5eb818402244c510067c26912904019ae9c440519128bcad141060118e9ae02900cd2ad2e93db1508c022400311d06ac6903db1508c022402219927c52b20186121f09ac00308044a9ed000c0128ad7a4001a5ec5100600088119d05b480518487c1b300086121f06ac00029a71a480000020112a3b4046284893cf1300824416d7c802311105b5f23004e64e292ac04508ce4cdb020142339336c000208ce4adb00000d3a56400800031232acc03005074d2b2b406111514bdb20100243ced5c080309514bdb2300824496d7c440219d36ad3120046645e95ccc20410d79573008c44496d7c40a2090f3b6706008e3424b1a402311526bd316100e9a4e35c040222135b4ef01844645697c8c203a0b695331100853e276cc805090f3b67001142341336bc002090f3b57020142341336bc00208d04adaf0184822a717b404018488bdab3004883993594061208a8c9ed01006121f06ac80520467426d000076a902010000354230089,
  0x80608ce4ae70000c0120ad7a8001bd2b69804000c2011697b400018487b4ab0080822a2f3b6706b9633a480010c24416d7c8480288c9c4ef849ae58ce9200025008c3a62e941aa79c69200106a9e71a480848460118e4ae6f6c1633a4800180e232291ae4d7aa271a480035ea89c6920048040ce9acad128083426d2bc06209514bdb200886645e95cc04130ce9ad310104a4426d3bc402299149df200940238e98b4c01410d79573008c4645697c8402214f89db30100c33a0b1a406111526bd3101046441ed5ce060388c9a46b201823412b9bc04129126bcf1000023392b2b40271804532290104674dab4c4003bdaa408040000453da71a404122135b4ef00040230ef4adc2980cb2a62c009c032ca98b142600903a66f5b4734c1c401806209534c5ed2018e9a4e35c1ed3c66959002010c24496d7c5c6980482b60a0104e3424d5a4c08090d595f310106835e55cc02219d38a56d0089033a695b48a0424c7246720182545277c80433a126ac69848c20112a7b60e3004a2b669945840090a79e4c8808919dea819c2011699b404331d092c690114243ced9c1af3ca29590026ac734c1c401a291cdec51006610109396919c04608ce4ae70011823412b9bc02311935a62f0090453da78cd2b1ce2e61006019c0120ad8280d3c1e95900202c714b984018023288c9a62f12204019ab9bc04518487b67151010931c919d440498e8246701010531c919c0f3b6295900212140230f19b8049090f3b570201cc9a5633c44a6008e3a67012980240e99bdd3310025322923140120ef9c0485008e3c66d71a6022c698b0067008b1a62c03044019f05a4805399389c6934100128af9b048800cd2ae6e008c474dab4c4805325179c6933a00120ad928025119179d3322982019309bc8a031d092467322020116c9bc0e3100253229]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 1, 0, 1, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 1, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 2, 3, 2, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 2, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x5847803090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x2d49b0701bc0cc47016a410200c403621e052d280a5b5814308)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x3017a060b4e0b85e814c774265a70471dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xd1a3d11d3fe3368f4604e98bc9d316293611c4705606f0a0b4c133c042526f046f0105cb4c1097e81e26f038295868bf4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x60b4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x3fc23c7b8490ed49b1c01bc36c470265a500308f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x180c1c30185060b6e2283da14c77c865309071cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xd1a3f26b9844b68a0604e88bc9ce16290441c43c920620a0b6c1338fe25270c46f00914a601097e61e26f88e294868bec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x30184060b6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x51c240a38478ed49a1c01be36c4748652f93b08b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x52db80a18381430a2be3be5407b4a853094b1cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x22007a438e9c8529710a52d20e6d83c0f708159b8fc0291f176e3c0f727b07e0f03dd14b13d3b62ea74c5f4e762919989433312c70ac88dc73199989a3647fe666254d69699998973425b066624cc9a1998b2e830844a052d840a1811781dc2f14965cc268b785b96309f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (79, 0xbd01857a02c0602f75e80a6180bf0301718602d65d9ceabb39cd708dfad98bc5b317ab56171303d2ac407e4c0e1cb21b01303c32c407c57adb0ad04695412a2a59e43c0f8e8159b4fc0301997cd3c0f908159c9527361b8e61549cd4665f38ccbe79e07c95387e28159c4d6967a970e752e1caa3c488e98bfa607a34c0f489f13d93e0f52825dc4c0f08981e153e0f41998554e5c308a615114c2d26d7d64dafaa6b17a130374a6074b4ba892956768ccc2b19985838564c6e39a4ccc2fa4cb6848cbc28e1684ccc2ba3916b35a5a0666164ccc2f2373073165c68dc8791b90e22985c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xa5a70142f42be3bac00bd1805a72fb1dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (32, 0x740230c03f2180dc6b9dac572598cda2ce5c6b5cb842de6fc77eda2cd1b813d368b3d5f6286d8c8ddb18eeb52f056b3712d46861a11f83492aa6847decf75c19ad62814b480285deca0b999459eb170b66462fac7091d8b85bb0b0a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x2163c642c78e858ea0ed45aa2b2684412ce4c0ed4981db1da8b44564d289d25f104b4a1adbf435b818753e10d6e2e1d4f8c35b8386b71a9b5f4536be826d863858ddd09a98213531426a6483ddfed66e05eb4f81c2b24371ccaf0a989265b52465e5470b3d0493491c8b41ad2d281525e8e75c19eeb8b59b8380e8c2ffd1fdf9994bef3317cb17cea5f65d4bec3d98bd752fa2ea5f41ecc5f34af5e6b3716f5a7c5e5664b492ac7854c8ee5135daeb93b5d707530bcea618d9eeb9359b8d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x256733cace658ea559282da6505b5499d71933ae49b617a4b592c96b2491d992981ea5303d5c405e7768b40a09779303c626078e768b3ca097964371747aeff8edebc9b5f6536bec1ac5e74c0ddc981d412ea26c6ae2e6b36fc70ac94dc733bc2a604996d29197791c2d04124d04722d46b4b391ceb94074608c68c316d109f7994be58bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (93, 0x548b52a916b5522cda6016b5456e1a8ada94e974e60171a607aaa489da981e34f01ceabd6d9a607549b5f5cd62f32606ed4c0e9e97512e940762056803f0094815a26810351b8e60a040e34081d4f01d020568835a59b3dca5a7b9474eb37e3a62450b1e3e163a8d24a464c0ed732043e92522205693a39672a0b3195eb5ccc02dea2188144311688870c2c6ef990229300bbe86619d0cc39a19889300bad02b409f803e40ad174081a0dc72f50206fa040e4da0b6502b451ad2d19fe2db3dca60e98904f72909ee52f3dca3e759be36311a71adb132046a705e74e106e9c2936e35b666c1d538d6db724ba0d24aa1c92eb4d094a6d05cd3204626017a4b72a49761f12dca95b18a1b6311c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (86, 0x280950a056a240ad88d63ed902b585f65d36b166c815a8502b61d012a640ad5f7ab326809562056c240ad5d788fc6088dfa607a840ad8c981e2d02b592825d0a02550815b1502b58ddea02baad99737816088dea6d865b88d85404a7502b52b58fc16b1691404a7d02b522056c86b1f7a815ad2dd50e358b4340ad46815b1e809522056b3b6c7e1404aaad4a4f5a54a4b4a94f69430ac84a5b59449b3a944d63f11ac5a559094a6b289ae35ba5ac7e4358b4e6b2896e35ba1c6b76b58fc671add7627809ac5a65241d9a483ad60956ec12025823f1af0e2d5d5bb6b6b9ca1c6ecaa3c01546a76a8d1cd61738ab2dd3547816a8d50d51a3d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 7 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x1800f36fd8945fb12a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x1781d92f03ac5e076b1b89463712ac6e2538a2a3b0a539628247c4616f87c2a70a112e0f09f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x6c4c44d7d4c9ac68e5412eb5dea04b9b543a82fbedb1f7eac9cbd417e991529ebab75e9c9cbd393a7522d0f4950e68f37cd0477f472cd33c4dce70befcd68e31d4aaa4ceb86563f0ccde0b0d6e2732d0c659ac5cac7de180bbc305a451c2e6c9967b88c2d830175e450c25b317c14c46914c3063f0a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 4, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (38, 0x3628707226d1d6347ca0979b91367f1da57d414d9bf5dc7564e36a0a72e221975e1e4b4e54069ca8ea916c1c29b67839826fd772a4948f9e26f7385f56f72c3dee5852b398f7696c496b22d7c7ffb8b14b6fa19ed5895dab12f104b4f6ac4a6d5896dab127b5626b679746a0225)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x180c08305b0d241dcea9497d3c26ba384ff3b0b7d3848fccc2a430180aece715b3176a5c3a0ccc29a298523165c5a708e79588917309b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 2, 0, 1, 0, 2, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0158
