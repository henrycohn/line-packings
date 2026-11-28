module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0234

private def images : List Nat := [
  0x819881009453e4674080121b2a284a8980462675720ce508049b23413a64019898d142a44803312f9284ea900662671509123008a7d22c1214601191a4dc2550c0232334b80aa1848945e56c04a71804a313343e2254a876101540a6e30144646066204024d4fa4102ab8c0511931214e3009264686731020122aa48046204674eab81a12200486d1ea142a4019cb9a58c9c404550ef40806620402454f901c682040611529c5e022a876a0548bc04548ed409af88912a1d440022f011523b502122060115593d80228c2442556b8ce6080454692409523008cac52e33aa01220d9288244006751b359208151c60288c999d0009126d14413a603328b8a49071a481018455186810024564f500d0231d592c69ab8d04080c22a4663880122b0928487100664e91500ce009106c9445c05571808232628388033133a2853880cca25ea22dc0ac0c22224d5b4558180823a7570170308889368c04dc6111105cd80ab8c22220b03853598082322e80aac3010454e8e14d860208a8d5c29b0c04115100a0a2225569de244004549f461804818487566b6018471848542b3730ca2005044a931d5898b9660120d349020388aa3a0692040611546028233a715950b98a8e301046457514dc60208c88814719938a4ab5d01371844441b3a016e308888363404d861110e5ae60ab8c22220d8cc5461808229f3a8a2c3010453c049890ea362b30054221d38b4ea121c4019959c54023902342ab6c9d3056061110d581d230910a34ab5cc158184443db058aae3010464e9104dc61110d5ce20ab8c2221ab04413718444356e98a8c30104545d514d860208a880903090e5d66c9b8546180822a2070a6c30104545d414d860208a882628b0c04114f750526180822a31a8a4c3010453c80818487566b60222930c04114f20150309127b6a4029c6122506d5b078912a1d44038486180492a349890c3009053e80121860120a7c850a80ce9ad2c23606920407115413a60332898a8956bc48848ea2020d78912a1d44001af122123a88002c1371844441a08826c3088872c0b14dc60208c8cd62a38c041191aac5371808232359816e3088883671055861110e5d2209b0c2221cb01262342ab6bd13582ae3088883400145660208c7c660ab0c2221cba445261808229f388a8c3010453eb3145860208a78051019924bd440005161808229e404c48751b15984e430c024152a02848b0c2521d3,
  0x2820c0229f2a304e4180454254602446184853a9188e697d18b300936accea446920186a080454e2f421a2ac0c0511d3339881009454a025208033a159b0041468c321cb989486100683a7450a86011919a5c880aae3014464d9432880139109562f011523b50271aa01220d9288880a8e3014464dd502e06111126c0d2009146bd4464c15718444416c89944009c89520b151c60208c989007d144332718cde022a876a04f6c448950ea201c6800489368a23aa682040611523224012a8f8b08674c4023131a2a0d599d598d24019941008a8be48342440090d7d140941c6121a55d5a603e8811153889543008c8a66e05246121af2ae00954c2435e55c0d0a804a935e921a12009546bd241566033a2b4b0941218401a0e5cc134919488cef5544a71804931310552464e233bd5201288129913bea603648111517821523a6958cec33988100935468c7194400a08950cca080454e2f41a15009126bd44419ca100946464684802451af511a8156060288e9c586510027225402a5030914795a24398401a6b8d00245184549e788910019d45cd84]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 3, 3, 1, 1, 0] 7 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x184dd00c3da8001466000a82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 4, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 3, 3, 1, 1, 0] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 4, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 0, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 4, 4, 0, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 4, 0, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 0, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 4, 0, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 4, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x846a103e36c4211a830f8db70846b604235ae26015c0d05ad89000f44602ba211af0108d818846bbc4236041f1b8a0e0d908682d703416ba180afd0b8981050691028349013912408052503c2a881a15e80d0af30585e082000300f22360408e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0xf84be8781f063b1fb51d8fda0ec7eb4763f583915481c8aa38dc3ba06a00442e0c421a804e8c12c4064765a304b1c1706198b47e68563f4a290191)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0xaa1886550c4229863483c23ec1e1218550c5406849603424c4aa18a2550c52068494954314c1a12540d093006849594c31b0a618dc0b094929863694c31bc161294530c700584a582c2530a017ba4f0c3326802990400308200244b0c5024800a81e44608e1814470c1702046b91423908416e0410007)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (68, 0x330b24174706cba383e65165031096a08466603e33ea2119a10f8cfb0846680ba38041f19b60f8cdb8846694ba38381f19f80f8cfc97470883e33e85d1c140f8ced9884b54b419465a0ca4108cdc88466e84233705e1c251180a388c05404602a223014b2c065c1603388ac00be2119c7108ce308c0524b01978560061300c2008c05184233922119cc108ceb88467384233942119c8108ce588467583e33fc1f19ff0f8d000b84078bc384c5e1c290f8cf487c67a846029a5d1c081180a516032e4b01974580cbb2d064f9683284b019c6560060)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x61dc6030ee20187722203b90061dce874b5e429a64a092d910051da7f1fe03d8d4a1ec6a80f635427d1a8f3d8da09ec6d48f636de7b1b573a0d7b1d06bd0f2207e720b063905841c82c24ec351e741af53905850846bd44235ec211af417081f9c06d48e03682701b57380db788c05a44602c61a0b610d05e38682f1834179224003e3785851bc2c18de16106f0b093685e31b42f1cda17926d0b6124801f1a82320d21190410035)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (95, 0x28073bd4039e0a01d16538cb8a9c79014e3c84a71e62538f31a9c792d4e3cd2a71def538ef929c78514e3264a71da7538ed4a6045753022c4981165500e9a29c78e54e3cbea71de74c08b429c760d4e3bf2a71e07538efda9c78a9383c5ca71db8538ee329c76e93022bc9811694c08b1a6045993022d6211835108c0588460d84230685d1ba50f8c3d87c61f14829622e1042510583a8070f54038dea01c71500e1f28071514039069f1f0e4f8f86a7c7c453e3e201f184e4e0e4ca70725938391823011f4c06baa6834e9301bf6980df84c0700a6037f9301bfe97010e27882293c41009e20864f10444a8af0a4449f522250091127e488940a444a0c9e208293103c4888a5a4445392222a291115347883a93402b91a18fe8a0aad27878013c3c049e1e064f0f04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x1706298b831485c18a2f1122c78887f3bc7485685e80b42bcd768e3fbb587c5dac3b6e159fc76a1583b50a51d4a36ce95df673bf9b395633dc2b290b42bd65a146a2d0a355c46004e15947571414b70a385b6365a030ade68014337c6a3db857e82b356e6d96058acd5b5685e7ed940636b1cee358f9f1a882d8d441736b1f3d35105ada882b6d4415d6a20afb510595a882c8d441595a15eab480ae852066ed00285671066b3883319840eccc207766103a8ac8c85964a5a2b23226400dbb2006d5900368c801b31480fc0a407dc5203f28d0cd3468664a3432358e16f0c70ad3620d3c308b0e56857a0c11a405f92bcafc95dd724b66b61f6a5b0fb42d87d9d6c4040bc814a5b100faed64f5724c86b6201e5a146d2ccbc5160aa7cae282a56941a2a82cb00615c2a9023a),
      (51, 0x3f8bc5d76b264ae28185f940cafca05d72519b0059315dac99ad0af1d68519afe2f165dac98ab8a05d5c5032fd28fe6a18c6bf4b0c9a86318d431826a18c0b50c5f4566bf82b35fb5a15e1ad0a329f6b2eefb596770acfa3e21235c2b284b42bc45a1465b88c005c2b282ae28167b0924bd84915482966f40b84790b368b841105c20862e1040510584a882c2144160ca20af351049828824ad441254a20929)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x85b7e8c69c751ceff1b0b706874aefd39dfdea16e2470b70ee8a9f558c12d6a2a96bee22ff085b876424a345c45a47186c1e84946cb5105c5a882d3163acb6a20b435105bda882b8d4415e6a20b03510471a882ced4415a6a20b13510585a882b0cb503665a81c32d40d596a06f153e958aa5a74552d4a2a49371134938918b4434d89e226a35113519869add3a577ee1d06c70b711c85b86f434dc346096b8304b617f178542dc3721251bcfe2adb85b88f424a3c5be334a2b3497159a4c8acd26056692cb422936a260c4192b41a8982ed44c165a11090a40cc4520660d001dd6614acc1095499852b0ce2c4f671626b38b13a0639b0c8029664014ab200a519c446ace22346610f933087cd9843e22b233c6592998ac8cf59003c4c801e16400f00a40804520400d001df),
      (96, 0x8a9f560c12d59c45fdd0b70e98494680acd5d4566ae42b3570159aba0acd5c4566ade2b34d8159a6b8acd5cc5669b31524a39c1576435011e1d05e50b70dd8a9f5d0c12d5dfc5e130b70db84946ec24a3dda8632ad431946a18c00acd5d8566af02b35779b963dcd08da5d2b8fa325ca91825a98acd7f8566bfa2b35ff74ae3e42dc4906096a0e95c7b85b8910c12d30647a52323d28191e93c44ab2a2255930d2d1f6a18c4350c61da862ff327cdd73c2d8c2dc1a6627d0f313e6297253c498e55a4c72ab2639548893a3b50c21638c6592c4a4b889c974ad516e56a8992b544b94aa290c96d0864b682304b11931bcec98de724c6f3726379a191d950c8eca46476510928fb7f156cc7980be1251e5225e49922cd348979223cc0672158a68f30188c12c7638cf78e77f80),
      (35, 0x444bbde1a5fcd3f833585b873434cc8c6096b2fe2f0885b872c24a37e1251f10928fe9b98ccb50c645a8630ad4317e159b008acd801a862f82b36029e4207c2dbf59f106610b70f08a9f5a8c12d61c4665c2b35e3849466388bfbe16e1df0928d298aeecc2dbf4274fbe90b70ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x6fac8857564810051d2dc28e0aeac8f56ca0aeb650582d34aa169a548b4d2a05a695e2d34ae169a568acd3305669968028e8ac105c56081a99840fecc207e16917a0b48bcc5a45e42d22fa16917c8b48be2ae4ae157256ea192d837d6446aab2108028f5569419555641e8050654028332e8ed297478bcba3bb7521da53308bb14c45d8aa1e22701b000f8dc607c6e34383644180b0ba4187d514ea068a7505453a742e8dbed34a33cba36ff4d2043439251544dc090e96cc5d1b1ea69470d386cb69a51f54e1b27a6948052c6b22906891453a5440110d518c2ba8c61554622c6a3116251490068a480080222e4015fed20d1268a7500802bfc40147794c2f4e8c4249462123a3108c518845a8a47a94523d3a291ead0c98f90051ec550b2aa0141a1542cb280506a550b2d),
      (68, 0xb02cd4db1f62ed2df7cdf58e2b4b86a21d2d81b851a76970d3a69469d34a36e9a51b82d34b0169a5a0b4d2cc5a69642b34cf159a670acd335b857a82b3579a69467330a5759852b8cc294b169a380b4d1bc5a68dc2b347b159a4d8acd1e856693487251ba690e8da8c5ced462c35136216fac71da5c3210e96cb66282bb22c8f534a3829a51f34d28ff169a348b4d1a05a68ce2d346d169a360b4d1ac5668f22b34784010f1d88a2359852c4cc2961ac10f333087ed9843f42d23291691940b48c9c5a465e2d232e169196d8166e2bec3275d59c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 7 19 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0xba897d5cc3e0ede3e4f4e1b2fb805295c0294ede3e656f1f23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 3, 3, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 5, 4, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0234
