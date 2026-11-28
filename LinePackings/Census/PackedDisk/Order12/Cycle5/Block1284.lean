module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1284

private def images : List Nat := [
  0x58d2eac2e401a4da3da61011281156836e2302a8511d374ec030aa45220d756c030a045224d756e2302685119174ea2302c851191856e2301c85119385da2302a8511d385ea0309a45224f200565459479e697566030ae45220d75ea030a045224d85d661024e61114ab6e230208511d3acec0309c45220d9d6e2301c851191adda230208511d3100979550f3b60b6dea030a045224fbd660309c45220d20057a454d79e6920057a3d5269e293da6ca2a240090fb9a40409e462a9111810bc9ae4d56530044b326a7d2298556e010d3b30487118081aa244aebbd22c0104b9b8c8008c8a2acd2be33008c8bca8b2b5f140940a19e484aed91a0040ae462a8fbbaa61020c511124094091a84742ed55a2c01053ab8c87100c9d92aa44e3922823020a611d7942e61010e61154b008271aa8941abb890081aa463a6b3ceacb2a240090f02893b468919ded02893bc68919ded30044b32aa7c669100c45328e4ced134ae8009d48a88c62a22202a8919d7b29e22026881995509006126683ad5611c050a66a22d130082922aa8beed009483520f2b65723276550117a046239358580b6c8c2921a61029071156bc1661024e6111475a6c010d1a2848509006128683ad3611c050ac692291b2a2220188919d5a21e23024a6121780082322eaa3e4d252375480f6a046042b73484d2bd0a1ddb2ac166011c9b80823220aa3e4d05a9154c871a58e052375484f2b50605e4fa44871a54c1ad30bc9a401a8f011cc54ec919e349da2c010cfa28480118abc68919df26008271aa8942eba1a40409e462ad111812451f05dda530044732aa8da6920808552326dde73080a451ec9de2501852742ad2aee90185075e6d2aea901850b3a6d2aea9008c8b424b2b6afa0900512e673271a0900512c673271a808684ae243dab442e61024e61154a8086742e2449aba090051226732d3849a2302e8511d5921e2302ea6121590900512e673291849a2302c8511d525a345480f6a0469090051286732d1449a61029071156b8082921e682eadb8082822a672e6d8890051286732d3ba1e23024a61215b89005124673291bc9a230208511d505a345484f2b506a49a61011071156046d3554871a58e98086742a2436eb03e91b4c871a54c50082a21e684aed12006bc1ae9d565201959a63758cef34002921aab51e564eae0104bbc0c80088cabaf13cd2b01046aba706dd690088c9daaf3c52b01153bc68919ded0184abd26d2be2964d42201c8a1a17436461029071156056f03484d2bd0a04ef4128cf2b510b88049b22eaad27052f154c871a58e45040919a4742eb008d2bc2af2b569bc66c0104bab8c8,
  0x120c0b3a046526b854ce101166115283848302d2511946500430aca821d374c48302d051194440ce1025661154754cc1021651112b4ccc101d4511103384092204552ed010c2b39885ce9133840822a454aed33802612c892a9134002611c8a2ad365804309ca9221585448301d251196120c083a4465aab010c2741885d6d34484a30214611d6848ce10116611541408042ae66524f9b1d50104bbc0c8ab8d0201924095681802b3aa85119391840a21e462ad1740d22019440956a9802b3a6851191b88c0921a4742ab246575500f6a04699840b3aa45220db88c0822a463a6b9280440aec71a15a280440a4c71a17b8880a2a2673269010d050a556a1f7646d30104bab8c864dd50104bbc0c82026c546c919df4b440440a8c71a4b6115400a177a0d248e505d1a401acf12006a2ad071193302542418b1a5d610288349cd2ae1761293558117a046730d0202d24095453048202d2819d534112009d7a288c55048202d07199312006b2a907119393606ad96023923b3993010d1a28485584820192819d520153b31c71a6b020151b4d871a6ae63ad3010d1a284874195010d3b2848010d0509977a254010ce50a556a21734802b42aa611c9754809d92253227302542418b1a5d785c0491a8c5090f85c80ab92253267838d22019440956b284820192819d5b12515500f6a04674c80bd122532275500440aee81a4db82753408b1a5cc902b7128cf2b510a0257128cf2b51005c4a919eca2225992915580f6a04615c06a2a707118964c80bd222429e75580440a8e81a4d982f53404d2bd0a93502bd1e022a2753c482029281996a3c48201528199648dccac2e401a4b120c0b424463aab95c482015071994922ad858455b8c054848202907199674196010d3a284833840b42a45224dbc28d448c57a840754d02019240956010c2b39885c293120c09428463aeb950482015071996892d3650095b8c25500440a4c71a17ac1a2302c8511d3b41a2302a8511d3bc1a2302a8511d383aa030ae45224daba6030ae45220dbbaa030a045224d232a050a26922cf2312e8580bac8c255a2220188919d558d30bc9a401a8f43da61029281156935661029071116436e6102507115482ee61024e61114936e61011071154610149d92a7c4e30114271a686c2f575ea61020c511125522c01053b38c8610149dd2a7c4e344ae23020a611d585ea61010e611520094433a4c4d61734ae0409e462a913005075e6d2aea90114271a686c2d575aa6009909208a3008e856491aeed451e23024a6121795da6101107115450816a4dec49e2523a6c55811a2046756e6009909208a7566c010d1b2848,
  0x5459601053ab8c8546cf450456c8c024693658095b8c2ab004309ca92217808c0abae464d2b246f3650095b8c2b180261288929f143e8d958455c0c050880ab26675d315088063aa685d3374048302d25119484848301d45119620193b454919df412006512ce9b23401046a21506c9f6120065128e9b23748eaeb32660115148eeeab266011511200481a4cbb9740088c838d55de48101569510f2b6061200481a4cab97710116950cd2ae0e0088c339155de12a2aef448456c0c010156450cf2b6505599101053ab8c803ad3854cb2b502008d2740974d58a2299375809ac0c20388c128d4bc9105519101053b38c8638d0202d2409540299101053ab8c8100ce9410b2b69655a8f448456c0c024af1650095b8c244aad858455b8c01008cb29113be9200914558913cd8e552ef448456c0c09228d858455b8c042a8f958456c0c0019d5230538d9480224d850455b8c002a8f448456c0c0702d3854cb2b5026440430aca921d564c04309caa2217202cca454919df248e6cb3aa401a0b48e6cabae401a0b7300430aca922154524d858455b8c082cce1025661114aacce102166111274d96010d1a2848856ed448c57a8407300430a0aa2257b3004309ca92215934d0101167115485e4d450c57a840]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x5ae8411bdd9007251041443820a2be0f553807791880b7f601b87a80c277205d52e80b737805b9c80a3c6e016b6b0038ffc13c7e20877ed03ab6b01d5b5c0ddb8c0463ff02b1f88118ff408c7fc03bc6e016b6b805b71801c7fa00e3fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (40, 0xf2b6c0a15cf8544cd82926870b2f2a05703b850ada827478e132712894d6d04aa1cc24c08011f86c08921b44380102048bf0fa43b0795ab42890021447fc0ecc23876611839232e1c91960da875863023835e1b615c0c80c604685702d43290de18c0370bb16505978302b81e41447a409cd4a84e6a4c273528129c3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x20f954859795cc5c6c235187930f53f18286b8bfe8b65aeda813a45e9742ee0bfe8025ff45c2d774716bba4466e8ca5aeece2f365d96bb6404e917c5d0bb92e7694173b398b7c7b25aee532cf3011613aa4ae63c05731e12b56b195ab588abe832542bb12a160214cac64a562a6516c4612bb4e133deb85a90562b91bf287b9193ddccc47e3381e58f6273afe11d49e08c2054454fc026bbe3933deac84ee2c4b77bf25380312562c892b1c249590d24ac7c123b07c8ea4f246102b22a34c911defc87ef1042772320f911907ca9c2cbc242576972036ce8fbd4e07e91002048be1f76d40f7cbe878db343bbcb91dde480e98b0c2ec5963992c61cc9628e1d2446e7dea3645b41a8c3a8cbd0f06864103373d5197a600c6c6b861ed5c2f7320171a6e8b48e885845f42b9e9d),
      (24, 0x3479929a3cc8c68642a52b73133b9a3895daa4cdadd434322e32d39614cf154c5c6c03521c0304c38079de203cb2164610ac323aab133df4494ef9448f17f0f2c8691842b8b7c7b86377c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x47f1d6a3bb7811bc7588c4ac9441d8f229ce9917ca6c8a734c44bb282208d4d04b6fa1e54fa43c81e1151a2d0ded2085f1f3422d78a0dc18d04b2e082598140c8742011afcfedaa47f6d4f3f31221def84cef7a147427c1399bbb9d09f7ce66f2a7643ac3b21e89d0a930e6718a742a64399c681d90e4ce8543c7338a23ede8b1f6f3f0f84e187b37123e13949ecdca4fb79be7c26ca3d9b531ea5bd4f52d027993193c4d811e64bd4f135c877bdfe3bdefd9def418e84f807337763a13ef1ccde50ec87567643d03a15259cce310e854c67338cf3adfe59d0a874e67142720e2d375f0b1baf740d64fec6c43c13621f09aca9e0d887426b2a8838de961c6f6bce04e8c71bd5a3813bb1be5be8df2d7a6f9350375f011baf714da23a06c43c03621f01aca9dcd57eca6998ba),
      (32, 0x4539a6a6fdb012247d29af1070f2a7f1c843511fc75c99772942f8fb2116c0130e9a87f6df64bb07425846411fc7587f6df73fb6f91f989151de3787f6b404aa92225043a11fc7567f6b413fb59f24d6c1d25dd8e8eeec04891c823bb5244e8d7e900bba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 8 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (32, 0x50dea006305693f7d4624c1194fdeeea78dbed3a4f7e9c377550de6b86304e53f7d3418c17850deb6a86f5b03182f218c1774fdf5509304d94179ac24c13412609609304a93f7c409c36e04f1b59278db253c6d909d26fc4e1b6e1f6f400f84e507b3727)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 5, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 2, 0, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 5, 2, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (38, 0x1524d82a2c9ed5529e2a9f38e95d55b4a414c755237f2b45245562680ab135e5613682b09b3d584da2ac26d35613672b09b495858dcab13255589a6aa49b314593d8aa543d549368a8b2d0151d132a2cbf8516586a9f38e54c42d0a5b031520a6328aa965454f98a2a76b51cb3828e59c54597a2a2aa2b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x2c46b0560394eaf34f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x5a6d8c29f38b981b8a0b4c3b6661f08b5d595169b6e0d677dd5a6df23037135aa71f6d457936a2bc3b515e51a8af7cd3cc46691e8db476625a02e02c94723642a9f32154fd9eaf28b4db73677579ad36f9d69b634cd46f7606e28ad30ee5987c3ac946046429f4a9f38e1908e74c94726642aa029f38dd9543acc9503b642fba32ed0fd97688cca988f5ef44331f4ab192a072c85f736274a931f4af189d184c6c545590d91ac87631643b08b21d785ad6532c8c66d6b594eb231945ad6542c8c695646318c5f0ec6271d32d36e7586efe0c26ce560f8f9303712981b890bf3e4d5e6d572d36ef97c9044b4dbbf5b29ec2f78dfd79b342bb76d05c307a2d94f6574c5e8b4db5b5cb17c2e183cd6ea19cb59abf5ba8682dd433d646ea2b653d75acd602d36d7167ceb2b23752),
      (15, 0x33d5e4579b380d977ff5e6d7334f3121a47a34d1d98a680b8032540d569b410c85f7167abc92d36dc5b0f098b4dbe5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 5, 2, 0, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x1b669a8dab808)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x35d55d569b412dcf24853e6dab7792d9bdcd48b4ecab6ef171b778b9169b498dcf0ac5a7664b73c2b54f9b5ea7cdac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0xe9bffe70652dbafc271d59b64e9c00c7065c43a1c951cfb898e0a95a735dfdb872741cba780e6bbfa7065dab974ef9c62496e448097162efb8c4931c1976ce2c5de70e507b832f19be8deadf46f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 5, 2, 0, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (45, 0xf90a737c02fbbdcb9d5ff3f22f1945e7855713b52f95f214eaf805f97b9738bc6517dfc9560fc12077c83323ee4829f20ccaf520847a4a183f66429e14ccaac26d47a4a16bf048155858def39c867dc9043e917c5f214e0f90a747c02fc3dcba51ec3d14f520837a4a1cbd250d1e73914f2191178cc89bc65175e14cceef219a777269bbb9045da97c8ec0b08)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x79ce30438498214487f070fbe8306fa42c8c65e738d90d1a12861102c2c8c6a1448810545dd81126bc20a85a12499d082a178387ca41836be0a8c8f04e87c819ae2c08935a02b5c300e94f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (65, 0x1303397560caa4bebbe25c62f51ee5148f728fcb6a0865965a72dade996596a4aecb5255de091ee51394b1e12b065595832b0ac1957560d53ab06a9a26cc3728ade9945410c95947e4aca292739fe9371e1495944e48de091ee4e28f726748f940645a6ad215d549072ddc7d4d5a3dca411ee51e8efb0c472127e1033cb1819018c0c8146ecd5634ca031564ce8c0cb2466635e3032cb181aee8b99aac55938a2aca3d16dd548ab290450752a283a93141d4889b311c4d96de2499d911013988024b440127e1f8cbf0fcf96)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x8598bd420679e625df10a339791f288c2069c234c8cf1a6511)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (29, 0x13de4ea9b1b7a4d8dbd60e209f3de43f9e37f44f1bfc602b5e93b9aac819ae5ce89472744a370224e19cda17ce6d03273681d39b40d9c4d55cde82026a5545352aa79b20073e42d326a554b352aa89a21c2cd10e126727b1329c36)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1284
