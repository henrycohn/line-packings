module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0035

private def images : List Nat := [
  0x8866392b9c004130d15a5f274c46032292ac8054a0c1a5c61200a23e276c8480288f89db3740c20224d2ac041290f69e3203846032292ac04609487ca060008c5386981840321d02b64a30050438ab9b1103080a93cad3008e6406b9200e30808834ab3004e44cab8b0023118a4be7010088540ed9b8081180e8acad9b846032292ad634b66f01a2501844532299b88062a5119de801a04730699a9d01180c9a4ab58d338b406796081180e9acad838c20224d2ac061114c7a63248df192c06695420309149df20104c544e99b8003b5ea009050000a23c676a080509069ba2c20142419b09b802400868b16e93990598a810002500864b9b020182321707c8001114c3a62e000c2021ed2aded3c66a00905008867416d9222f3b66a00905010ce830699aa12308087b4ab010cc74c698a804509069ba2c6bcf28a802415ed3ca2a0090501182322707a8023118a8be4800904532337180d3c1ea00905009c03122a6a004909065ba2c011c6809a89284a600869c1e82314011a704b806700828a9a8008c473131928025118e4ce0603886041ab1a40e0308938d70011c2321b28a9e76ce2901163941a24014471880539901a646010ca149f14b14c110109a4ee01888149ed5c08c04d5179c6950a402192e6c0043284c7c533129003126e8b1521100c8a4ef121460426d2bcc08090a2be6c10106838ab9b002238d34adb001888141ed5cc8c0495179c69010ca149af4c4805324e1a60658da99c00471df269a00491425304403a693c4041315179d33201867406b9218a1100e9a4f184da240144719127894061206740c4032691ad92880827a1661410021a4c5b9e76c6490116378d328b00451c4e980c48a9a8141c03126a6a1235c66e0118701daf8240458d8e980828a16688d2f9b00451c034be2c0114700d698b80461e12699c049142341c202a6d2a040221523bdb0041a67012450804518506cd2e1214021a6e6c0c0241d21ada8341c20224d2ac48800c49b1ea0308613a6b4c4ce800449292c01182321707c840329122be2c100c8848ad7a8d0900447a92c00904530f19b80a1100c8a4ef1009044ced5b802328924bdb061013725633c4045184e6cd31,
  0x54804609c682080931ca3c502128c0221b07c88063a0a3cd0283902048ed2ac0c119c48224a01046829e893002711865c2481208032a2c7c802611ca3c648010c2439709b1cc342604094401102349b07a848200d07a9b350804621c684942011c869a12120c02416e6c910508133bcad409d090166611d3408113b4ab71840241a85cd0201a0a71192128803492c7c0045090c3c66e30048811ea931d0408133b4ab92804609c6820c0509048b26e00a06720ad92942300886c1f263a13598a810006409502b66e2004a919a8838043090a8b1f2340024394464c02200c87a9b000046611c882800119c46a20a120046416674804119ca6a2121400672184548ce100906a1738390204ced2ac061008e6a17101802539246400e408113b4ab009845192e9c04a200cc4ba3201102329b07c802511883be7034040221ea6c8043090c5ba32008803292c7c00a0118271a08008c02216e6c0801214c819d201046629c8848803090a8b1f2200c24316e8c8023008e4b1700000460966721e91c64b019a5011423226e6c0488100c9bcea1220402a4f3b404520509b4ef3bdb19240458dc6800449292c0289283069718c0130938a56e819c202a6d2a250699c04914201852644a97a8c01308e8a573500823226d7c006131d32a62a1181072d256c8c0130917a573600861426b4b9802184e9ad31409460426d2bcc0138934adb00101053c676a0040299119de80090603a2b2b440238d34adb000086141ab4b8c0138904adb270086141ab4cd44031d319e28819c20224d2ac023110a6be32100883416d7c840328924bdb08090603a6b2b5068080a9bcad00946440ad9b8091c5eb019a500086139ab4c440320927b570100c8241ed5cc460220d595f20288c9386981940220509b4ef7326020a28599691ce2d019e55101093c676a1440499119de8849a240144719f13b66a009050114613a714b1c0240d36ac695090403a713b0024100c8bcea1220021a4c5ba40220505b4ef01146132714bc50900c44b1ea50904032713bc00220505b4ef0104e34d698b0d00204d7957212010335657c806209487b670010c2429af8c9101180e9acad1010e818ab9b0d00204d79573,
  0x54848801a671186200528a92e88dd34b00451dc09b0901a566018801322a4b8483008e9b17001902041ed2ac06509048b26e4194204a2f2b586200527a9315300470a06920ce100888a9b240a060496d2bdc62004c8a93301880131ea4c602718134acad81902049ed2ac40820933b56e0404870166610d02004c9292e6026e344ab1a600720522b4ea128c02226e6c012119847220a33040241e85cccc1008e82173338801324a4c44e200c8929b0121c60426b2b4483008e8b173644ce9810251142610124c4ef01186149714be12121c0599840104672a08931d0618121aca84095098184719d1408133b4ab2020e6197240880732665c1025088034a2c7a0043090c9ba2a0088032a2c7a24e618101aca812006829c4649c6200524b1709320b1b90601208508133bcad]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1400 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (74, 0x122b680549e4061c8d122b661008dc11d2f70998b3116cfe10e93307655a034c460764021008de0998c30763ec0f167507d0b90fc17e0d606905546f0605490585010cb293054fe1054ea90610d30f16820f16830ec39c0549e60e008d061cd30d82490d60700cb28b0c0ee109984a0bc3a60814560b71210af37d099851080fcf081b9e0a1f7a03cc420998ba0914a808b36d0109a4018a65018bec0109be009c7f080b6c07dd7c07d1810764d906946c06052f05850302330f054fde054ea704cad60469ed03cc060350ed02d0cc02330d018beb0109c7009c7e000af7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1401 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1402 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (70, 0xf16be0f16bb0f16bf0f16bc0f16bd05546d0f169b0f169c0f16970d52a01e16cb0f16aa0f16a70f16ab0f16a80f16a9054fdf0d52a5154fb51dd3121b5cb00c0ee31d51be1b5caf1ce3aa18e31b0d52a714ecc80d52ab1c25e3154b351b9aa61b5cc115da270a1f8d0a1f8c178c41174a881749ce1b9a3f1b5cc215da281adc431a63db18e3dc0f2ea613a38606946b19a3c81919fc191a01169a61165c4615da2c18e3f9186b9b1790dd1749cd169a2f165c4715da2f0f16dd0f16d01542e214e5d114258f12de0113ab6b136a5612dc7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1403 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 8 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (3, 0x5822105821e058223)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1404 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1405 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1406 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1407 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (46, 0x2656a92656a82656a72656ab2656aa2a56cb2656ad2656ac29d4a32956ea25c21e28a402280c46279a9c279aa0270a6a26d6d024728b26569125ca69250c3724cc3624728d24728c23b10007d0d0230acf22db2e226b7219a3991ec5c721af1421342f1f73271d64d119ab730610d21ed18c155b8020a9ee155b82206a611fb4811f73301dd32a1edd86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1408 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (15, 0x2fdac42f70b52eb0a82e021f2d918a2d9d852d70ff19a38e04c2982ceebe2c73462c72452bcadd2b730c2ab0a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1409 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1410 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (33, 0x32a070334249325cd33189e635c08d32a06e334248325cd23525d5334066302a5f3189e7302a61302a63340b3234e3c0340b3b33a3ea3087c507dd4407d12633424a3087c632a93a325cd43087b2318b70302a4c3189e23087b6315a063087b7302a57)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1411 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (52, 0x226b66325c8d3189e4061c8c3a6ef5325c8c11d2f6116cfd3b2a3338ddff3189e538da9c38da380f167a07d0b10fc14e0d60670cb2940cb2953831bc0f16840610d10f1685061cd20d82480d606e0cb28c0cb28d0b711f3af1190af37b379a17081b983a49b83689ca08b36c399c9407d16e325c8e3929ea318b6f38dc7d3189e12c73433673133831bb379a1604cad437099d368a7f0cb463367316)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1412 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (59, 0x42d49c0f16c00f16c10f169e0f169f0f16a00f16980f16993c89ac0d529e0d529c3e49404394a30f16ac0f16ad0d52a3154fbc154fc04390c14394a64323e90d52a929ea1b154b42154b473f09c90a1f8a3fcbf03f09d142d4874023a7421a7440232f0f2ea541da4a07de33415a1f4088aa3f09c54023a63fca6d3f09cd3ec1593d8c323c89e83d8c363e41131542ea3d8c3f1542ee3c4bee3c4bf33d0bd13c89e33c4be93c4beb3bf1013bf1003bf102)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1413 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1414 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1415 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (43, 0x26d6754490b926d67a4490b14b8ee64956d54792c44b12a04a89404b129c4b129e1008e049d3154a89494a144c4a144a0e01594490e2464ad0481b2e4490d0464acf49d314481b0f4792d74956b5488128481b3e4792c84731870803074471cc26d6694490c046c20e4490e5464ace26d66b4580a84511164490c70002a44471d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1416 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1417 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (13, 0x4c4a774c4a6a4cc2d54c4a454c4a4f4c4a604c4a794c4a7e4c4af74c4a534c4a614c4a8c4c4b06)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1418 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (4, 0x4d549a4d547e4c4a5f4c4af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1419 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (96, 0x588b595c1f8b5a02795b809859c5295949c35b4bdb580a70502ba8528fd95ace9e5949c4580a6e4d63a15a027559c5285949c7588b5e580a7426d68350d0d326d682528fe1528ea926d68550d0d126d684528f294b8edd4956da4a0fb54b12a5528fdf4a0fc04a0fbc4b12a34a0fc34a0fc74a0fc54a1b7d50d0d453918e5324cf528fe2528fe0528eaa4a1b825769ee4a1b8050d0d257eb7353918c5324d1528f2a528f2849d3134a1b8c4b8edf4b8ee05769ef4a1b8a4f311f56b0f75631424e027f51dac6511a194a1b8855f21b55424154b1df26d67050d0d626d66f528fd846c1ef546a544a1b7650d0d7502ba95391905324ce528fd7528fd6528ea652420051da60511a2b4a1b7a50d0d5502b8f4fa3fa4f31794eb1d14e00df4d80c7),
      (15, 0x580a6b528fe35ace9b5d4c37580a695e96915e4f295dc10e4b8ede5d4c3a588b5c4cc2dd5c97c857eb205949c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1420 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1421 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (18, 0x61039c4a810e4a81134a811760c0b25f817e5f814e4a81196003e15f41e55f41d15f41ed5f820d5f42455f81ee5f42bd5f42a45f42ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1422 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1423 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1424 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1425 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1426 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1427 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1428 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1429 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 1, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1430 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 0, 0, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1431 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1432 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1433 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (65, 0x79022979020367c23363c0d06c413b749a0178de337860d977da1f7729587308997688aa7688a976087675946b7523c870232f7499fc70eea5745e3973da4a73da1273089872dc437263db71d4877163dc70eea67023a76823866f9a746f9a766f00c56ed4676e31146df0ef6d70fc6cc84c6a88b46605036b09e36c4e9e6c49666b146c6b852f6b0fd96a88b36a31bb69f2dc69319768cbdb682b6b67ca79670bd166aba8660a7065b30f65734364f31364030b63c0d36300d362822362710261f0a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1434 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (64, 0x7b91986b0ea5830ae17ccfcb8658f86b09e185d34885087884e4d9845c7d845c816b146581a3e0839c5a7fdc5a7ee3e07d429c77c5316b14666b853182b34a83029c82b24881a3fd80eebd6573498258dd6b146881a3ce6b0fd681a38e8169b780eebe80294c6a88b27fdc5b7f1b767ee3e57e24ce7d88ce7d429a7d429877c54b6b09e26b0ea67cd4506b14696b85306b0fd76a88b17c6a54682b767b90e57b2a4c66aba977d0d76573486573467a85cb7a91907a594379cace657247657245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1435 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (4, 0x86c2ae86caf47cc3087ccb6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1436 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1437 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (37, 0x8e4b837fdc55881c3c8e4feb7fd0887fd0818d98c97fd07e8d486a881c4d8810797fd0798810748b097a8ac97a7b9a2d881c458cda2d8a02138c40a38b8b838b8feb7fdc3c881081881c558810888940c98b097b6b85388ac97b8a00c989c53889421388d8c988107e8780a387086a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1438 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (73, 0x7fdc547fdc5192e53d914f407fd0877fd080979360904f877fdc4c90502892e538914f427fd0789050279793658b097481a3cc974b0a7b9ac27fdc5c8cda158a02117d429b8c40a77fdc6196d26d7fdc5f964f009540d88b09756b853395f1d895425c7fd0907fd08e7fd08f94b1f893492f8b097681a3c793492d7b9a5f7fdc449463f78cda2991eb998f90937d42968b8b8290502493abaa93492e934e807fdc3b90502192e531922a3d90502291ebab914f438f9095904eb48940938b09776b853290f1b28941f488d8cc90502388d8cb8f90948f01fb8eb195)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1439 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0035
