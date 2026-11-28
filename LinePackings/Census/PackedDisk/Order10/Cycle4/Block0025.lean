module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0025

private def images : List Nat := [
  0x12080332717a804119915cdc850804645337184a200ce9a62c8364a100893bc043090e5ce2c008066452f51004122136adc61200674d71610ce009126c54401802441af51004408d05b5f2010c2441ab9b880309106ae6e0000453ced40902011527c5860104664a2b720803090e9ae2c008c0232295b8807184883573945440090d3bc04119d35b608001440090d3bc80122136adc6001c81008a3b44851006645f2408c0229f19b080309127b570408c022a4f8b080309109b56e01102332335b804408cc9456e20186121d35c4026180453d31202061214f6cd0261804549f11224a200cc8bde91b250510067a46b8c98401804520466466e7a46c8c9440194403e12624671220c200cb9bc48828803324f0114f408d09b4045410233a6d100d0411527b4ef6aa50408043cdaa83902010f36a9f0408043bdaa8c9020100a23e5069c6902891649e71a58e980891ae064094f300909b4f28b5ea200483be2d92880120f27b60a200480288e64a271a606728402266d300536114f8a4ef6a6325080471a040090d9280a2325079c69941a033963490061464c72ca93004e611528a540220467466d6ca077a840224460351074d650185363a0b2a44602e0e64d2530051611527a580240c243e6b6008e309109ae691b22f510060246c8bd44019c91b271510068a46c93d4401a0403e4a624670100f8298919c4034904545ed0246e5c584018040454c724670090e3008c8ac4024dc66452b000903090f6ac488180453e4c30050711934ac023288884daf7c9a78a840224402410674d6d100d2511914bc02540c893cad019c81008a834091ae2f610060008e309106ac714be4c3008a100d2511898bccc70804546487c4ea6cd24009af3aa5149002332220114f921691b6717100603a62341656a1691ba71610069808e309106ac128114f38d2c049e2441a5598cc988044c5ea9c5e02246b61a51780891ad8664e202246b719cc9880449e2a41a0a1008c9be02434c023a6b33262011517a186710024424a1c9e98b08032e126804879d4473262011478a0c014dc46452b409503008e9b5440464c724678090e3008c9adc0240c2449ab5101363a0919e067204022a4d,
  0x138c022a514b0536180453d31149860114f4c448200ce5c64c011023322b9b8ce1008a8cda881802449af511a78be4a1008979e336a840225c61008c4c64a48df19acc0230807315338d302018a944e34b9935100243cf112880341b34b9925100243cf19b004544ef409b01224f3a8806184022a2f9204a200ce9c52c74e081008a3b5b012a4f3a48012984019d34c5423008c8a66e148066452f51142610067263201186121cb8c84a3008c4c66e32002549f1611d31220d3a8804404a93cec201d03326b1a48010208229e76cc0e1220d3a88000880339698b1028180472db3618801224f8a802200cc8a5ea64804544ef40942200ce9a62c00102339656c0043090e9ae2c83a6c300891ac006115138d2e000c2441a55b8022221369dea1280464533718cc1008a7ce0833802441b2511a793e292004a6c2481008a3bcce200486ce2a2024a639233c5e76ce292004a128c0239336c080531d048cf313880331319284e019934c54414c066452f510d0009126bd44809c6011895cdc62004a9452c0388c9a4678aa6c5100243cf13384023131929c09b08a89c69120c0229f19b0483008c8cd6e128c0232299b848200ce5ce2c031440090f3c4ce40804549b064c04544ef4080c011513bd0200144639233c6510114f3b50233902011516c804309127b57001208119cb6cc48011527c5861280464a29718483008a93e2c120c0232515b9239c5ec200cb3304022a2f92050019d35a58441942011917ca064080453db28224a1008c3be6e82040228ed33080122137a84e618045453303a081008a3b44871804645730110233a6b6c048200ce9ae2c83a481008a3b60e0091269d44011c61220d5cc064080453db000048734ea200023008a7a62c120803322f92804408ce5b6706c15279d24008043090e5c64c83902011476c8483008c8ae6e01840229ed8220e1224d3a880]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1000 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 2, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1001 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1002 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x41f80083ef060951820fb518254a003f7c587230b0e49161c8e2c390858720010cbe1796582c33a4524ad0989081515fe29259c4c49089175e0ca5980445a40526a0546a70a8d4c151cf8241e5821b930fcd76086e443296506a92c0222ce0293582a30e85461b11b1f0086e8842c728858e60fbef4086e7838c31821b8d0e2fa01c5f441b4f8821b8b0437060da7c010dc08652d20d525e0445a005269021b7e0ca59c0445a80526800076c000ed4001e38003c60007500b16300743640866781118d0149a612211c2a49b0549350a9d1012205c22989821b8c071dbe0e3b801b4f7821b8a0437040da7b810dc001d0d205d6e604463005268821b7d03a1a804463805267800f2a001e50003f88007f0000eaa),
      (84, 0x2299c1524982a73e8d571e02297a355c7408a5f05461a0a8d403d01682a39d0d57250ca596355c902a35485473f1aae4e194b246ab9305461e1d2058376144748370dd6db1aad16194b446ab450d56890ca59a355a20003b580078d000e9e382c2c0e86c0d57130a9270153a241c76e8dd6da1aad0a0743446ab420d568303a1a6355a0800794800fe1001d5215249c644710b0e500a924a2c38f45872a0b0e3b161ca21518642a34f8b0e3a161c9e151aa05871a0b0e37161c98083f2c107ea020fcf041f88083f20107e3020fc1041f7a304a90107db0c12a6000f161524e46449d0b0e4e0a926e083f0c107e3820fc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1003 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] 6 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x1609b42c1360c00980b04d630025e6200645826a1801311609966004a45826819b0e22f61f85ac4f0bd87c163143206240640408582070b04083100262c1348c00968b04db1609c42c1380bd87b96314220623e5c09e4b813d17027f24b58846685c10dcc125ac5233430086e2492d63119a190437105ac86cb191b95f21b2a848c55091caa12094b1dc2963ba52c77c6ab390652cf1aace2001e186ab3801d0d61aacde003f60a20299441ef2530b04a6158329681298590222d64a615c003c2800784000e964fa95010dbb01d0d70d575204464005267000fd7001fac003a989a0fc1342002531264a625894c4a0652d325312e4a625492d30119a2b0436f4074354355c79123fa2162ea40c5e47d8e60fb1d1),
      (15, 0x64040cc400e1a002e34005a620088c40119a00283100142c103c582048b04d530025c2c1374582718b04e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1004 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1005 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (93, 0x27068c500d1a9e1a093437a2706a24d0dea15187132037a1d0de4398846c2cdd2e0e8a216b54acb088743850e6229b0b394585bc885ae52766321cc40351488845a4cd452320c76b000f1e81043c003a8a44669478cd48d187c1c76f21cc3a3616b88b0b7510be402eb2043986e6a29a508b489a8a6b419e52003f8d020871e4e9b3793706c2cc8eb1e01bc9b9361668758efcde4e09b0b593f3f167209fce413d1c82793e013a7c0264f804c1c452c3793767114acde4de1c45293793867b2f54d45241d9736000f0e001d30f65ed9a8a700d5750003f64f274f1bc9bd35148e765dc8de4e21a8a6e3ac7427209d8e413a9c852937937c7114a0de4e39b0b3b36167a6c2d78d45259a8a74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1006 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 1, 0, 0, 0, 0] 6 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x1700dd2e01bc5c037d440622880c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1007 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1008 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 2, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x15c0092b801a560268aa0e995808d2a83aa54007ca801295c008ab01195507c2a80539500bf29c2ee5385dea507954e16ea9c2de5283a2a70bcd4e17a2941ed5400c0a808354e1812942455400a4a807b94e18529c30752857aa50a914e1842942ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1009 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 5, 2, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0x5a0006b4003968002ad00025a0010ac04795809dab0128560270ac04615808a2b010f59073ab400015808bab011356021cb20e716203e2c40b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1010 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 5, 2, 0, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1011 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 1, 0, 0, 0, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1012 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 0, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1013 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1014 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1015 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1016 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1017 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1018 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1019 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 1, 0, 0, 0, 0] 4 9 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x2e830c5d061ab604f97209f2d813f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1020 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1021 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1022 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1023 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1024 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1025 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x19809f33013f658730cb0e25901cd31c232620410c408b986074b040a55f0114be02317b8772f70f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1026 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xd50901ae4d6b54a8769e156d3c2b1a010bb3b0a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1027 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0xd80901b0121360243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1028 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x7f0730fe0e25d21cd3f408a6a8484fb6b1decc00be1e257b3000f403a5e58773c0a76770a1ae61559da756b54a8975e37ae93355cc582b902bc716158e104f9c2115b8420568045edf0291b8067b6f140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1029 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x10e08ca1a10443422e7e8118d5090df0d64bedac17c35830bbada10052bcb0f0831192ee143e0a287c14ecd6a951502c70602464b98a8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1030 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x39024389e1470e04fdc211934020868045cdf0295b80464470f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1031 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1032 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1033 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xb50323680a3ed0141da0282b3015f6602ba586005869d8ae985b2c2a76c35be574c2fb29801652ffeca54ed94a9cb1b80f2ea76e585ffd869d7ae98592c2a72bceb4d74c2ea5185b4a30b294617d28c2ead53b15aa75eb55be565d69ab856b570a22aa2e8d55197a9b9cb53737ea687654d0cfa612f35015024a07053f1e0908a194c3a123e573d290a7a5214d14c6c69191dd1b1daa2135b162a1e42286d08ead8f960b1f155a8066acfca768b151314c6f67a0cb4f41879e82af2c300e76e24ca087f9615493b41d6504404e40cc9c815337141e683ea4c8aaa99154f303af66075e4c10349753d72c300a554a9ca087e939330fe02f24a07548b19b908a1f213b363e54547050f8d11931923262c5454531c1),
      (26, 0x2585ff5fdab4ae98577c2666f84cb5ec980bcad20ee6832681d5dd92fd9617fb61a75aba6155d49aea5186372159a94618528c29a518514a2e42e4178dc56dcb8ad9f6f8f5ad82ea5a8192)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1034 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x24a147c94282928507250a124a14bd750a5bb25d75d4292ba853d750a675e36385c76a9f91de0b1d39e83e7282187020fd48b194)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1035 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x64caa9be132eee686f26553684882d09103a5681ed014be4caaab19d7b65300ac681a68e9ebc9954f633af34243f67e953ab81797c2662d007566719bab84199c6383340fd667194cb62813d08d726555d8cebb9c8109322aa2c6819656b8dc9955190c3c2fed61dec9787734358c728f1c5c0dbe3cfb405098c739718876631cdfc6219f551502f64bcda00e0a463c0e60a8f178e9cf4212c3b1bf3b41f31005661d8e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1036 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x17c266b42442684885d09107a56826d40c9ea80a2b29807652a934243fe84880d43893a841d6ae11f6718dfd420f9a6028742430e980a49c8113322aae6075de980a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1037 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1038 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (89, 0x3301966602aecc061d981093301f39f842f3f08bd98102b3022b66046b3f08ba7e1043302328701990e02a78e3ea750507e98159d3033e1c044c38084e98118fe0ad5fc144541197a80ba31f0a8e3e15e3f823e7f04191f090ddc2865ece847315cedf02864e4ccf296dce09853c130c7a04d773cbfee797fbcc5a424e4cb7296cfe09851c130c3862b36e8c2bdd1855b94bf75cd5a7229d690b419c70eaf8a2ea70c2f1a61301be8f5b825c86b9ac3d6b94721686a984bc6fa3cfde9703ba4297748526e52ebd8b003b160035cd63eb5e25939335b4682764441ec8885d91109b62aa76c553485a1b93932fb4681f64440ec8882d73583b1badb5cd64eb5ac1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1039 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 8 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x3b60c976c191ed8327d902bfb205775c0a2)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0025
