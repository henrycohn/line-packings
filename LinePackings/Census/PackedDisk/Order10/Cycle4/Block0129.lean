module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0129

private def images : List Nat := [
  0x50a48201e66c50283880699730104c33a334ac80619428224f0004a7120c3a44022a06921ed300506124e5a40011984839690100a7311138cc024142921af100ca7124c8a44032184929f11008871a506ac0252080799b1710105324919c80331029aa2f71a0c101644cc80540c27a1b3019cc101644c402428c0611d12300e54e0919c8c029d2444e30100e5320919c80638464c17230808239b05cc06131048a9f30100a309e86c45252080799b10288c409c684dc0219924416311808229b27c406131049aa2f11810221726bcc01391064d651100a322327b4023120e53269100ca8219279544048c28a1ed0100a30a287b440321d0549a501046429cc9c400120c05118f0088662a0893c405198483a6900886521d09b4041310a74a271200a34192794805310271a130104a331f28a40460a6e41a0b3008e50a08934c01394483269011c29b10a89c403218482a4f1008861a0e9ac00219427220d5090c301c484d42030c874a25018444418e9ac80628c28a1f301a044098a9bc04331029aa2f0104c41a2e9ac403226e541a50104a71a4c8a40001d4d1a480008c48b10a93c04540464b24e121f3201666422a2024f62467121d3201666400454102619d38090e018ab9b0727a60c59804719921012454200228464b24e5008c1192e9c04c3023253d257cda7540a8101f269d502a0406008a309e884d8674c022a20a79993008a882a2f48e6c51006121d3010ea8300c2020f5a46753080945c919e0a2026f624670288083d8919db279e0a49002749a782924009c664c40491500008a1192c8b8440190a8c9ed100cc411ea84dc2440c05119311804732514ac40331048a9f3310027324a8a44e3011064d653080463a4882c44019c892a0d320408494f6946e9a62c598041ba2993166010c400a4c829e9130c074951494c8101d0549a57808a4098684de24408059992628808c90f38e02438805999201150309a8749f069d522a040341d3008a86aa0022902619d350910201a674a4e69d502a0400090e201666404401a0a9312f110068224a7b4023314472213300488394464df269d312a8401180483a4c4ad402310271a137c52364cab3000022902619d1,
  0x10283c043aa4c40a0a010ec9388053c483b67040a4f010ea8b102928043b22e9b1c620102544ce9b04049150011511192c9b804530464ba70008cc229338bd8403a515a467008d3229317b542444043b26e5090c010ee9c04e9a0c05119150093120f17b5c4041935a4670090a010ec8b80464c464b9700118e119305c9937188040951341cc1012454a00335d32ac691290f018ad9c191998804094f14dc830144645c682c041a66c0184c8126e4ad42930043b93060953010ee4c00c21942921f150a51010ec4ba40544483bcad2281063a4919c0a240464c9af010d0121726bc90029cc44ce3048c44098a8bc10228c29a1ed732062010254c8a032517246771a6c101245404a92080699d1100d0221726bc48828c0611d371a0c1012454a2f3a64c590028090d018ab9ba291b26e510060246c8b94401802434062ae2e100c8229b27c584039538246710088341f26ac04031517246710090339b35a448838805999210112229af3c54493c023a1b0008ce5126c4c48064c4a4c4ef800d2239ab1a44e820c0511931410a3018474cc8838405919293e226a08032d401488c7c4e9101523222f2b50693c022aa2c0088e41a705b40673040491502280e9320919e02934062ad2e732662010254402230ce8cd2b031c62010254402248cc7c52b50988201e684d331b970610068c86c4b944018043304a4ce2f044e97b164009d33a62c5900240a0a3018474e064384059193201ca30a28936713a5ec590022018a309e884c068110262a4f009c83014464480538464c26d8cc6c4b944019d06188040953001862010253c000388c5a4670104c81a4e4ac023208a6c9f100888341f26ac041394c84d2710106511cc9c54262080899f3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5160 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5161 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 4, 2, 0, 0, 2, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (63, 0x1638cc320910584ca10003c233ac42c71788ca030b1c64232804320918584c90c823e1613104001008001f100016031a043c03704b0e10e0c281c184c282f58505ea0a0bda1417b036334015b8e018fd6031fb0063f5058e31018fd21904842c2638584c20681341417a40387c84b0e0018f82106820063e000c7c20704440d02501a04b02d496018f7c031ec00adbe02166c018f7a031ebc063df80c7b1038332031ef0063d7014fb3029f74031eec0387a8070f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5162 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 4, 2, 0, 0, 2, 2, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x58ce61385821610104807b0900fe0e0c66270afc2c2018900f00b19c6160ff84807a8706000b07fa2328084e16109c2c70b08042403e04807b8900ff0b19d0031fb44e16005840713858c161000480790900f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5163 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 4, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5164 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 2, 0, 0, 2, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x4e16609c2c413859e2403e4480800901011201f62403e85e07e0c8c7f138596270b0c2c2030c41041201e62f03f4504668641370c824e1613203208e88002110001820004040015080029141808282af03209a8641250b098c2000605a4d00a0c07158128282af44e16709c2cd0c82741904e43209b064126)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5165 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 2, 0, 0, 2, 2, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x765710e4eb606812e36277c0387b0d008b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5166 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 4, 4, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x134690268d226018b4b62f593472d268e5e4d1cb8ba348934730310be86017ecc02fe1805f81194085d1a40ba39717472f018fe65e2814063f880c7f22e8c165b17b4b62f51603bb2b800c5213bca003b1531232100145213c4a003b93b0ea268c164817e0962f612c5ea258bda4b17ac465031047f2208fe2232814903169205fc240bf647c3a88811b108082018fe0411fbc063f700c7ef1f846c3f0348063e18f0095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5167 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 4, 4, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5168 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 4, 4, 2, 0, 0, 2, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x2e8e5a6901d8ce2779b83bb36800c5e2818b62f61047f3350be86901dcce27899400a208fe0650208823e18ac095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5169 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 4, 2, 0, 0, 2, 2, 1, 0] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x1100d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5170 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 4, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5171 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 4, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x3c80e25001aca00389400733c80e67100c8e20181d80ec3a011a7100c4e20179c411b39001272003ce208e1c4112)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5172 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 2, 0, 0, 2, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5173 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 2, 2, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5174 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 2, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5175 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5176 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5177 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5178 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5179 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5180 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5181 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 0, 2, 2, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5182 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5183 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 1, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x1ec0d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5184 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5185 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x400a167f2c1cfe15f1f708e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5186 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0xaba875425a2284b495217c0a8a87d4e5f9290be65126e8a10bc13e5eba7cbda4e54a09b68ed30d2425ea514a937492270123a3923e5d74405ca8cb43910599a2e3c4441678868fb508d4fa0daba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5187 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5188 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5189 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5190 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x19ca4b3300966561eac881ad8e16faf5480625384c38f098013c2fc5235ea902ba791d722e52da3e65a370eb2c8d96599aac054f50967ea10ba55c1bcab7095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5191 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5192 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (62, 0x1f83e7355b7c7e0f7afc1efe04603c02cc7509670a12cfa09529aa2a25811886f9a805ace86c025d27f40d8fc0e8d4216d2842e76b3a66fba939f379a359d347cbc06f7d09139525bd2b7579575c97a955d286fb990e977e668f0d0d1df99aa72a4e76c7dceba8952f529ba4c4373295ce4d1f9bcb6b23e5d24405cee291d9c1820220fb76f2d6e8fb31d1059c220fb944167c86900d0d1f7359d366f2d18dc2519b594e3672516b3a70d56dfda5994345d38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5193 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x108e4042dc57423c0684a80612a4ec18c34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5194 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x4bab1f5096b6a12d7e0951b2a2a23811870f9a81e5d18d28430096598b2a49b250e854a1d0b4e549aed8fa1d751225ea5274987ce652b24f9eb23e5e28d03ab1a07764b63c48d2d590525b20a4ca3c8b2c68a438ece091a292a311d43673848be257156c2a2493b211e374254651162fe1f85e4330b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5195 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5196 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (75, 0x1761a42ec397dd872ebc1409761cc9a289158110fba337958013ac6e1658111cb6cde96377b2e61c15cc266b1b86d60447ac08905c608db022456e1e6dc4b055b8763b70ec36e1d96db37cda9282b424c13cc586798b1cf317469645366c932c99264dd7dfb0194b6341bec0653d790aeae63935a066eb001c55ddfdaa5ddb52772e74d84d4a3a2a85e5545ad929d611516b69a5c1554b82da9a1f9d0a37fa5a57b48a486851c2516384a3e079458e56851cace1293a0d985384a4a8365fce12859fc7ed3cc5c674d854e12769bb0d735170e67969cc421c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5197 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5198 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0x33c3bd67877bd28a2f869297352e366a5a6cd4b63a315c342bf96857f4ccaef5995def3c36ae786d7cf0e8385587f3901c669647ccae89995d0f32bbe65c3c2ac00898b6b6716d6b652e2a9d361193b5732307362cf13c7d77f8faefb1b6c662cf0ec59e1f884efe9704c52e0ada5c1354b82e29a1fb52291ea5a55f4b4afe9149361a4a6c357af8592b3078216064a8bf60a750c0c6f92644dd8759bb0ef7b63066796b4dd8a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5199 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (75, 0x1c903df9207c7240ffe2058fc7100b881615e0a02e18211c133cf7ec3cefd8a3cf0df3bc1abb78356e786fbcf0eedbb023f352e1db66fedc828fb43473720a5e6a5abccae8db4240332ba2ed0d1ddb065f995df76847fec8252d42ab37466fab002e6c5ae5b424cdb16b8362d716c5ae3d7c1e5af83d2d09346c4f1fd89e39af55badb37c52e0abb424cfad0f4ee3040db6701a687f34b82dedb37fd2d2beb6cdebaa9156db37eeaa453b424d3375fa2d09394dd7e69bb1033761f6d0939ea0f039bb0ff3761eed093569f1e99bb14f376296d093a69f1e6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0129
