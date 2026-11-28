module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0330

private def images : List Nat := [
  0x8803398b4c646608045225583848011523562c70086121cc9ae34809c6012ac4cd6c99154881e81198620048549f4880440198a8a5f2139860126aa452401848839ab9d00022a2f03502309040198a8be920104674d0dac1528228d78944018041199342eae8553361011129e7120c0231d35d60c71155982281184a200ce64d31a2840232664d5d012806854934b98ca1002429e78ceac22a7103d0233648a3e2251006018024488f8a9820208a7c8edac010449af128803328454e207a04601048854cb9b980100ce991316281040804928ef68940232269d5c81280474cd56c10670048912b15304e019932468a419c0232628d1487018454ea71a6024008aa1a33638480119434d6e84a081009451ded1280464cc9aba06708045228d94048019d524e2c509c60114c8a675120c0231d15cea0208ceaa16d8499522a7103d02300c2011487b6500308a9c40f408c061002429e78cc04408ce82db5900861220e6ae7412080331547ca00208cc8a27572804119d3455b0535f59205101147010c2439938d140100cc891f25200201993245ea4204022a46ac58e20048854d35b9938d14403c4869c041199444d6e8004022a468a58e200c2439935c68011804531e98cc80818489bdb55900e30913836ab70986012aa8cd35130c024d4f8a682618049a9f14804c3009353e291214401a4c8d5e811804531f1a4d023008a649f4880881198ea466b201861222eacd60130c0245527a44882880a99927d5e464a204acc21218401a4e5c6a02390234d915d448510069322fa808f920553416d012b040a6672db1791549812c308487a880a999388912510153322f1500464cc95ba13056061350f2acd20091423e2a609460118e8a674102b2411ea89dad349020548a8bd8271006ac1699d04c200d372d3114804650d14adc2430c0251527c542610069baa98d04a200d164d2f7c48aa4c096184c32880151127c4d000912255ea63e24652604acc215080331497ca0680048911f45304a3008c7267580aa033a644c58a6194400a887c673328801510d7c55123293025c6155e454a204b0c2120c02298f8ce927a215688ab3024f22a9102586101e454a204b0c2338024409592982880cca11f25205301994245ea40a4022a868a58e120c0229927c686608045228f9420692040a914f6c9e4652204acc213880331534c682430c02514f8cc0f232510256613e44552204b0c2,
  0x29b0c0245547a454618048aa4f48090408d572e6d120803398b8d2402204663a2b9d5861008a445f4919c81009054aad8cc8aabc0d408cc308045228f94193a28808890f399840090a8564f8cc8aa3c0d408cf6a255889440184e200cc5263494810408d5595af5098401a8e4ce20238c2451ab9c40292888ab4ef8804c200d25a62f128c0231d14cea2a00cc9922f5224251006a3131789060114c93e9114006754934b140230c2451cb9c40251006931317d224549e06a046a01c61226d2ae26608045222fa4a7122a8f0350230a80332247c948819020124a7d5a660804521f59420d44aaf12880330c40090a7c693001c61226d2ae2241804531f1a4c408208aabced98224549e06a046]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13200 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13201 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x108f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13202 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13203 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13204 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13205 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13206 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0xd86e98b828d85a585c2b39dd13a60d8a0fda44a58a8252c53129629094b1604e82e423422b12962b86c3748361ba21b0dd0118e2201424bc361b621b0db21086ce06402043200fc1f11e70e0c1987060c80a15e21b0d530d86aa86c3550361aa41b0d510c80340245b08122d86050af201808085ca0a0281508120f920886e903c2e1418587c0a351b0492e28182f600a161c030245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13207 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13208 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (84, 0x1a94ed06c373446386e1b0daf0d86d706c36b4421b36210d9a1086cc8843600421afe1b0d890e0c0486c353c361a9c1b0d4d10867e88433f0361a100916d4048b6a8245b4c122d920916c8048b6387061a81858780925d60492eb8249754124b960925ca0492e48d4b0bc361b9e1b0db00d86a80245b280c22f43539fa0d86e708c710c3830101c35321d0dc48e86e3c7017ac380bd51c05ec0dc4ea06e274c3713a71b89d48dc4e946e276c3713b41b89da8dc4e846e273e2318ca118c6a8dc4d946e26c63713641b89b30dc4d886e26a8371351188bba0c45dcc622ed4311768188bb48c45dac622ece352c3f199a910c49b6c624db43126d11893678c49b40624da43126ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13209 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (65, 0x4b2d3b141d149312b64507ed44c4ad726256d13cfd2c98958c4b406d11a11508d08443200ce140a850907c984436c89236080509a10d86838143bb00a1df837139e1b89a80c45dd8624dba3713a01b89a991855048c2a7e44527f141fb3894e8844a7440253a1f129d1208d08a44a744619007d0c803300c0408241f22110d550181239087c68843e36401b3a200d9c9006cec803688421f1d200da1864007424137c3f16c30f8aae83c3dec7a14b03d0a69188bb28c45d8c622ec83117661893660c49b28624d963126cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13210 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13211 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (49, 0x210d8b1086cc08435f8421af65a0b6f2d055608433e84219f6210cf3308b5f1845af4b415945a0b863092e097869c4b415aa5d0a3d2e85749742ba8ba15dc2109702d052b9682984aa1fbe550fd42a87e99543f54aa1f9452134e2909ce1484e88a01a00500d832806cf9543f48b22a0a550fc9290aac9403c98aa1fa252150e280754164564cb22b2a570f4e2a84ea954273ca42ab8500f78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13212 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13213 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13214 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x620ce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13215 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13216 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13217 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13218 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13219 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13220 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13221 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13222 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x1b833b0dc19da6d159e368aa31ac3dacd61dcc690b2233053a19829d4ca0088650046)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13223 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13224 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0xf425ca780f713c07ba1e03dd4ee2cd275125b3a892e9dc59a8ea24b871002a38805f9c40300e623ce7100c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13225 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x12c1ed6960ee64a853aa4c3dd520479085211c42909421484750a425285212142908f21484a90a42449023ca4811e3214845d20478e85211a429093214846d0a424e8521204705912300119140182890ced4487b3a183b850c1ec28520d1418589a040204fc15067d003f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13226 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (84, 0x7409143a043ddd01f689b0f074d87cab9c6a05ca6e1ce30af0550ebc2a90f994a2250c62bc16d2d51b860705beb2b8ac28e76b3899354c519a46818d2340b6e27b6ab0afe1b88e3cd531386d2d3eb6581bd4eb1e8ac28e46b3894b54c515a4893ad2449c68a83630565559062f6c831795c4208b20c5e99e0586b50f1a57b040b305491960698bf71c56418422780c1d8c2266c404465488b92a445b95222eac203484f01833080d2582b2c8bf71d1581b7eaf4abd144681ea2340a511847a88c239742494b884105bb434288d03544681cb51102598eacac0dbf95ec146af40f95614762a86c415217ac9d031d539d02a94aed944893ca002be4f02242740c61365516982a93)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13227 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x1d81f40ea9149)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13228 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13229 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13230 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xef11f07788f0bbc4789de23caef124b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13231 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0xf32c1886177abd0c649e657ccf32c25861562c2cd44de658051829608c14afc2cd23de8632f0b35178b1c9d3d0c62a2c7276f32c2a7b9cf0450cd5dee7d06f44170799604bdce77e2458acf44c1c8498c83f0a06de86320f431845d09264402e1a1263270e351d86177c0b4b0fde86330f431937a18c33d0c62d6a2499093198871a90c142c321855990b3522859a90c2cd47612631700029983013b4143be9e89835020ebf80014c3f8056de6583afc281f7a18c7bccafbd742496fb0f797996173dce775f014ce0c2c137b9f3ebd105b9e65826f0003f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13232 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13233 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13234 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0x2641ba42d2c3e859a8dcc460ce623065220d529106a8c883552441ba2f44172970e2248837422458b1122c57972115cb032822458b32b0d4a940122ca004060a1f24f44c1b939fb4c702bee2458ab122c5289162a448b14e3400d11222398e058846801f9f85051100b859208f3c88374e4215080c2c2e8f1ceec4883463816271a0081)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13235 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13236 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7405cb3a02d123052bd461a73a2856dd142df52c1509450a67a28541d08cd166a74f33928129b185b4d8c2d66c6159353a4f9a9d275009cea804fdf3630bb9b185d4d8c2e26c61733630b79b1856cd8c2fa6c617b3630bc9b183c4d8c1de6c60ed3630829b1840cd8c1fe6c610136307e9a9d24cd4e9226a748f4027e39b185a4d8c2ce6c61633630b29b18584d8c2ae7c678b3630759b183a4d8c1ce6c60fb36307c9b183d4d8c1ee6c60f33622d99b116c4d88b5e6c45bd3622dd9b116dcd88b726c45b53622cc9b1165cd88b266c45953622c89b1162cd48fde6a47ed3523f59a91fcce4a0a278583b3c2bef9d98c7ce4a07e6c42453621219b10904d884aa6c42533621279b10944d8849a6c423d36211d9b108dcd884726c42353621179a91e44d48f1e6a478d3523ca),
      (15, 0x1b83680dc1a026e0d84a4870bd243974dc1e4e6e0ea9a487a1d243d88dc1db26e0f583707bcd243d86921dc26e0f67)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13237 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 7 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x5342e5a9a172b4b0b85)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13238 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13239 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0330
