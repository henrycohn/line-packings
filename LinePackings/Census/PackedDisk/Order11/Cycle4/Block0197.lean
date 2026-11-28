module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0197

private def images : List Nat := [
  0x115271850436b58204f9280461e50409f45008c3820813e4a011874d0808cd8253cee02a9030a482b6007510234d656a810a20469b4af8d0807c942434e6849a0121f4511428548034dc960910a90065ba6c9b804ac0ca121a024aa6121b05ba74201316094f38050a28889b4ef001d2408d1595a2449e022a3461804854c244dcb6524403e0a121a7a8e0b4cdcd30082829060124ca3811229861490ead00f9115169c692018aaba7138d3033aa20112c9aa06954801350f500823518a921f1aba69011878a84a6090e2024685440921c6851a55c1c69308040955719951009354510938cbab00448d5112184048cea900aa399389c690188e409536468402a93645e71a593202345090f3808683142921f464c804c68253ceea90099b04a89cd0751020308a90808938d0a34ab650804c64253ce0219d250a086d552201f58090d3aa8403e50121a7855027c940230e023a8811a6b6c0487548034d915008ca20469b970950807c142434f58900f9284869d5101288138d26d1e02490261a0b202349b14f38d240455564de71a4807d26a8b4e34ba00256465090d750804cd82544ee980958194243440849c6451a55aa802490271a0d102b0619d2595345090e202066cc52ab40682d2e21a8c888047aa4888046ac94e415a292a86011e98b0159a48c88cef5454243880919b5700c29d20869566a32620122a7a22a01288138d26c54243080919d51224d01a0bab88683a620112ca28547448032592501d5588d02b64804eab119c56c102acd603393161050aac067266c2090aa18048b26e141123008f5518683aa20112c9a852550c02458970152a18488bcad6284871012342a6742a4009a89284a448803361571a08910027aa8c12212200cb755801190c23a505d44081a889396569a12a90026a1ea80806ac94c225f07009591942434528548032dc9651934808e1ae060308a71852442a05090c2020674e938a40461dea100c245184929f10104aa38d04367474d20230f15084854a060308ea8184540c2921f5141127180a232a683a8a101844cc04532061490fa808e62046ac17275669011878a84aa090e202066cc0030a6e821a55814243880819b33418e1009355106732620122aa2048548c02519170094608ce8cd68139103009255186732a20126a8a25071975600891aa8243080819d3032b1119d35951450092409c6834067408cac9634d14243080819d3,
  0x1461308e442b3338029d18822a224180d9408eaad2364e15728803008614e8e441ab338029d58822a2021851a310e9ac48201f4519938c2424308071975011027c946855a34c2ac9b96601269a440461dea10082555c69220d101447c90ca44e68b282011ea92240511f58b12338aaa918047a62c7c8486101032ea29ba240192ca284ba4c067262c20aa8818047aa4c501848d26e48ce242a903018474c0a01208130ce9cd358808c3bd420104aac0d243da09114e30a086d5c9a4c0461e2a1004454e0ea30e9701844c28a99c608090c201c65ccce650402455242a4243080819d434d8e10091551069b2820122a7a15201208130ceaaa4243880819b57a8049204c342a064e8233a2b2a0127d48a8b4e34b9802560650912928048204c33ab012a460128c4b8149a48c88cef54d840468a121e7011543090f93615710099b04a89c02548c02458973a04026ac12a67008d05119572662011d242a8c3c40244984555e78804674944a3131]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xa2060199c8fc108178054d90002fc9800fd6c9a53664662f823301587a13349cef560840aa02a6c69921ba09cef5e0840b702a6c70017e28007ea4620cc3308e859847420be353e5c19b52d0e009686ffc10c0e45964342ca2b58210348ae23f854884c299e45141ac089cef5208409f02a68f815363c00bf18003f54269f42134fa149a73c24644172543c19261e848c80c4086094043032112134c866668271b0d20a0a50f8871878e80a3a414a0f43f307a1f941080f83986b215b83c8d84484680c343404381940b28c569685cb1142c8af8122b4f8adbd7c5026382719dd122b518892b2042c6161e8aff0e34b20681ac4300d281804a40b1932050b5f0285afc133a32042082044e3d41e17360c44c10391b901c860416ada40840a40390c1815364804aa5e003f5d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (58, 0x106c9c6b4fbc342354020d8fcd69f6c08364b35a7db9a11ab0d08d4408365335a7da1a11a80106c646b4fb20a1ae79ad3ee4d08d4c4e6ed435a7f9939bb38d69fda4e6ed235a7f7139bb64d69fd67a537f35a7f79e09630eea8fa77547e3a902a1d47e30d0cfdc6846953933f99c99fc8e0938a6e6a89273770820d9c8d69fd86b4fb53423521a19fb0d08d226e6a8a27376e020d968d69fd46b4fb3361ac2139bb88106ce66b4ff135a7dd1a11aa4d0cfde684696)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x64c03d311bbe1269f3ecf52395d235f2f8ec3988ddfe934fa45d33fc2e91add74d010ba46cd0b19290590b61991096c477ca40a6b58218038108018cb414964bb4f31a1f2988ef80c2453360c14aaf913017aae12814d6d5eab8402100457aae0e0840385b36e92e99ee4b2c94eb9509b5b35fb2d4db0d663904b31c81598e3e2cc71ed5eb478af5a3858b929abd68d95ae508ad727e552598129c58010be0a085f2253acc5a9d663d4eb314a559ef53acc4a1dc74d507cdaa7599053acc629567c9461984a30c844f0cc6a8432513c331e9e199f508649a7866393c333c9e199d4e8c1aa74d565341aea9910454b863fa44cd911661ae91335e4899b0a543674006cae934fd7489924a3c6e551a3d1a8b13c4443a2221d970508b90e8258b200203ca0536b8fc1fd67c4988),
      (5, 0xc4863d62377f24d3e8174cfecba46b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] 8 54 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x888e44001797c28818466725f002f2f00179909a5368e85e650f4224139dd18c90dd24e774d002f2c1687600b437f65962e58721e8c35ca04a0d5cd0d727f002f2d2a92cc932355c361b0b8582dc134fa1dfc72ac992aca84be6ec18c620828297046bc181a1098d018220052d82456a27f13d20601a39ba2594fa19f57e0ccc3f06665f83338fc199b7e0ccd3e867653416cafa19d87c00a2bdd7e01e8fb86f47dc471ad303bc36e1e6694ce35a6178a87638d66a9de1b78ef0dbb752dce3b52f59ccb73aea5b957432d7b996ea9ccb758e65bab732dd6b996eb8b43b02e4103b71ad1638d68a9c6b456e35a29708687b7c0ccdba2574da0aa26c863e36431f5b218fcd90c7b6ba42e354f5f8ae2ada0f0f99689121b448371a41770d20bba689128344893d66298ad120e3),
      (12, 0x27374b939ba489cdd2a4e6e9b888e42c556e7a24cf2f1267982737511a19ec49cdd3b111c89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 5, 3, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 5, 3, 0, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x11f31318c30c245caee22e54611f32188e8fe046c834a30c30b172bb9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 3, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x8c3127c8ca80240929918624e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 5, 3, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 5, 2, 0, 5, 3, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (52, 0xa2066e508602a84339b285fc8942f4e4a0fece2e56633e4c15941fb15043d0ca6b7e7172aea8b9649934f8e48c837c4a877c942fdcca17a36507eeb3e4c1a8c30780e9052250bce5285e418b959b4e1f8827ae1743610f39d81594e206266ce0f42456a09a06454618462651611316def90349c481a4be40d22920690797b395481251e58046e16328a95150c4a0fee4224719262d806a9d13c90b19a3a46971d213f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 2, 0, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x23e622b1f31138f98d7c7cc46e3e63e11f31e88f98f4c7cc7923e63d74c258da5148e528a46e924093491f838f996c5189ada3e62bd1f31e78f996847cc4523e62b91f31e38f98d847cc58e3e63dd1f32d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 2, 0, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 5, 3, 0, 3, 1, 1, 0] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x8f989247cc6f6aa3791186181942f37c5cade62e599d52817c90348bc5ca88a3e64111f32058f9905c5cb3d63a3f831b223d8d906b461860a2e56f42456e88c3126cca2c0e40d27720690a9024a5ce205dea0b4e14e344e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 5, 3, 0, 3, 1, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x2c4a0eb232a5cb38d585952fceca9b6ec4772b91964f58941c24654e1603fb690348148ca80c2c6513232a5faf8d98570a122b460e1232b5591965dc8caa6ab04b03572ee5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 3, 0, 3, 1, 1, 0] 7 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x2d09685232c99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 5, 3, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 5, 3, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 5, 3, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 5, 3, 0, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 5, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 5, 3, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 3, 0, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 0, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 5, 5, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 5, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 5, 3, 0, 3, 1, 1, 0] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 5, 3, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 5, 5, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 5, 5, 3, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 5, 3, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 5, 5, 3, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 5, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 3, 0, 3, 1, 1, 0] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 3, 0, 3, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0197
