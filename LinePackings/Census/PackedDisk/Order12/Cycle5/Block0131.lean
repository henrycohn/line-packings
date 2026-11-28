module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0131

private def images : List Nat := [
  0x118046522f4ae761100654ae97b6b00598474d271aeb03100264af57a571130c075a7149575130c0b522f495733308075a7148d75130805523349df711006532c99c5f402046552e57c66c11006552e98bdb21180485aa95b5f23100283ab34adb76095601a457d5303100275a714adb5bb563abe48300907100285aa74adb200912232cbac4ef1180444aeb6be347008c81a54bac693080484aef6ad35018041224b6be3403563abe48300900094c01a457d53001002752674adb0a2880b49ed38d3102880a49ed38d311100642a938bdb70204622a8d7c6761100644af17b57511006532754c5f711006552334bdb762880b522f38d33008ce61157a453330804742b76ad33028806522f38d3300804342af6ad331180483ab34adb71180475a714adb56008e50917a44f37080432251bb5753284044af1795b5138c085aa9595b23204084aef6957531002652ef8a573b008c5091593cf160804342cfaad3313080552e989df21100642a51bbdb50308a11a09addf2118045224dbbe3401848232cb9c5f4100d042a93bbcad008ce22a8dbc53301154119c99ddb092040852e76956e3100283ac9aadb20288c122477deb030804742cdaad333004883ad3aacad0100612a898bdb211804442cbab5f20008c5091593cf1018041220bab5f20080433a8d9ad310008e5090da44f30284044aa7795b0000d012a899bcad0204084aa76956e0100264aa78a56e32040742b7695730204622a4dbbe3411006442cfab5731288044af179db5010023328f8a5731100672217ab573100ce82254bb4ab3080463ad59ad3131002732978a573138c0442b3595b71180443ad19adb5009c4342a95b6f2202cc552233be482018e55a633c6880098433a714aeb6120805329389df701102942eb69df401102542b369df7011cc342a35de4875ab382ca76a0405584801a056d66e708c0b32714957510184552293bef20188c12a497deb012154011c79ddb0018408224f695750184042a51795b5008c083aa9595b2b527172ca76a040408c083ab3595b7009c62326b4c6f430102849af2aeb60104a3220f6d67671840822576957510144449f13b6b6018407221569573008c043a71595b5008c073271495750120e34ae35b6881280441a13ab5f771880b327148d75030462224bbbe3412156011c79d5b00308a122477deb0120c083ab3595b70280411a09ab5f212006511959c5f750880a323349df75580411a09ab5f2019422328f8a676128c0442b3695f7b46b372ca76a0405088063a7549e3781880732b348d773384082257695751400641153a3db7008805323349df5010c263a755a637,
  0x11965091593cf13008c1220baddf2b28806522f38d3320048332cf8cd754080433acd9ae34200ce12a898ddb251002652e78a66e1008a33acdacd3111006532898bef29d523badd03008c1180483aa95b6f25008c11a09addf2308048224f6aeb61100642a517b6b630804722156ae7711006532334beb611804732714aeb63100262a8f8a676008cc2220baddf2308047220daae760008a119c99d5b01100642a0fab6763100254aed7a634100cc22a497deb030804442af6ae76]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0xa46ab13dd670554e90554d104e98112d05c033c060b53dd11e3b109cf4607d38f108aac0fdf900e0d460d8e1c033c07020df80c83d40d8f570c82e10a46fa033c040b539c0a46e109ce1408d38b07d38b06f5910554bc04e980000da2033c05020df701036b000782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0xda0d80327a12ee4ec0da76c07e91b03279e2d4a602c5a860dad6b00207e03279d2b998900134b07e9152a274429949c28930721d9cf1cc6b41816e127cd9226f5d4255d3f2489bd1816e32364e112d0570b54cc2275c1108a9721df200e0d3c20013d0c83d21f048d1e83b40c82cf12d07c1cc5e21812b10b53fe1df58c1cc6481b3c041a539c1946e11816e21719631600cf0c83c715836114808d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x31933e39206c388d943705bd3608ae360ad6360ac3330de632124d3580d92f85cf340634330de9321251319251308de92f8634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (48, 0x542d6b52ca6058da865764ec56691b54276c51198956691553934b55a79e55a7a155a79d5420d853a07e52ca6d504b135119975027ab5027ef5027ed4f494938930b4527a94e9dad4de9174c135842a07e4b598f4a96e2481afa49982b481af942c94c47e954461d6c4516f1330de444bc02430370428da24183a74083633f00d03e84523d049c3c04063b013b3a8131)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x754af276bd4c7527a95fb1f65fb1305fb2465fb2526b30ec5fb2ad5fb2c35fb24c74a7ec5f9d9a58eccf5f9d6e73f2095f9d9f5f9da56b1d6a71e4035f9db05f9dbd5f9da35f9dbb7273865f9d9c71e9175f9dad645129639af744bd4c4e9d9c70f3864c16c44c20d84b59904a96e36fefa549982c6e1afa6dd9956c6ccf461d6e6b3d3e330de844bc1a4183ac4c0e1c4183a66a84045b032d3e84516985513c040768046e67849a5fbd2a4a96e166982c6696f666982b5fbd3f6696f25c833b5c833e5c833665811b65811c644cc663ad6b638f576209125d27064e9c7c5fb1e64c14584c20915f9d996169545f9d6c6153e15f9d9e5f9da45d16876045f25f9daf5f9dbc5e8de45d3be94183a94c0de55c82cf5c82e15b02355a8d51598ac5),
      (2, 0x6c6cd1775adb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x541af752ca6258da825764f156640554197151198f5664025398e155cae855caeb55cae752c9e67dc9ee5127ab5416c454135839130b52ca6130c6b85764ef30c5f639123951198d30c5f57c91ff7b8a977b8aac7b8a8f7a861a7a861b52ca6e79e3eb51199b52c9ee79e9045127ef7846ae7846bd511999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x8292277a86198106198012277f86337e0633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x5419125414583912097a85f5904aa99027068c29065fafac8fafad8ea7f48c1a008dce935f9c895f9cab5f9ca18db1e65f9c7c86861a8c3c1184808f84807a8b07828685f58a12558945eb5f9c855f9ca8888b0f87948654209186861b8512688480908305a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x95927793460198c9c997c5e391127596be986697886697899112656697a46697a56697a366977366977295949c94120293460092990e481915911256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x498b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0131
