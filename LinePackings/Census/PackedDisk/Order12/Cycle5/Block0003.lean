module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0003

private def images : List Nat := [
  0x11804652295cece1100654aef6d6080598474d235d6063100264aef4ae34130c075a692aeb0130c0b52292ae6e3308075a691aeb013080552293bef211006532d38be8802046552ef8cd8411006552f17b6481180485aab6be483100283aa95b6f26095601a4faa6043100275a695b6b0bb563abe46012097100285aa95b64600912232d589dea1180444aed7c68a7008c81a5758d353080484aed5a6ae018041224d7c68a03563abe46012090094c01a4faa60401002752695b606a2880b49e71a62c02880a49e71a62c1100642a917b6f20204622a8f8cecc1100644aef6aeb011006532698bef411006552297b6f262880b52271a66e008ce611548a67630804742ad5a67602880652271a66e00804342ad5a66e1180483aa95b6f21180475a695b6b06008e5091489e7670804322576aeb03284044aef2b6b0138c085aab2b6483204084aed2aeae31002652f14ae6eb008c5091279e3460804342d55a66e13080552f13be481100642a577b6b00308a11a15bbe4811804522577c68c01848232d38be8a100d042a97795b2008ce22a978a66c01154119d3bb60892040852ed2adc63100283ad55b6480288c1224fbd60630804742d55a66c3004883ad5595b20100612a917b64811804442d56be4a0008c5091279e3401804122156be4a0080433a935a62c0008e5091489e6c0284044aaf2b606000d012a93795a80204084aad2adc60100264ab14adc632040742ad2ae760204622a577c68c11006442d56ae6e1288044aef3b6b001002332914ae6e11006722156ae76100ce82257695753080463ad35a63431002732914ae76138c0442ab2b6f21180443ad35b6b0009c4342ab6de48202cc552277c9022018e55a678d1020098433a695d6d012080532913bef201102942ed3be8a01102542ad3bef2011cc342abbc90275ab382cad408065584801a0dacdc4708c0b32692aeb010184552277de480188c12a4fbd60812154011d3bb606018408224d2aeae0184042a4f2b6b0008c083aab2b64884ab7434ab71802408c083aab2b6f2009c6232698de8a30102849a55d6ce0104a3220dacece718408224d2aeb610144449e76d6d0018407220d2ae74008c043a6b2b6b0008c0732692aeb00120e34aeb6d1021280441a156bef271880b32691aeb003046222577c68a12156011d3ab6060308a1224fbd606120c083aab2b6f20280411a156be4812006511938bef450880a32293bef25580411a156be4801942232914cece128c0442ad2bef295217434ab718025088063a693c6f481880732a91aef2338408224d2aeb614006411547b6f200880532293beb2010c263a6b4c6f4,
  0x11965091279e343008c12215bbe4ab2880652271a66e20048332d19aeae4080433ad35c68c200ce12a91bb64851002652f14cdc61008a33ad59a62c11006532917de489d523badc6011911180483aab6de485008c11a15bbe48308048224d5d6ce1100642a4f6d6d0308047220d5cef411006532297d6d211804732695d6d03100262a914cece008cc22215bbe4a30804722155cecc0008a119d3ab6081100642a156cece3100254aef4c68c100cc22a4fbd60830804442ad5cece]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0xa46ab13dd670554e90554d104e98112d05c033c060b53dd11e3b109cf4607d38f108aac0fdf900e0d460d8e1c033c07020df80c83d40d8f570c82e10a46fa033c040b539c0a46e109ce1408d38b07d38b0675910554bc04e980000da2033c05020df701036b000782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0xda0d80327a12ee4ec0da76c07e91b03279e2d4a602c5a860dad6b00207e03279d2b998900134b07e9152a274429949c28930721d9cf1cc6b41816e127cd9226f5d4255d3f2489bd1816e32364e112d0570b54cc2275c1108a9721df200e0d3c20013d0c83d21f048d1e83b40c82cf12d07c1cc5e21812b10b53fe1d758c1cc6481b3c041a539c1946e11816e21719631600cf0c83c715836114808d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x31933e39206c388d943705bd3608ae360ad6360ac3330de632124d3580d92f85cf340634330de9321251319251308de92f8634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (48, 0x542d6b52ca6058da865764ec56691b54276c51198956691553934b55a79e55a7a155a79d5420d853a07e52ca6d504b135119975027ab5027ef5027ed4f494938930b4527a94e9dad4de9174c135842a07e4b598f4a96e2481afa49982b481af942c94c47e954461d6c4516f1330de444bc02430370428da24183a74083633f00d03e84523d049c3c04063b013b3a8131)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x754af276bd4c7527a95fb1f65fb1305fb2465fb2526b30ec5fb2ad5fb2c35fb24c74a7ec5f9d9a58eccf5f9d6e73f2095f9d9f5f9da56b1d6a71e4035f9db05f9dbd5f9da35f9dbb7273865f9d9c71e9175f9dad645129639af744bd4c4e9d9c70f3864c16c44c20d84b59904a96e36fefa549982c6e1afa6dd9956c6ccf461d6e6b3d3e330de844bc1a4183ac4c0e1c4183a66a84045b032d3e84516985513c040768046e67849a5fbd2a4a96e166982c6696f666982b5fbd3f6696f25c833b5c833e5c833665811b65811c644cc663ad6b638f576209125d27064e9c7c5fb1e64c14584c20915f9d996169545f9d6c6153e15f9d9e5f9da45d16876045f25f9daf5f9dbc5e8de45d3be94183a94c0de55c82cf5c82e15b02355a8d51598ac5),
      (2, 0x6c6cd1775adb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x541af752ca6258da825764f156640554197151198f5664025398e155cae855caeb55cae752c9e67dc9ee5127ab5416c454135839130b52ca6130c6b85764ef30c5f639123951198d30c5f57c91ff7b8a977b8aac7b8a8f7a861a7a861b52ca6e79e3eb51199b52c9ee79e9045127ef7846ae7846bd511999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x8292277a86198106198012277f86337e0633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x5419125414583912097a85f5904aa99027068c29065fafac8fafad8ea7f48c1a008dce935f9c895f9cab5f9ca18db1e65f9c7c86861a8c3c1184808f84807a8b07828685f58a12558945eb5f9c855f9ca8888b0f87948654209186861b8512688480908305a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x95927793460198c9c997c5e391127596be986697886697899112656697a46697a56697a366977366977295949c94120293460092990e481915911256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x498b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0003
