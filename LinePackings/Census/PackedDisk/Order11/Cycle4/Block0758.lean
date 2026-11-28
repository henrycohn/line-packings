module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0758

private def images : List Nat := [
  0x7018481854522530308e30a8a44262720c02560a6385041804ac94c8828461852521cc052692395138cd283840226ac5090a618049d1d064d35011c35c0d3626a02386b819c6ac080136485181092848755a5201934baaa89c620224d341547940243e466d22558154798489c4ad8a8487d240334a69b98201234520cea304024e2a43933a008c3c542731428101441a40935e2351658a0134c48ca0cef5118e0526a81848a3133011c35c0d48a6602306b71a714d40460d6e300ce24902a3151100d25228e834a022a46121f4834ceac08013648530807267411a0b12a88200cd941c0231c811a7482c023394464a154aa9213080820ce009146115093cf34c680230ef5080471a4a1520868912540c0a308e14248718145118e202096504692e0674880136885118e04a8a8184801844ac1c8532604c640230ef508c89500253e2c209b5880ce5cd249b1427101441a0ca284e202483404dacc0682d2e255d0330809204a12e74019c98b08244a0401975730807552c99a0b18912810066d5cb0095471188944e4981c96504682c52428c02468c721e283655019653220e10092ab140988cc2394885413129c461914882a68308e1224b2300a8d246121f46adc6940692000223a4682989aa202736b3019654484e6c2a032cae9990dac00251542a30c02466974d91a008a3bd0271ab00090d9288814260339b559193509c40510681910708049518a33a8c1009192902449460123463850aa0c023e4a600c224a0e4299564e34011477a046839820127452011a118614948709d041804ac94c8204e6d66032ca275106012705300ca11c614948840ce900486d1448204e6caa032cb56adc6940692009302a2ca18487b1ca14080a20d280ab3019cd5a48a051e6122712b5c2ac40662e692100c540c2a3d12a4a2c121477101464640228ef40ab27c00451da814a8f8008a3b5029516c341c34900011190339499d402239068317592a2243e92019a55468261012419c28214601254639d581984049025026c238c2a291063a74011478a04a6504e202483400c119c482912ad64b61a0e1a4802440c9aa8233932035e2351658a202acc0672d2c201cc240c2a2912]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30320 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (15, 0x25cd8025cd90e4e760e4e770c70640a8bfd08579308579006314a023d73025cd6057d3c023d7b00157e00157f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30321 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (12, 0x857920857911e57aa1d245d1b826f1985c51985c3165b1a1564441545801387b2100fc7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30322 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (11, 0x244ac628421128422a244ae3244ae4275265275263244ac9244af122279f2027a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30323 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (20, 0xc6d1434812f0e53840e538506314d2e7dbf3362422c811c2a1fd52a1fd8308d1c0e52de2e7dc02c81212a1fde00148900148800148a0014c30014c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30324 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (46, 0x4e2ede46326b1666871666c64d5c881666ac1666901666cf420b974d64a84b15ab3a0db94973b60c6e010c6dee0c6dd446430846430b0014ca3a0db8243ca50e53910e53880e53934432e53f25c61666b03f25b91666d01666d3420b98420b9d1666c41560771565a74115a23f25ba3d0f5d0014cb3a0dba3926ee0c6e020c6def372644101273101276)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30325 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30326 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30327 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (44, 0x34813134813064813964813b0e53834643011985c81985c71985c44443b7675c005b7e4f0c6dfa3481273481281666ab3481253481261666c2648137648136243ca0243c9f0e538b0e538c63532461254c5725e55f25905c814f5481575f258f5c814e5c81635f25825c814d5c81625b7e4a5845c80e52e05725e354815a528a30508943)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30328 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 3, 0, 5, 2, 1] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (21, 0x74575b73673c73461071361615644215457e6e883d1665a6101b61420b831665a74115a31012441665a434812e06317a6c84116b867d6887ac101240101241)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30329 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30330 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (9, 0x826b7f82514b8187af7e18687c411a7a82f113878e78819777866d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30331 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0x8485fc8b7f4b884818868a20848600)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30332 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 1, 0, 2, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (60, 0x8486e88486e6c08059c2425c826b75c07ebdbe8d82bd7d34825141ba650ca8679e996aedb966fcb76a86996d223a09ae996d370019048f680fb0645fb55e2db55fb6b35fe7b05c157e1806a05a9da05aff4d5d0c1383e2af823dac382cab3f49ab3f48a8628ca687b6a53c04a05a8ea05ae91383df1383e0a2461e7881a3a05aaf9f38b1915c069c7e1f9b70c00015d599706c3a0fbe997082971d6d9474499326fc915c078f77cd0c72c50c72ab0c72968c07af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30333 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 1, 0, 2, 0, 3, 0, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (29, 0x8485ccc080469c7df18485fbca7af3be8d1bc0802dc76d06c88124884814868a1bc76d058485ff1666c94d5bf67362661666b91666951666d10014cd3a0dbc8f6ef50c6e040c6df10c6dd51012744432813f16c4c42cdd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30334 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30335 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 1, 0, 2, 0, 3, 0, 5, 2, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (34, 0x1666c7da8590d9884e675bfe9c7e420c6dfcc08a75c08a731666b8d78849d7884744327f443283444338d56bc6d56c67b362b4b363f7d32654d32653675d1f9c7e48675d26675d209c7e2b0c72b3d18289cc49b39c7e66c08a60cf7a3c9c7e6f9c7e62cc69bb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30336 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 0, 5, 2, 1] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0x336244dd8a59c08a5b0014c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30337 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30338 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (8, 0xe115a4e30f6fe115a1e115b0de0b7fde0b81de0b8bde0a86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30339 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 2, 0, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30340 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 2, 0, 3, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30341 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 3, 2, 0, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30342 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 3, 2, 0, 3, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30343 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 3, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30344 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 3, 0, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30345 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 2, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30346 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30347 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 5, 2, 1] 5 21 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (25, 0xe614bce41255e615c2e61482e614b6e41234e61577e61579e40fbfe615bee61484e41239e61485e41238e4123be4123ce614b9e614bae41254e41258e4123ee6157be6157ce40fc2e40fc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30348 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30349 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 2, 0, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30350 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30351 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 3, 0, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30352 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30353 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 2, 0, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30354 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30355 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30356 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30357 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30358 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30359 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0758
