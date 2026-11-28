module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2471

private def images : List Nat := [
  0x951e022ac34c586100d0411567d24d13a6c3009782154120115118ebd6677de2022a834cd861cecb4d5c401a0db39834ce8022a2701053619d0bd5691a66bad9c401a0d1de498d184019cb3c54fbd240121a51aef34d5c6011911aea99d9c60119155e20232834cdc615a04019cb4ce8c3cd4f8da80121a502ace232671a6b0b25d4610138184ab0091a313279c6b3398201151bd248149a0342cb4d5c49a59671014508d012146011919d6ee5b6034d6c023a6715146011914cece12204019cbbd66c055e022a434c5863be51bd142011893de517d142011891d6d14cd860114f35982011517d2486be979204a200d0936978204a200ce9c55661014408ce9d9834c680229e7a5d92510117184801053619d05dea90088e332d14ceab120115118eada67aae70bb8cc200488aa60232c34d5c6ab6568204a200ceb51925101171848bb6558204a200ce141c4019899da8a33982011538da88349a01228f8d944bd19251011718487005581a4d2aee99d56eb40cd4080412146011919d2ce9b15671014408d002a861224f2b6f0aae70b38cc2004801188119d35d6d0008ca232934c6efa59925101171848036558204a200ce05192510117184802a20232834cdc60104f52250adda7a49e022ac34c586a2a20232c34cdc6b4d834c680229e79c59651015718487d22022ac34cd8682dc34d6c023267755834cec022a271a6b19d9860114f95de022a834c586051e454ae33b6081c6899d984019cb5d5c34cec023227a45eab204d91804159c4019898d24a0326233ac55d60805222332c55cdc8bc594510137184803224552e33be4864dd65101581848aadc34cec02322712204019cbacecc55220232c34cdc6045945101371848049e022a834c58602dc34ce80232279d5834c6c0229e704d834c680229e7a3e2022ac34cd8654660232c34d5c6b0051a21b2595e715604019cb4cecc34d82011517da88052cc22a271a66eb45945101371848052461220d2aeee8cd9651015718485c1c34d6c023267ab9834cec022a2701053619d0baea9039834ce8022a27819c01224dbd144619c201151bd2483328400913b3a0ab322022a877c90263a6022ac78d10212a4c200d5821d65523661012408ce1224e30091a2996a3da78de602292333aa810091b3152b518022a477c102a598022a477c102955a77de2022923bca0022a834bd86a4a0022ac34bd86bc940232834c5c6a4940232c34c5c6b4d634c680231e7a5e234be40229a7b46634be80229a7b09cc3009582152989cc300978215413a00332c99d14470a0c3009792154a09cc30096821521d1e98de6033165009cc3009582152,
  0x1224c200d55c1d61220a200d59b996bcd834c680229e7a59834c640229e7759834ce8022a275bab2bc0cc20048008d251116aba0da99c810091b31529b99651015818485d9c34ce802322790095828567190d90055819d6511893d14f8da40121a5046cc22a671a6aeb8093828547190db222ca284f91804b3994510138184805e461220d2aeae04a861220d2aeee051834c640229e7baa20232834cdc66caf58204a200ce8aa9661012408ce1180b83aec9d525b51834c640229e7b9a040090d7ca8a90904019cbada2c3cd4f8de80121a55326023ac34d606121a0342cb9d1c412204019cb9da8c12a46011898d2ce33a62011898da8ab3934610138184a7009030914bc9ab6d1f79204a200d0a35f79204a200d0a2a3661012408ce62a7671014408d09aa3661014408ce02a3461012408ce30055611567c66980904019cb9da8cb1a040090d7ca8abc9e022a834c586acd834c6c0229e7619c400915bc24a8b2765101571848819c810093b31541de299d184019cb8090e30097a299371a040090dbca8a332220114fbd24813a64019898da8a33262011517da8861a04009177ca8aa49eab204d81804122460114f8d2cc12a86011914cece142a4019cb4ceccb3234510137184803234510137184830053611547da296008e30914bca0b5d670bb8cc200485d670b38cc20048]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 3, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 0, 7, 6, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x58abd058abc058ace038c3b028714038c3f038c4106871706871d038c4006871c038c3e058760038c3d028715040c08038c3c038c3a0287160106ca00805c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x1a991519190e13c6001892021717731717a51717a4171789171788163e981545e31449c913c60111149c111277122ada122ad9122ad8111276101f3a0f1f630f1f620e1f980e1f9a0e1f970e1f990e1f960e1f900e1f920e1f8f0e1f910e1f8e0e1f8d0d85ed0c86280c86270b8d7f0a8d860a8d85098e0a098dc0098e09098dbf098e08098dbe098e07098dbd098e06098dbc0885b00885af0885ae07863f07863e07863d07863c07863b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x21a3e221a3e321a3e421a3e13905ef1fb4d71fb4e31fb4e41fb4fe380c342dad4a37b0e137b1e22d8f2d21a39b21a3ec32a35136433b21a39c21a39d3507133489c93385e821a39721a39221a3ea21a3eb32a35531099c30c33a30c33821a39821a39321a39921a39421a39a21a39621a3912faef22e28ff21a3bd2db1b52db0cd2db1da2db0db21a3bc21a3bb21a3952c81f12b80692a80a429897429897729897329890028807426b96926b96a26b97e21a62721a62c21a61f278cd7278cd9278cd826910f269110269124278ca8278ca91e90f01e90f21e910426b99121a62b278cda2691311e90ec25bf36242d212326192297e621a61e20164e1fb65c1fb65b1fb65a1e911e1d8c711d8c751d8c781d8c701d8c741d8ccb1c0b701b8095),
      (48, 0x36431f36432021a35d36431e21a3aa41ad572fb1d621a35c2daf7021a3ab428984418f3c2f90c92d90342f90c82d9024408879298b58298b573fac5a3e8caa3d91213c8cd321a38e21a3e732a35230c33921a38f21a3e821a39021a3e93b8fb732a35321a38d21a3e632a35437ad2c37ad5521a3ba21a38c21a3e53a88813a8880378f02378f3a3a87d3378e782d8f70)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (84, 0x582058582059559f514a201c5c9f2c58205c58205d559f5258205a58205b559f534a202d5c9f2e4a20255c9f2d582051582052559f504a200e5c9f2f5b17d85820345a94fb2f8f6b5911075820603e8cdb5791233d9107569fb6569fb8479f41479f56569fb7559f2b4a1fd24a1fbf549fb9479f42549fba479f43530c2f3489b23489a73385f1523fbf51bc7f4c41df4c41dd479f3d479f54479f554c41de509f303109c331098b4ec1e04f3f2a4ec1e14c41dc4c41d9479f3e4c41db4c41d8479f3f4d8e49479f404c41da4b3d67479f3c4a1fc54994164813de2db1d92db0e32db1e42db10c479f3b46818f4581862b80764480a52a809f438c30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x662ac02faedf2db1b92db0cf2db1dc2db0dd2db1862db0a92db1012a828a2b806b2a80a22989762989782989752989012880756580505e2dd95e2dcb6425a660ab365e2ddb5e2dcd5e2dda5e2dcc5e2dd55e2dd45e2dd85e2dca5e2dd360ab2e60ab3137ac9337ad875e2dc93a88853a8883378efb378f283a87da378e74378f6c6325a762a8b95e2dc85e2dc73905e5609bd2609bcf609bd1609bd93a87d62d8e765693a256939d56939c5f97435493c65493c73507113489963385e95e280e6124d95e28005e28015e280231099560bc7960bc785e28105e280b5e280f5e280a5493ba5e280d5e28095f973e5f973d5493bb2db1b82db0ce2db1db2db0dc5e281e5e281d5e280c4680e62b806a2a80a15d87c35d87c55d87c25d87c6288066),
      (92, 0x37ccb337ce89774b462dad4b37b1d77728fa3a87d92d8f2e5d887b37ce4837b0da76072b2dad2737b0cc37b1b341aecd3a87d72d8efd5d887c5235c070bfe275bbd32dccb52dcc9474db436a66f16a66c23b906573d39437cc9d37ce6837cd0537ad2d37ad5637ac9a2dad8a37b10b3a88873a8884378f03378f3b3a87db378e792d8f7172acd737ac6a3a8886728e8b378e416dc52e712d1f70bcab6fbdcb6ee6a837ce446124d22297e86dc52d2016503905f037ccbb37cc8b37ce4b37ce9137cd32380c352dad4c37ad2337b0e237b1e32d8f2f6c24cc664c202dccfc6a67313507123489c73385ea5235c26124da6b5aa73109982dce8b2dce492dce5e2dce416a67266a66e369b40468dc7a67a8882faee0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x428985418e7b2f90a62f90212d90b2428b492f90a52f90202d90a84087c4298b3c298b3b7c38b23e8cac3d910d3c8cd47b8bfe5493993e8cab5790fd3c8ca51eb97d278cb21e91221d8cd51eb968278cae1e910e1d8cd626b96b26b96c26b97f1eb94c1eb94d1eb962278cdc278cde278cdd269113269114269126278caf278cb01e90f11e90f31e910526b9921eb943278cdf2691321e90ed244c8a242d2223261b2297e76ee73e20164f7a51be1eb97b7a39a51e911f1d8c731d8c771d8c791d8c721d8c761d8ccc798bd41b809660ab3060ab2f60ab325e2e065e2de65e2ddc278ce0278ce2278ce1269111269112269125278cb1278cb31e90f91e90fa1e9108609bd4278cad2690fe1d8ca21d8ca41d8ca61d8ca11d8ca31d8ca7780ac1),
      (37, 0x41ad2e2fb1b22fb1b12faf6f2daf302db1b72db185428b6d428986418f052f90b02f90322d90b3428b4a2f90af2d90252d90a937ad2b37ac993a8882378f013a87d8378e7740887a298b5a298b592989722989714086d65f973b5f973c5493975f973f5493c12db1b65e2837428b6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x7d8aea7d87837d8b10)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5d86db92aabf3e8cf55791353c8c7a85a9418fa49385a98285a9097f8a212d8ec98b1a0885a97f9393f5893e9785a93f85a98085a94085a98185a9089128f885a93e85a97e9128f737ad4585a93d85a97d7f8943378f24378f678fa19c8fa19d8fa19f8fa19e3905d392b8698fa1bc92b8919128f6900c1d2dad372dad5b8fa4ab37b1638fa1bb37b1d237aeeb8eaf817f8a227f8a242d8f132d8f418d126285a97b8a9c5c893e9485a93785a9388c07853489b43385f68b1a1485a91185a97085a97c8a9c683109be893e96893e9585a93b85a91285a93c85a913888a6685a93a87a7982db1e786270385a93984825c2b807b4480a75d87af5d88695d88672880628397da8214fd811fde801fc67f8a272d8ec5379047378ff43790907e0601),
      (24, 0x989df58214f437b16737aef3971eed96af8041b1bd7f8b8f7f8b907f8a2a2d8f11379058378faa41906e4190bb37901937909e2fad299588d12f8eff5d8897948b5b948b5c948979)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2b807c4480a95d87b05d886a5d88682880632dacfe8fa5a09a2e5a9a2e607f8a3b2d8ecb37904d378ffa3790968b1a079a2e579393f99eab359a2e389a2e599a2e379a2e589a2e5f9128bf9a2e369a2e569128be9eab2d37ad889a2e557f894d378f2b378f6e9f22c49f22c39f22c59f22c63905e69e9bcd9e9bcb9e9bd39e9bce9e9bd09e9bcc9e9bd79e9bd59e9bda7f8a327f8a342d8e662d8e81379053378f9237900837909c3790683790223790a78d12619c218f8a9c5f9db0259c21859c21868c07843489b53385f88b1a139a21c79a21e69a21de8a9c6b3109c29b42169b420b9a21d29a21c99a21d19a21c8888a699a21d09a21c62db1e98627059a21cf9901ac2b807d4480a85d88225d88295d8832948b3f948b40948b41288067),
      (96, 0x912ee1a71f6f7f8a337f8a352d8f0e379055378f9f37901037906b3790333790b15d88a35d88a6948b67948b68948b6a948b6b9489829489835d86e55d86e62dacff8fa47037b13d37ae797f8a372d8ecd8b1a0aa6bebb9393f72dccbf2dcca1a5dc82a1636ca0e755912eed9128ab87c9b737ce529128aa37ad4637ad7737b0ef7f894c378f25378f688fa1398fa13a8fa13c8fa13b3905d437ccb28fa15237ce889128a8900c1e2dad392dad5c8fa47b37b1648fa15137b1d337aeec912eeb7f8a387f8a392d8f152d8f428d1264a453558a9c5ea3467f2dcd07a2c5b28c07873489b63385f78b1a168b29366b5aaba0e7568a9c6a3109bf2dce94864aa82dce6a2dce46a1636da0e753888a6887cae587a7992db1e88627042db10e448295),
      (36, 0x2dad388fa58e37b16837aef4a71f6e7f8a3c2d8f1437905e378fb037901a37909f5d88a1948b64948b659489815d86e437ccb437ce8a9128b52dad5d37b1d8912ef37f8a3d2d8f433790ca41903e5d88a4948b698fa2c28fa2c176072a2dad358fa59b9f22c737b1b437aee2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x8214ec37aee1971eec96af7f41b1be7f8b937f8b947f8a31379054378f994190704190bd37900f2fad2a9588d52f8f00adacde9588d4ad8e955d889e948b62948b6394897b94897a5d86dfac9395ac9398ac9396ac939aac93c3ab2497ab24ae7f8b917f8b927f8a2f2d8e65379052378f8c41906f4190bc37900637909baa915c9588d32f8efa5d881c948b3d948b3e4087d1a986a9a8afc13e8cf75791363c8c80)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 6 51 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7f8a2cb88e52b88e515d883d5d883f5d883e5d88595d8858b8acd9b8acdbb8acdab88e8fb88e91b88e905d88a85d88aa5d88a972ac622dac692dac68728e322d8e402d8e3fb8cc89b8cc8ab9bf36b8ad20b8ad22b8ad2172acdd72acd62dacdb2daceb2dacda2daceab8ac67b8ac69b8ac68b8ac658597798597a03a88cf3a887f7f88aa7f89487f88a97f8947728e94728e8a2d8e912d8eae2d8e902d8eadb88e3eb88e40b88e3fb88e3bb88e3ab7c52e2dcc8ab6bf3672ad1f2dad222dad2161252ab5bb42b5bb41b49820b497fdb497fcb3c52cb27369b1bb59b015bdaf17fdaf17fc5d88485d88465d88435d88455d88475d88425d88445d88415d8840a986b6a986b7a986b8a986b5a986b47b8bee3e8bfc3e8bfb65804fae8056ae8055),
      (70, 0xc00a36428a36c10eccbf87aac00a3a428a3ac10ecabf87c7c00a6a428a1e418ec7bf87a4408837408836408835408834408833be86c0be86bfbe86be9586b1b8ac847f8a30b88e5a5d889d5d86deb8ac7a7f8a2eb88e4e5d881bbd8be0b8ac8b7f8a29b88e695d8896bd8bdcbc2b42bc2b64bc2b43bc2b4dbc2b7a3a88cc7f89497f894a2d8eef2d8eaf2d8eea7f8a282d8ec6b88e345d88075d88055d88065d8804bb85e23e8bfd72ac79b8ac7eb8ac7db8ac7cb8ac7b37b07aba149a3a87d57f883f7f883e728e4cb88e54b88e537f8a2d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2471
