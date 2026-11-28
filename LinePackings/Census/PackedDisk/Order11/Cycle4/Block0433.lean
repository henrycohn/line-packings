module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0433

private def images : List Nat := [
  0x8564b730c9200409322e598a8100403111073573a0880521f23b6b00308e854cb92052450402198b741402090f934f1a00c283aa44cd8a84aa2010ca4b1ca12004732678d0068095524d2c73080a4d2e1ae067100caa6035c8c2550067a1a58c8040326970d70318408556e2a66c7559092cc5408008b26e598a8101d36560b315020100c71a02ac90a011c6121528d180025840384682c008a4806184a7ca907a14261006001cc22811408d28516e6192400a9092dcc32480102125b986490020004032dc92b602400d06c8afa28d00090d915757008233a6c4c68a01046646897c9401118674175920480114f91db580082449ea3c68c0104853e478d193ac524030c253c402315243eb0301126c1c6590020008c74ccb8204201148941b5718109bd0a13080342420196e495b450804646877c912451b071964008119a4806184a7ca147a14261006942af4284c200ce832b2598a81020e6564b31502001cc849662a040a399382cc54080073270598a810000645cb3150200004119cc5a632010c254d914d5ca60804839279d08073154146483100ca2a427c1060188244a0d5d5c4601d34d0678aa754b080708d058044342a86be4a44a82010cc5ba1493e285098401802238d092db44004433ab05b6482019474ccb82044031d0a997240a8e9b08a045023510f6ca06590020118e34055921549a5840384682c4023154445f23308074d3419e2a1214033e4d2c6803088c9b92bac1c4042a960cf350004742665b50204242010ca4b1c201912aa9f161004508d075533608069228a7c58403a6c22811408c01188aa49ed82040222558356e3008e81a426d10a62840241c93ce8aa0804731278c80a1008e624f193a15611409a04603082341cb4ce948b26e598a8100002090f534f19004622a2c7a6747519382cc54080000804521e76c000031cb315020008a121f269e3430044655d35c102301d0aa1b251000208ce64d31508062220eaae6c30812855cb4b08230212aa1af512b19a880608ce4808a119cc9a63400900231513be548cd4403046724119a880608ce4804622a6c8a6ae64eaa201c234120309c462a71a21d58308a04d02328041223479e6c0008243e4d3c5401188a8d1e99b044022558356e300823328a8be48001f1409a032ca0045440304672404121546466e300107a14261006a4e0b730c920040309c452194940040304832a5075662800864298e,
  0x904654d35ba0c202928a8ef408489008c544efa4dccac1662a04044a8d838cb20042302126a0afa28c0111937257581802232344ae6e84aaf4284c200c2301d05c8ada200613a936262a2300411a0e5a6749510d838cb200402314241a92838c020912835757180223ab05b648100868550d7c9549c524030c253c02400cd82caf900d000948795b204e2920186129e0201cc9a8f1408040325151de810806222506aeae9560f4284c200c001046839699b040219d582db24080622a887b650]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17320 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17321 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 1, 0, 0, 1, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17322 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 1, 0, 0, 1, 0, 5, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17323 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 1, 0, 0, 1, 0, 5, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17324 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 5, 3, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17325 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 5, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17326 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17327 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17328 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 5, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17329 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1, 0, 1, 0, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17330 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 1, 0, 5, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17331 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 1, 0, 5, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17332 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 0, 5, 3, 1, 0, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17333 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 5, 3, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17334 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17335 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17336 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17337 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17338 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 5, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17339 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17340 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 1, 0, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17341 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17342 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17343 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 5, 3, 1, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17344 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17345 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17346 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17347 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x311fa0102fa80401f401133f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17348 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x1c899a0e44c547226763728c71a8d490c80aa86016662e4ef60f285607942a83ca15019460a121b3b090d9d4486ce82d1cda168d9e090d9e43ca14419460f151ba287942b8501d341e50af0f28580980550422524243678121b3b8880dbc4406e0211b820f285687942ac3ca1521c4d6a0d2725065181c2e0198150baf090abf840b2f416662a10122307c8b78324564162b9a09916c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17349 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x8a40264300ca2085d68fc83ac7922323b910d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17350 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (68, 0x4332ac21211011ee374677ac4384593a31f1d914e3fa8a7200442ce7a197b7909087c8285c340c2041fe0734eb08a6792fdc3925151c928a4e494507d542b3eaa161ed3c70f25a26708b283bacd91d598c8e4944e6865c53845949bd8b6cd0cb926c85b63432e71a1974cd518986865d43432ed19deb04b49a02461cb3313d049281c80cabfaa627a0b30839297c0700ba9732522f802429af1690d4c90a6ba48535c2ca796121392c909c8c5604b72a1455948caeca2f17a4e8d472637c191872e48c2a104a08362429ad9214d68909c90461504)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17351 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x25c91452e48a497244d4b922827495192e48a897244f4d927225408992a04469502244b9229a6c938d2a044a9502224c811725c94508c396c4615024a81178fc89a1272264900092)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17352 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (36, 0x62a5d5b09c6b54904ae8a7202442ce8a21676580807ec02fdd5f144027d24cd7a5ef8ba2f983bacd9ae8bc9d725f62b72ed25241499bd8b816afc3ab283955803ffabc16313e93429f49a04fa4cfab0bf1d56093e5178be548bc629a1385490504a307b94fa4cf27d26754293489f49c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17353 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x47b01eb658bd5aec4aec060206a48ccb4e4659a2939a09916d6748b3a5c91b59849aacc24d64a811425408a52a044eca24c1640116a4e44d1272266c79125)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17354 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17355 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0xf32e82799737bdd98bde65d14f32e8979973dbd60741e65d20ec6fa00ca73cbc1df2dde423ee9629e73bc59bb1be55d2c548eb72cc74b153b9da25c329d04e76898140749395eaacd90c282603a17183240694d64501d101a4e490d272385c0be5b64912db248a6d92443806dadbe49d0db251a6d928cb7c9498501d08db22846d9141b7407688a4746db253e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17356 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (52, 0x9597d4c80c9ee5d04d72d77eb90219a4acff3e56975d221ad294941cc80c9d64e9265251ddd910d68c80ca0e40867120327f802ffec00ffde3d052d1c633a8b9fdec6a0f8633083ae7859a8bafe6c55f89a2afc4f1304a688040043c1ede180ee90a05dc8502eec2046aa0e93830749c083a4dfc1011c20624ea3f24741f92388fc91d47e48e63f2472800db4bf8930dfc4984fd01d34a80f4a5407a1f4165ef814af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17357 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17358 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 6 46 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x1415178a0a88668b9d3372f3d4b913b0e44ce872263f321a16991c664c8687a6471a53258629a2e770e44d087226503913321c8989cc8685662450c39132e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17359 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 3, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0433
