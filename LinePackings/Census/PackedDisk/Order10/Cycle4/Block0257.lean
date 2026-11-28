module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0257

private def images : List Nat := [
  0x50410ef53004140ca4b992200503292e6480231191929e90104a3424c724000316301127011825464879e135b983011272004c3226e82c023208e92991009062424c53cc0111c89b20b100c443a4a83400110c88b1cb0184e2222c54844031468c90f008ca2424c7258404dc25c0c80205221a2a63844029067ca0d9c16e60c0449e505b983011270416e60c0449c403290f64a259c1ae58c0449d4020a4c821e7118085123263806138889b15111810411f2530c2041c45cd89008c463a4a8a4002094c821e70104851a3263800118888b14f010465222c93cf27c54d00905049447c0676a01030a6e2ad2c02046848ad7a8f38bd89011631cd2b7440461d10935c22acc08004821a4a63900128869b1d01ce2f62406594c2011488bdb230804441ed5ce00338829b1481cd3172c066954893e022b4c062a51408af3000a2323219de81100662a717a1f289d4d00905991890394234002339049c14c110065222f6c948932022bcc0118048216d7c8c01208e8a9920004821a2a63800338828b148118047412b6c8040098e3a5704494f808ad3024c2013158cef0214f808ad3000c2013158cef1ca2963c0451cc40094c8cd2e6080441a705b8c40094c7c533911516012e3080e30a712ad2c1100662a327a2688344e200cb82a4f120803340c22a6e1a6068224d1388032c02341047c94c11006521f26c0403388893150100ce2222c54802440c49b98a4424a708ad3008c54dc04c0c222a516012e30a645440c408ce6a24f1408032c440198a4c5f27008c11a4a44046011c85cdb030804439b05cc403408a4b9926100254cf14b8088344e200cb0115103102338460118e4cd70011516012e308040094c3c52e3100263a695c0c40098e8a5735424f408ad30152645022bcc08490d708ab301802404a799129b96383406414c40098e9a9303100263a2a4cc0c239428c9060388c81972409802384a819127008c3414244844019488b1f244e0a708ad30092545804b8c2940c06bc6b2a150931022bcc05498e408b1300023388c82152008d0231e854880929f019da88226d708ab301e79454d00905010c2839ab4ccce0088c9293148e7172c06695e39418901965,
  0x10d0730699a8041220a3be4c6008e50a3241800231427c10603090129e6448103088e9a989018046386b82040440c49b98a12006740ad9284084cc44b98a61251501e8118ce011901ae480118a13a48340c023a026c90a2398a041023488c9a80e408d0011c61324854402448868a98e1008a419b283804645407a046100c85123263840341047c94c0008e309b04284084d043bd4c10212410ef53006128904b1d26126970170309c4626005c8c2991897017030840549062b60e718046406b9200c2280e408d0011897017030a00349c41a58a619d32022a121860126e1ae083300274ca882c023408a4b99212806448af83004339828c948102062224c53c0c225c05c0c21020821a4a638806284e920d0010d0131e854804120cc5c1d3201937097032006230507a9120088e329b044802231467c91071802830a892dc462810408d26126a0390234040818889b14f011d3608f1520c0128904b1d250806430b193880120cc5c1d30184881172730807184c921510118a03902340ce00a0c2a24b009443226e835849380a818480118e02a0612002230c85ba1212804620ee94402229066ca0e12806430b1938041198a4ba5100804520ec83c04119504b24f010c263a2a9a406009cc2a20b12004838ea934002384a6991012804920ec83c041214c3c64e0104a61933740020190a2be0c40804838ea93400230467a91020048530f1938801198a4ba5101050428ef93000140c44b98a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10280 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10281 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x426c0084d60602600c04bc1402d01461a04ae3c0652f412b8e8194be028d40051ce80a30c808e3d011ca80238ec0472881469f011c9202391c00007000005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10282 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10283 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10284 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x435bb092b7011c7d621add0435b907a9300d0f881c75243889f0687b50a5270192cdc2f2c20520690a40ce12973c2211383c2ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10285 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10286 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x528cd89cf2c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10287 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x43593086b2211c7e021ac94435920b6cc90d0f8e1c6790387360687b8154db0192ce42566305206a0a40d0129740220ee03c2e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10288 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10289 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x6ebfe0d57a610d6463266e4471f48b6cc80c96b830ac806118d8b8066)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10290 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10291 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 0, 0, 0, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x9ced2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10292 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0xe446c940c9e3a988e753120a06511dc81828192c7543b8e446c140c9b3893d27127a8a06501bcb62361d466921fcd4e249a48803520ea6921f8cf4a9940c2d2818584aa760954eb940c2f28185c4aadf0caeb498c8c92c1514613354b05829781572f030e561f50b82839691972d0ba2582b9cac1d59545d42985e25030aca061513d2fd2635684aa75892d061189802247ac432e40838cd8fb1e01e85043d0a0c778ed0e723b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10293 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x26392cb46cd56655caccaba585262b0a4d56149a2bd2c032a2c665458958033a4a9914e33c09c6788954e7a2eb8b511fca9c3989068c12b006a5596eca9a8e14c0352799e34e33be9c678538cf18d69ce4f33bea4a8e1445bb281d7d4f1cd09c39a106ebe9bcb653796c89aac69305b2a5585d4ab0b69647dd2c9022558994ab13092a6bd254cc92a9d22553a292a6c0caeb692ab7732bad89129d8b0544984cd62c16088e0cc51c19f9587d62e0a0c5a4654b42e8160ae62b075a551754a6179131e104640ec8c81dc98f0c12a9d045c7a4895190891eb84a5d443e38a84cd35062dca0c5ba1de3b681d12cc266a160b033f1ce45a173cb057294cb6d3f09d2530c18a61848c23203e3b767acc24778ef1e3352),
      (11, 0xab2dd16148bac291a585232a07338ee1e62be0d157c1a0ab2dcd254d12719de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10294 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10295 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 0, 0, 0, 0, 0, 2, 0, 1] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x3911aeb95d50e25bf9c4b805caf5cb62548de5b19c4fea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10296 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 0, 0, 0, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10297 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 0, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10298 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10299 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10300 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10301 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xbf2db97e183afc30a5e6398ba07b50f8efae8a61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10302 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10303 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10304 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10305 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (51, 0xf34811e2c2dbcd1f778b0baef3fc1de5c6bb4a897514ece22c15d2756b9850d6d99aae5c6f5c42ab3106e96bb0bee0ac99aec2f37d4496eafacd56171babeab5585a620f08d76159aec2bb2116b620e96c41e15aec2c31d2d06bb0b2db2da1b0734b0c1e86bb0aad561518390e34f2e36183d4c41e8da12ee33ee1866b3b4cb9785902d0b0721e638bd0c41e918627b307307)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10306 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10307 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0xf903a1ee5a53d708f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10308 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x1032986060f6c031df7e060effc731f85b73e830a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10309 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10310 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10311 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (59, 0x1465b5a8923b4da403a13a1b4274ce84e9a509d36a13a714030d27d525912b752d21d338720270f01cfaa4e9ec7dc5a52ba772e94e30409b47dd26974a6b52743de03996651305a32407dbcb5b7f982d6f2f52765adbe4587bd92180f29437e5799a4af33594988726b31e2259c490c4391d98f202ce23da3f4709468dba71160e8e3194e4587ce8ae849043ee6250364442da87de690dc946143dfc2343483967d070b9e08173c10b3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10312 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x552a5387d4034fa956a6e2bd42a01a7d4a74caeba97512d22a25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10313 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x571c5787b8f942759ab45ea43dc80ace5ff2d6e1240dbbd5cbe197a9112bccde36e9bc11b78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10314 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10315 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (77, 0x66c7afb12cd99c2b8a52603e6c7bdcb36f99b1ec7363dfc587afcaace7982f8622dbbe59b84cb36ff955a32227dbc587b188b6f1113ee72552ae46baec7491d8c759318eb3e05199c0a1d383add717525d19673c495c586437f0999b613337c2666b84ccd3071cdd96ea2c08ba77fd146ffa1a58967ebac9016559faeeeb3dddd64bac91d7d2f52eeeb3541c7cbd98697774e2eee9a5ddd36bbba6779900eeee86dd6476b7adad736d9acab365c1488b8293b6f5aded997fdaf328b448ed6891d6c4b3eda2480b360676559f6c575158239ba85e695f81b24016d47b251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10316 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10317 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x66c7ced53a6faa74e3524a369ad0ed35a1ba191d749a1259b040d1da1da191db361d1e7f29c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10318 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10319 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0257
