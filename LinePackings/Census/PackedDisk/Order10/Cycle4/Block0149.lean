module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0149

private def images : List Nat := [
  0x119033a691ac0a9b88c89c69049e4545a71a411789523b4a864d202386b8180e9a88c82467610099b84682e0023e4a6246704d24644677a9ca14080419b38a84f9200669451710064b24a04d62338ad8204d980ce5c524900898394c38dc99808c3c542800899b94c38e2a13080419d302a461222f2b64a13080419d158d309b984018d0910026a1ea34e04009a87a8d2410027aa2c0284c20106745c402670119ab018536110a7c4d072840611330115030a487b4002260e530e30284e201066c404608ce8cd689284f82006694067119382c691ae4e4c1a601004748d06246b12986012299b8d1608047aa4814946011e98b04d980d05a5c414986012295ba2a13880419b333982012698a95213080419d112e6033931610d3608048a9e833640129f14926e3308040951149460122c4b9636426e4900614a040196e4b18a1388041a130308e3094884c50438c051193038cc2010254448800ce5cd84339820126a8a00c988ce8aca8201516484879d5213880419b1740cc2010254c0c240c2521f3139060120a93050418047aa4c14d0e3014464620789523b4a848d6e9c1a601186988048a9e8819a0121f2510cc710028224a1290401a0e9b004349426a1f174120230f3509c6988044b22a010cc509e88ce6553e286080633a04009a8928d0410027aa4c50a460122c4b942618049b93099d2c8b964008062204a73271341c8101845484a410066c26e40a44019b05b84a43080819d3010d250a086bc48540c0611d3101503224f2b6334808c3bd42301d250a082b44044dc6834ab9b920230f1508062490262a2f1290e202066cc806204a9c4ef20233629e71a404720469adb0121c401a6c8a848810065ba6c0118811a6e5c0808b15379c69121460122c9b804888ce5cda8339820122a92004918486c16e9b1202386b819a37c1724180401988129d3895636ba704180458db04c9e60108054d9179c69201f3545a71a5c6608049aa28419e012a3261002734d04cd6501988129d289606708044b26a009c834193595d333080409516484e2010682e06910026a1ea838cc2010254c40438d0934ab1020c33a4b2a6324808e1ada6819ca101844cc80640ce9a46b,
  0x488288071992201ca64e0919c8c045423224f01053819487b40434d42821af23011928c243e6772a2c4900248d909b9440188074d4c824672019154dc919c8c0266e11a0b1214f3018484c4053cc864a25228119304672404345427224d4284f940066954c14648019e5230119a8c243c04349427220d1010d341527940224dc6532295304e2010684d4c14080419f3010d1938486ac0434dd0121ab201897495138c041458a3224f010d36384882c4033512741650090c22a1279c0234544732691008f9218a89c6b8326e4180401153645e71a448910066c16e0090e3424d2ae698808c3bd42]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5960 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 2, 0, 2, 0, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5961 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 2, 0, 2, 0, 3, 0, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x3653686b996ca31da9a70232e4cb46741accb59c0469e02d292e588ecc234f10cddf819b8ea636c1cc6d7f9864a428c7965fc094b933396948e2c475a11a72066f190350992b5724448fd4a8efd11ab9029bb9a518df89d5ac8210722651d84b64c0909a50098c523597e448f6885069101d2b203a603844f07e9c68f4d481d051a3845fc702db8dc261199d842e41686681e8b90590f98e03553b0667c60c4e991720d42c2a4c577308a6e7313591c2580584b00788e60211cc142398144225107c3240e23ae1ba2fc3745e846a1008d7480d31841761282ed6e0cbfaa14b050176b805ac8308d3c211ae0c234f1846b840a579c0bb58826cd38469c90756b00d43ec17610821c3303049805a4f004c57805d03),
      (40, 0x17146246a7d0e300a946044375aee5c97a4ce80d89682612d04e337034f6a9811ab9129b338518088476dc17261b33a0347b5518426fc1e0c213c183a774c00a31da06ecea2e4cb875276ce4d1b046a0f19b5302e28f41a60b11a9f522452a5477b88d4f99c621828c6886eb5d8b9321951df7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5962 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 3, 0, 3, 2, 1, 0] 8 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x10609ba042cc3f8a1c7f1424235089f1748)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5963 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 3, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5964 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5965 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 3, 0, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x4440d68b718111044a1e91643d25c840b9508176a102fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5966 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 3, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x2de6b84c55ce2e348568405acc63d598c08a360dd60af32b2946521b2ea36205594a3a62ae957cd6c98aba131573238eff521aa2a3629d594a5aa19be552e3ea866f150ce5a581dd4b03c8840b9d110362102f04440e8a615494c272a910a151b024a1a3c538c510cdd3a19a24a810765315b6a7cf764e314087a8592c282a690fc4c56d89608a1081802544ce44411493d0705c52d0b8a5c480e9c8303391c891234732)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5967 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5968 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 3, 0, 3, 2, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x262aea5dc85e8e3bf9315b7a62b6e5cc8e68e4485315b8a1e92d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5969 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 3, 2, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5970 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 3, 0, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x9607552c0f025821a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5971 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5972 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 4, 3, 0, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5973 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 4, 3, 0, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5974 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 0, 3, 2, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5975 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 3, 0, 3, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x4c55bedf87f931136a622726e3b46dc76953156f37e20c4c44d89889c11c77ea90d5051b14aeb8aa5311513ae2a575c53eac8369b8f1f371e411721189064d9b8d5419ca321c3816d69fd5311a6b5a7f44c469cdc6a01d008a298452738a7ca6137d4c206a391f0522140a36041c8f90b91f184c46e2e391415904ab71aa96e3562d53191a6501b46aaf4d39ece0aab1bf103a6234a4c469e98acf1bf0f7a6234c4c46a2dc69f5b8d40b71a8319bab0334545020ec262b624f9eeada86a5311c4b619ef33a0ba383b047081db5a7f66b4ff49613f9aa87f34ceb168d8149a43f9315b0b3b30b664414cb733590c232544d3643154c651558b9d8b0b3841714b6c11ced06066a39120468e668d1a497f046af1749),
      (51, 0x2e361d31123371e086b3fa2988891acfe4a622256e3bacdc7765acfe426226f6e3b44d67f29311370b8d2075c546dc78f5610c326221f4c44409889ad60ac23c069c780d3cf01a756631e2cc60351b066b083a960af2ac156c6e3c24ee7859dcf0aa90d9651b0faec973131121b8e4515641acdc7825b8f09b82aae6fc4129888853111337e1f14c4446dc775db8eed371ddd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5976 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 3, 0, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5977 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 3, 0, 3, 0, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x6e3c32e0aa5131119c259926e3bc898ab8d31143b71dae5dc858988a0e0e23c238efc75c542dc79091c8f7a623796e356ad5318dc154b382a934c46b098ad05311ae371a846e351298ad9d311c93619f46aa1fb04afdd315b1c09c1b793b0300a40590c57382cc27fb9fc8e447d7f045b61a4f4c44a09888ad311172622787eac0eeb8a9dc8f882623524c46aa988e291a306371e206e3bd8fb1bc1f6333b71abd7c2e96d53719ef584bd13854c4726f2761190c5fa1e932)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5978 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 3, 0, 3, 2, 1, 0] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0x64309ac63f398cdceb82cc088aa2ac862d61e9b72c20e9582ad6ee7851d92e52b20d475c550fb64194c205b91f1c564122c2ce0e184f0428cd0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5979 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5980 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 3, 0, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xa0c7d133978a7b63c47a31a9717b32e2f5a831f3cad3719ed8ef1e8c8cb43cdce160a9b221e75190a70b04cd910e22390044780e69525d0ab759a549d418fba672e93216d6a2e0813891da392e94d9d0d9717a72e2f6a5c5e850ab6a9717af418fb6569ba4ad36c94da1d3891d6392ebcd9d0c9d2aab3f6c127ed7e14e3a328c7073db1c63d1c199d05c9d2a9336441888e41c9dd0b93ba1300a40e4ee8514e3a828c634c86115c163c4e24718e4bc53673fc5c52c911a9f9a54a12d68ee672ebcc2d0e9126e92e2f8e5c5eecb5a3a95a6df29b436449b7911aa593ba63256898a3191b82c779126e3212c1e4257ac84b028f563f188f0e2edbe472cc78d3411188f1201377c5db8e804e0915a87624d22c02703),
      (4, 0xa32ab346556088f1bcd2a4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5981 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 3, 2, 1, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5982 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 2, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5983 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5984 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 3, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5985 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5986 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 3, 0, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5987 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 3, 3, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5988 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5989 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5990 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 3, 2, 1, 0] 4 8 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x29001a520140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5991 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 4, 3, 0, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5992 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 4, 3, 0, 3, 2, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5993 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5994 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 3, 0, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5995 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 3, 0, 3, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5996 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5997 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5998 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 4, 3, 0, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5999 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 3, 0, 3, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0149
