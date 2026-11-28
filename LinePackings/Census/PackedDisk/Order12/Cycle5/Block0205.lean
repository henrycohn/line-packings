module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0205

private def images : List Nat := [
  0x201903091253eb6018964094e6567199eaa7c6c9610025305371008342f548e6e5deb16100648e6e5d6d161006bb6491ae143008e010d3b2850451af4284fbd240341a5010d7a2850449af201d3b2990aa4675305581008349f720191a2ace9a467230099d9c2342ab1214f9180c242b71014f9190ca5e2522811bd18233a69010d1a284e44aed22813b31c2342a953051bd100349e500895819ca65a69018979204c5522f230119d9461228f010d79284e442ad23813ab146122d11010d81a4aa5de500893b38ca6522948eb06aef371006838d56100812ad301053b3146451f1010d3bd1c2441ab010d5b3a02449ab201899bacaa44e3010d3b31c2442ab01051a314644aef3be4a8de8d408041a6ac8cecb71804a28516100833ad30091771a14934ab01195819d69a46b3be8a9c6cd4080402ad37119489c6903ac811a13aacad04aec22a9079c6934a8a20056435f11cece5a6b1610069d52023ae35b6063398810093546f458d306deb37100635e040090d93e8a04a0e309176957515ea4019cb9a62c05aa8119d3595b01ae154ddd23008c332c2011538be88332c201151a3e488a8536100833af512ac6011919a6ae05a2c22a6f38d35356c2011538bda834ec201151a3da8152c6011919a56e3598810093545f490089bc1ca654e36285371008342f5b28516100833ab303aaa2327748cf103a765119548cf180089ad9ca64ce31214e30096646751410c3009253ef41514e300966453333a0a20052436f41220c200d772eb33410c2005253ef4141157180a232d33424a20054435f635a0a20052435f43490c2005453e3614a0c200d772d358a8566100833ab3028516100833ab30522455a6f38d2cb8089ac1ca64ce301853b3088551f1121578180c23a75149177180a2323571009ada02349ab00089ac1ca64ce33004dbc24a451e50115781854449edaa660232c78bd42100cda224e85d65610099d9c2342ab10091a214e65a67142e4019cbaa66c03ae811a15595b21de154add23008c336e01228f8cd44336a01224fbc5449a85571008341b7052e61224f69570046a233af3595a87285581008349b705a6a2323548cef136e0342ab4cdc404d2465a233be8a05e245526f38d2c12ea033ac99c584136a0342cb9a5c49a85671008341b50285371008341b5008d1a288e65a691008fbc90c55227030937184a442f534a840090db3e2a1aeee9a6ad81804011d791a0caa46b740d56100812ad3848d761008129f5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0x973e20f69ac0f49481e92f03d2560b69fc0f49680f3ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 5 29 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x142ba828588050783)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (35, 0x796b48e98881d4e6b38d9546f00f4d266399402b30a28a5e7230adf5c135f9126bf244d7f90b5caf15c21029757c4d556c9aaae1230bf233e9e41851478ba58e5beb1c877a353f104af8e895f1e12bf343342e4587ee0a52d312a99a20104438939061b2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x804b9cfd1ccdfa39a3eaf18233e94f0d9b8adf62a4dcec26bf2a93797c9afcb24ddde26bfcef6e9d5edd573c301f2b8436ec99dca5d6124dcd426aabc93791c9aaafbaacc6246348467d308cfa584b9f6725cb2e382ac830a33754f96ea9fad478e5a8f223646c16a678607a6e1a242001e9b967b904cb3cb595960b18ac903d37cc2a6017d3322fa0bf5c5132b7a4640f2892c8da057605eaa82e94f678a8306f03d3769d3ee4721e5a74fbb4e9f749d3ef13a829a7505416202e9d1a193a343a6036c1cb7f2396fe0721e60e43ca1a9f8c353f1526ec0095f2449bafe257c9526e89095f9d4ba196974330588218b101414a5b4294b6126eb00954e540b9148f2c3916d62a18f8740b91a74f57cfc232880412),
      (19, 0x120b949baa7e3646c08eb2551d6548c26cd97afbb8d2ca9147be6224c59851478728d65e724609ab53f50487ea092fd42ce15d15412b33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (33, 0x4b9f49e7db350eb541ed0db754f503d374dd53da9c80c5246a703d37edd53e2923532bb02a38d97007a6f28a5b69a4c9f38d966693298e365ad0ca569e85673af7adbaa6c4dc7aa993e0f2ee8b80f4deca36af6ea9d46932f0d266149f04c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0xc4a155a99397869f269e144ebda03d973f738cba67196ee1a7c7bf00b3af679765cfec39c73873837769cd22d4bdebda0fd152f57d327733346e45ce0be992f999a2f22e6f5f4cbfcccd3791743e24a7fc4a081a99387874c0ea64e6e1a7d7a78a436aeb0f1f7b6dabac7b18a435a6bf67196cce32eb9c658f874c067196fe1a7d5bf00bb7e012e4f245dabac5b18a4f5a6bc624a1bc39c758737a37746461ce0edda76b7f73f516cd49c6d01dabac9b185135a6c062472bd4c9dd9b181b4f149e87245bc805d9c666338cc666c605ca805193c90f1e0146246fec39c2583176efee7f1c6cf2bc8059765a9eecb42dd96a9b8d987614f82df49657ce93b5e4136517aec29f0d7ccbe38dffb57900eb22f955e4ac),
      (3, 0x1c8c4cb91898f23148)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 2, 1, 1, 0, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 2, 1, 1, 0, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 3, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 3, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 3, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 2, 1, 1, 0, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x770bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 3, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 3, 0, 3, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 3, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0205
