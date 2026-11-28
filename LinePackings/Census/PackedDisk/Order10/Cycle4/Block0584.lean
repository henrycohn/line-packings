module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0584

private def images : List Nat := [
  0x1010e3408a9340224dc64299101890409cc5488c0464a71848010d25098e4415113080920ce5484c2020833a6f8008a3b50271a00121b25124c8008a3bd025304e20248340041458a71912201903384a9a4d2410027c54c3410400a6f530d0728409a48c3008b9404c726137080449d8a749820122752048910067b60b1220401a4d72c02434d0549e58c982011e75218404d2e508d074e2201127629440464c408ce628519208033c0e9a48c3416333982012325220662dd301123789514480461c4d880ce5cd24980898b84a61c52518047c52c8890d9b80451c53810065a5cc1366034169710d3608048bd48880899b0ce58c52518048a58e8808f9304851cd3810026bd0a800899b84a61e24049ea61848121503024c239c404d30508cd1494e3020c226299808c1adc634582011f2520d3710026c10a1490401970731d0330809204a145460113363853710064c58a02e62338ad82048518048c98e14106011f2530ce810026c90a12204019737320e336482004a8204d9b88032e0403e4c408cb141c4019736264a13e08200cd026202306b7184a618048cd2e12986012514b9ab71a501a4807a85382080335ea14a08200cd8a84f920803344e880cc5cd241008f928cc4c44024e0a3312f10091530ce4ce2c9008a3bd0233a00121b25104e980cc44164628528208033e02518044498e81982011d2520ce608049c54873240228f140850980ce5a58412a6023229718023308e42e13300537408a43404540c263d1244a20129e7611919008a3bd02341ca10249230402450a33993300938384a624402490a3399103200228ef40a4f8008a3b502008d15110e64e2f9008a3b5021008f920cc545927880489d4892d8683869200045184863e501214601251638c024a0e12989032623388b8218a13880920d0019c46484882c488100692dcc341c81026c22a6b61a0e1a480008ca2311074cce810029b50a0118811953740403494823a0d100d24408c72cd0910026bd0a34244009cd428024308a3424f02d86838692000a13080820ce10093820cc53c023494443991610099b94234004538c2649100308e30a4a441899808e1ae068a84c20248339319008c3bd42,
  0x141060126f5304e418049c14c0448c30a4a438890466c7184a611c98cc0658dd36080489d481290c20250339c662e710112372640230f150910138c09288c819cb6cc0448c8e0498a81848201898384a99c8054dcc1222701892409cc5458e8880499d48010538198a43c805466c121e7010d2509d0435c662e50011234094f8480461c8054592121e7201c964cd058e488804a79d8484960339a3491937880489d4884de0121a7511c6988048258a9a6046386b3008c0266e508d07198b84c0448c062204a8399222811931023390a13e50200cd63a40228f14094c14a08200cf42852838803344a41006941cc121460121263a516090a3b880230119a9c612040540c82324f941e0121a751142918044458e010cc509d04484a410069360e1010d3408a93cc08284823a4d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23360 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23361 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 4, 0, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0xb0b48097d7004d4405859801348002781012fb0009b50013bb0026d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23362 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23363 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 4, 4, 0, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23364 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 4, 4, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23365 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 4, 0, 4, 0, 5, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23366 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 4, 0, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23367 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 4, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23368 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 4, 0, 5, 4, 1] 5 21 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x180490300880601140c0c781819003033606017c0c02e01805d0304380608740c11c8180470300820601080c0c681818b0303180606600c0cc818222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23369 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 0, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23370 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 5, 4, 0, 4, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23371 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 5, 4, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23372 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 5, 4, 0, 4, 0, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23373 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 5, 4, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23374 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 4, 0, 5, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23375 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 7, 4, 0, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x2628b24c514432a6b0d98b21b31623662c06cc610d98c11b3180026ad804d5d178be42e23122c8dd804d5b809abb1094342871b05959e8b235616567c2c8d5c04d45161b6a2d278c2c8dc86cc5b160fa301358a026b1804d62009abe01357e57429898a279411272628ae4c516ca89bc89189e28225024628448c4f95137c2937f25044a4a0ea293e98b0d981e4c4f00989e092a866242a10476d8088a2710b2650965d210cbd8804b18f89d41c108c3c2cb0746678e08471b31783439cc66ec28cd18a18c91c2f5a1c591cd8a96781329082814880c28104330e1328681f3ab03e4f70918921117142140d04275e07caa70ed3d61b30083296c054e630ba22c15431c2597404330c0717da0c272014eb2820af8),
      (10, 0x6cc5c8d98b81b316e4c3f24987e8930fcd2d2b52402590804af93144e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23376 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 7, 4, 0, 4, 0, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x2e1c0e2c894804f0d809e1d2f16ba2cab0c591180b2ac416446402778404ef3009dea013bce4c5090b4b280b2814163ffa2ca05458fff1f66f21645020276bcf73598b2282013b600276d8f14728b227f1655c02c8a00e71489ce2a0013c864c3df8b4ac219c8233bb3807766fceace08b224c2d2b062c889c591148b224d1644502c88a8591398b227439c54c70183cc2dcd009e21013c444c4e78b4b2716964f354fb02c7fe05900111e156163ff22c800cd09b500998201330c6e1c34dc3871b06c018c8522c89ec59145009db1013b700276e404edb809db2354fba2c89e45914411e15f1644f42c8a2404ed3009daa261e245a55acb4ab61a0e5c338f986459a8c7036809e44013c9061717804f23978b5e),
      (16, 0x3c51c62c894404f0d130f802d2b0a6838b47851f9314262d2ca2684d70f14738b222f3c51c82c88c404eef009de5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23377 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 7, 4, 0, 4, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23378 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 7, 4, 0, 4, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (85, 0xb2b541646da026aac328aa016b541656a42c8dad42d56285aab02c6dc058db40b1b59711541646dc026ab170dc1ae0fc15b43762c8d88591b20b23665b2b16b442ed6548c2ca914589fbaaf0f3804d59064dec569a3605ab415714c816ace55c5302c8da0591b82857f350bc18a95d5d42f05a85e4002c492a95d600b1240162a4012f260589140b151a9e1bb53ab16058d980b1b20163620307a0a4860d4690c81624002c5400588f82197c285ab250bc2ca1785421961a789d24e93a49a68f133518a5da3c4a0574930f4122dc1a44fc14785748d42ed0e1e7228fdd44522888a4610e1eaa1000f40c12c82198d030479ff2c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23379 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 7, 4, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x595680b2248013c162cab3859122a85793012fe6058dc0b86f60b2249013c18058da0e714c9ce2a4013c80738a6059151b18d1b62aeb0c55d5c591200b223e6143062c8a818090cafe0965fc11eaf0f557a331ae800f013c2a027858595692ae29b1644842c892d42bfa0097f402c496058a940b1210162a139c536738a74591508b22a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23380 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 7, 4, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23381 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 7, 4, 0, 4, 0, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x704fd6dfc080594200b202a27ce6e4f9cd89f3990b202b683728a1724d9d4a5372cc51c1082da49b032949b62cc21656c8d482a84240a35a9011656cad48299980e420609240c11c81823059127815fbf1644582c88b40afdd8b1ff6163fee2c89d45913b0b22a71646e8057ef4591a98b2354004f002c8024590060b2818163ff42c80148f1248b1ffc16400e02663004cc2009988012fa6025f39a43e4809db41655c82c89f05914611e2521644fc2c8a3804ed4009dac65cb9a2c8aa059154809e452f167ad06c94013ba8b203216406a4aa16c594208b202616405a4776d48f1b70b202816405ed06e559d4a48e08430ca4ec2cada590c358b23950b90b6478dd990c108b23976603b8cb979990c298b23ff),
      (67, 0x9a685912a2857c0012fea0585600aff2a8596f16558a2c88d404eef978b3c16558c2c88d804ef1009de802c29e057f845940b8b200027ce882c800542cb880998301330e025f4804be6b487c8013b662cab84591420b2ae216450a02769c04ed59ce29339c544a15ef0bc59d864df3004d62009a4c591bc2857bf50b910a1721c0b0ab016155012f280585480aff180993d0ca680e5b41c5959f8b235a01350a5e2d184245c38e9681656802c8d6c04d43809a8b6836400585340b0a5015fdf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23382 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 4, 0, 4, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23383 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23384 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 4, 0, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x142c92bd17d550aef8a1646de4bba28577176268af02645d55728919a974ceb6ec385dde3e83b13557556d4246269d352bb9dd65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23385 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 8, 4, 0, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x12335ef75df6584254ac8ff9452f70781314f02649eede7544d22151da091cf3d1d9c7a3b403666c866da58919a37bb25a24669048cd28919a6925308f764b94f01848eee09043241958fc48cd38919a810a026e3ad61e8ecd0d99b18f11faec38623a938c695e68d2bca4c42389884813108f8b8f68ef1f2a2e3e546693975453d171f2e28d113d1e3a89b400c629d1d89ac3b13577626ad11579622af340927112314624629048c530918a512314f0249d1f4cfec3de7e7bb442a78a7e194a5bf88582012cefd2bfe16490c25b7983c7baa78f7449760baa385132907048e91e4cfdbc9a0012312624625048c4b09189512312f024b4df4d303e5b7a7bb456a78fea035c7bf90d57e9398fa68b9f2dbdbdda2e),
      (96, 0x46a1574ead6de8f1db18a4b50b22ea1647d42c8f0159a602b34a05669284ecec3de669dc73aa789aa9b81c3aa024a13b3d0f799696fd452dfaba5bf554b7ea6930bc016328793242a7864e8f701bc9918a2ac574558ca6a805a859f7a13693404a5942d29a85a5287bcc93ead6e5842a4f50ab993147364d61f2d853e5b099dc744a78e124f81e3aa3849cb33d23651e46ca248d94891b28b2365184ca1f396e047933f021409e6c9b2cd50789931271e292e3c523a857728ea5a605625c0ac4aa350ba445254f2696dd89a3bb13468d2ca911595622b2a0919aa7bb2562466ac48cd60919ad98d2e2f764b14f0044bae32753fe64c527c98a509314a012335c2466c1e8cbea9dfb927d318f46600804c9900992),
      (54, 0x142c9628592b02b35a0566b00acd5d66e329db358a77fd64f81f3a9ff5a5bfe73b66b54effa52dff5a5bfe8a77ea00b1cebd198a53bf5556c0e1e8cbf29dfa9a5c048f4660542d10ced8a66752973b629e5842c5512747a3b3b51645e494c64ed9b053c04952c0e1d513548d98091b2fb23660646cbf48d97f0cac64e5b80de8ecc08500ba8b23151646522d854788ff50aefb1d49d00ac538158a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23386 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 8, 4, 0, 4, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23387 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 4, 0, 4, 0, 5, 4, 1] 9 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23388 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 5, 4, 1] 9 78 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x57c2f5ae845b5a0326b40695680d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23389 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23390 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23391 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23392 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 4, 0, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23393 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 4, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23394 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 4, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23395 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 5, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23396 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23397 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 4, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23398 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 4, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23399 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0584
