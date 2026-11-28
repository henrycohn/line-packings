module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0133

private def images : List Nat := [
  0x259c09b148a44e3041c491856451ab656764b88201a0b95db45c0c2011c901844941d6aa56d008c442995b4e2f201543090f836f30094c30093826af0008a3091193db50100e5327548cf10314271212b55278008e11a49badb40184483ad49a56d71010532b748cf30094441a13b55af0188274254bb5692300e55a7548cf12300a75a9289c690008e11a09aadb22018e11a09aaef2008c4b411493dab00904b40d474d6d001c481854449ab0104c819d79a57500044819d49a56d10106a289664e2f611c09d948a44e3008c822a8dbbe33008883424fbb57500888342cfab57300886442d3aadaf510143090f836f330044441d3b556d3004443a91bcd6d0184c4115193ef5100c47411495dab5100c3091193ef5100866291595df19a6a35de2f610060100a3090f836b3100c463a12b55691008662a50b55e961140a59d09a4671008652213b55af15948200cf836b30288c408d3856ef7008665a12aac690184c41153a45f71180822a8dbbe33118102224bbb5f43004e442d3aacad1100a32251bbdb55008265250bbce903a0491856451ab510163091193db50100a3091193db58008663a54bac69100ca82254bbcad22ac0a31d09a4675008273292bc4e9b4eb15b8c40090d00946611d5b4d310008262a50abce9100c874254bb4ab008c473292bc52b1200434a91bbdab20154408d174eed010483328fbc66b025636d67171006008062290da3e330008a408d174ead3004851195b4e2f01142a31d0b4d27100ce61152a5e291008a619d0b56690080622a4dabe2903080551d09a4670004641153a45ed40a543008f646eb4d5636de71710065080432293bc5ed65880551d09a4679d5235de2f610067308055a12aa4670104642a93bc5ed010c283994b4d2bacd235de2f610060104642995b4e2f000043091193dab0104a419d1b4ead00080531d09a4670188263a12b556910146611d5b4d310088652213b55af0104c42a93bc4ef2028a408d174eed1200a34a91bbcad0104a3328fbc53301182b38d2855693008e5091595db13004e51195b4d31011c2b3152a44e9100c86115595df110088619d5b4d7101140a31d09a4670004651193a452f00144408d3855af0400623a4daac69509163009174ead5090c30093856ef23a00ab148b4ce35080c32293bc4af01844441d3b556d201cc30913a46eb0184443a91bcd6d2018a3091193ef501a0440955b4ded008866291595df1010cc40953a45f7008c47411495dab00904940d67556d201cc8185444aeb23140a59d09a4672014c408d3856ef231c09d948a44e3011c09b148a44e30104c419d1b4d7500044419d1a4d6d,
  0x12250200cb656ef1011222a8d79e36008ce511959a6372019612a8989df2800d223aed58d35040c271194b4d2b0388281a54bb5691328a200cf85e6912a88200cd75e7105142611d0b4d271490a30091756edbd66c4b88201a0b322501008b656ef142483008f65aab75a0061148a4ce31015432251795b70088e41a13aadb701a12009056be8a80a57019c55a6ac41a54009457c6cc2280eb327548cf190a90019c55a6eca005222acd79d3125140b31d09a46750054232cf89d3310112342ef69575000d023aad58d3300894332cf8a573001c62004d54a29000695cdcc200d0000714cd8a200ce50994200cf85e6950988200cf85eb32024a408d175aad40952200cd75eb1010ce12989ace364d4735ddcc200d09dc695d5cc200d03020271194b4d2b010cc12ac99c5f41020641153a5ded04ce98d18e2004a00a0471994b4d2b4d8735d5cc200d09d8714d58a200ce50284408d385daf50282611d0b4d279dc714d58a200ce03844342d3aa56d0098a200cf8566900948200cd7567100244408d17556d03ac481854449abb4c714d58a200ce919101008b65eafaa4735ddcc200d0201ca3091195db5acce98d98e2004a0090a3009174ead201cc3091195eab2018a3090f85eb3bcc714d58a200ce01a0440953a5ded0114063a12aa467001c430911955ab00a083008f6526b019101008b6566f2014e11a09addb29d4714dd8a200ce950d7009056be2a0004a7119589d336004a811d799d350098a200d193ea900142611d0a4d2701882b3a12ab56940a92200cd72ef10088692216aadaf0088662917a3e330104e532d59a4f12018271a12b556971200ab148b4ce350988200d193ef52018e408d592ef150ac8200cf836b31010651195b4e2f0104c33ad19a575bc9f46a04401a0b201865091595df1b4eae1a58022a271008a8191793db500046611d59ad310100a7329289c69008c482254bbdab0008271a12ab5693009050917a35f3100ca71197a45331008871a17ab573000c440953a45ed100c861157a3e3300904819d4b4d6d000c271192a452b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xabbe909472709472b08199e07999d064dc7054d93054dc304cf2f03cdc40283ca01c6bd00836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x244af204b2ad04b2c30ae403049db0049dbd21198f2364022298e121199b21198923691522934b2119972097a31f40251f402e048d5e1e996f1e99751e99631e996c03cd8719f5bd1d64ee1cc7281cc6060fcb4c03cdb71b45f61ae4ef1992391812381605591992091813071703c71603611404071583361404060e114a03cd780c0d0813dfe612e2930c0d5811dd621072450c1d9e0fd3e10c1da40b53ea0e39a30c1c850dc5eb0c1ca80b6980)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x283d3e04bd3f3d96f22830ec281d6a2b16f13e37533d8b11048d523c9af0306ef92c39a0306cc12c39a13b052d3301433a845939808e3845e237507c3692b13512ad34840033014232008d2f5f9f2c39a22f5f9c2c39a4280d5131b76b306faf2f5f982e1aec2d376b2c39a32b0b0f2accc6293a84064dc1284e4f27000226c6fa25002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x4bc6ab535f90528d464dbc065163b14fd3dd500aac4e8df84dbc074dbc044bc6e14fd39c4e8df74dbc054c505c4bc6fa44d4d147698144d4e94a5d67400f5746538f494f464802e14803d44769803f878246538b454e1444d4bc43759142538b41836b400e1c3f8da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x600b125f9a005fa9065fbc115d061a5e92555d05f5551ca15c27f45b31e6551c7c5aa7065b4e93551cab551c895acaa9592fad552fac58007a58008f570b0f56c5eb551ca8551c85548782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x64bc1a64bc02631a7962196d619996)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x663c1a65cd94095040079a79064dc5054ee103cdc50283cb0963eb1703d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x663c02094a70094a7f6b19966a996d064dc404cd93054f2f04cdc303cdc76903ca68cb136783ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0xe114b03cd8603cd7e13db8513df940c0d0b725d6112e2900c0d597d77b674dd6311dd6511dd637fcd2d7e5d6374dd657d77a3725d637cf7b60c32467bdadb7a72090c1d9f0c32520c1da50b55410b53eb6f4dbf6ece9c7917a578855177033e6f4dc56ecee17603cb6ccdc50e39a475724574dd620c2fac73caa9054e930c1c8931afad0c1cab725d670b698171d4e96f4dc1704e4f6f4dc70c4d936ecf2f6d83ca6ccdc40c4dc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x3cd928cf5d41d64e111dd678b54e986e9817bce4f03cdc185e91b1ae4ec82a76c8427448983d28a048d8983d4881486842d42840f1f1703ce8084d48703ad03cd8f82f63b1d64e686d54186d3eb054e9c03cdbf85e4051ae4f1829971843bf183057082991281a7441703d280848d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0x92b9a49a4aa904afac992fad6ece93049c89049cab901912989486705adb04b24604b25297f209049d9f049da59664f12364059019718de3eb9664ec23691b90276c954b132097a56f4d8694dd61915b856f4d7e93629092914b915f94048d0b048d596f4d8f8fe4e690763b6f4d948dd0406f4d928fe4e18ef5d48dca708dca7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 8 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x9df2457e5d629e849c9df2439c055115833e9b049c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x9fb8e865cd950950aa079a78064dc6054ced03cdc60283cc09646e1703c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb8304fb83050c55333c459a9c45ac5b83051c20f87c389c0c38919c20f5cc15cfd048c5ac06fd3b5369abd4e0ebd4e3ab53044b53043bf689c94e677b5369bbee418b5369dbd4de8904b0ebc09b98dca1b03cd90abef901d64e5b04d2e86d50e86d3e4054cc803cdc085e4041ae4f0829970843befbb850d82990f81cab381a7431703c280848cba8b24b96eccb836a2b4dc8db7bdb3b836a4b7bd5fb66521b5369eb4dc8ab304c8b2023e9b049bb18103a90ee503cd80a808d8a8091e13d55d12e144a80aeaa80af8b04d2faf36a311dd64abed01ac3db5ae73cead704cac31eda816b8abeffda816c9a653b5aa8412a400aca1ce33a03a31a92d15a81432054cbea81492a663b0a7369ca668c8a50465a40298a3823aa204e2a1ce2fa03a32),
      (15, 0x705ad3c22daac22d6ec06cc3049b3a049b3f9664452364089019938de3bb96644023691d9027cd954b12c39489)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x8fccc28fccbcc88034c7003ac60027c60028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0xe40c62e3d000e175eae24ff5d04e06e253a0e175f9d04e09e2539de175f8cce9efe06f34cce9ebcd4e7fdfeed2de5adcdd67cbdc2916db64baccd4f2dadc04d79084d55432dac3e2d873b5d554c1ccd4c1d977afccd4efd554efccd4f1d86ca9d7b140d554bfccd4c0d6d5d6ccd4eed554edd1ed01d236a37fcd2f7e5d64d2304ed1ecb5d2304cd1e8b1d22a15d4d43fd3826cd04e33cf3a31d1ecf2d23049d2369fcd4e95cd4e6bd23048d1ecaad04e36cf3a30cec707cd4e99ccd4d5ccd4d4cb0f54cb0f56ca04dfca04e1c98787c98786)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0133
