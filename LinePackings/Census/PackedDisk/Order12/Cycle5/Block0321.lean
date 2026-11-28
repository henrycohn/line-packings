module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0321

private def images : List Nat := [
  0x102468214fa598483a56a980d409440104aa19d2442cc1010454a0da59c6008c02424c75568b410204aa453ced94102052e453ced611d3a815030916a280460a4e322176280470a903225733840242ca449b56508014ae853cf1012ca131c8a44f30190254a16a3cad0128a1598893cf17400461a4a1229700a0674916aacad3408013aca64d352020eb1855921aa44942052e4644ef8590204aa453ced8380461a4a1229723156a01c811a13922f06d0477a8800104a619d2442b65500460a4e322175300470a9032257019d09105562ac8030467129042a570280460a4e32215120c02424c755773400243aca23275140067224c22a971200682a4e23297508803590e652321208032a4e65237102ca220cca49f07580461a0a1225500944430d4b3a70128c02228e849b7010c24315075a74008803290e65232ac1c604ee46246b01848911d4532361024682097a29ec0104a9199043ab600948a10d663a70849c6056e46246bb41c604ea46246b041c604ea46246b011c683053b2a8861156a01c811a1330048811d253296100ceb111462a502004a9199043ad4000467119042a54611d698150309140088ca20d2542ce0088a9191463ad0010467299044af4200467299044af461017a4e2e5a46761014b4e2e5a46733ac20220454aad01146141c86deb3011823224e5c2b711812855ae4dd653004c2526a7de293004c2522a95de960086141c895aab11808849aeb55657d2c850a4401a0d8ccf6ab14971002100ca256cc4ce2f9b2a47015030916409460424475aad8da646014e30914b32a02184e8224a819c202244552ed952c850a04019cd100883424eb556d100ca2524cb452f9090603a0465aab952ca6090401a0f5100c75670ba467500881424675aad51017a45ec9a4675101664e2eaa4678d2e450188119d3652e4501c811a137101564d2ab44e35008814a8685daf58db5bca0f4180412010359ae9d5651201035dae9d5650089674eb13a56db4d802184e8228ab4deaa080d41a0420157a3e3269c69a3ec850a4401a0d48d75bc1cd918042014cb467479c6964ec470150309141200a251ec9de270104e35e706d5691011793eb13b4abacdb0b980f409444404603aa465a6b754c20220454aeda4ac850a04019cd0104c3522eb4d6934008149aaa5de50088663a14b4d2b754460326455a299d80613968855a51200a249eca5e27ab8061416895da5ab8460326455a295c04603aa465a6974046032a455a69b384603264552298cec46014e3091420197a4e2e5a467b55802184e8224a758c20220454aad838c202244552ed95a8850a04019cd5080c2522eb4d27,
  0x120695eaf6ac69011c68566dbac694b98405a6255227012ae4de035b6469b14405a22451e79b1c40552685d63ace176980f409448d98404d26755632394cb020811a5550ad49b009712068540461a4a121f77258405a6255227202ac4ba035de462026c4d5c35de061200682ace23274b42556980f4094464dc405926855639a58405a22551e7942976980f40944a45840592674d6364dc40552685d63b458404d2675563202cc8a84fa224640ad48a813611c664d4405a22451e7bc544051e2449a7b4544051e2449a76594405222449e7a5d44049e2441a7b51481322023a67b314405222449e70314405222449e734080131c8552f35098405a8674d314194205a8464e2f41942052e464e2fa82cc2466a79c69128c02424c75e8898ed54b98b81804a8ee95c1cd9180404c467119042a967020615ea8934ab419420524465a2f40a0605a447556d8190204ae4551ed038468119242a96120c0242cc74d75a4552b880d419c4bc552a880d419c401142452ed93cf18188013aca64d35128c024a8e85da850880332b0726769028613da8895779b0047095032296b3004709503225400a06955cbba5846ca06056e47246bbc1c604ea46246b9c554b880d419c463804809523229664d54b880f41a0403204718579228a7018454eb689c690110234a906ddea202ae4cd833c6ca2026c4c6c33be8a00984555d34de069c5d6a980d409449c5d5b980d40944ab880132c8544f3120803315075a7464c0470950322964494205a84644ef81a969b80961142120c02424c75d74128c02228e849b6202ce9b1478d102010c243a8b85a6c00984538c9ac2f2010c24398b85a7481ad59b80961142202cc8d1477c90283a55b980d40944b3a13a980d409445500470a50321b71200682a8e23277102886c8c55c2ee93606056e47246b64c80152e853cf193502052e4544ef7540461a0a12257011424598fa44f343d42052e464cf175480132c8544f340ad492811611c61208032a8e65a320110235150959ec0110234a8e85daa2028cb284f9220640a92ba811611c685dc604ea46246b408c024a8e85daa102067490dbd144011ccb18558224a81ad2ab80961142030467129042a56918402520a459ae5300470a9032256019d0b105362a8822802432d033a740380461a0a12255128046224e342f48184024aca451ae1200682a8e232d201848911d4532d0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0x10526023f18b10525423f18d22bd4e21bd5e20ef541fe9371054001e712b14c6301316c61d99821d998403169b1cb7621cb7891bc16a1ab78a10525e19d9be1052511875d91727ae1727b1161adc161adb15d2b215d2b114c6311316c511124212aa800f9ad41112401053600f9ad60e8a940e8aa10d0dda0c18db0c18d90b0fc90a8aa60b0fc80a8aa5098fc60a8aa4099030099031088d450789cd088d3d088d42088d440789cb05196706cd2005196804e8980316a0021d9601a7ad0064a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x2a96ee2a96f02912b2271d732912b3283c17271d7725cbc2263d9424bd3a25cbc124bd3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x3dd7873dd7943a2ca53a2ca83ca6cf3ca6d131319b3b924a3a1abe30aa443b924c3a1ac039d3d72b43b82b43b9282a58282a5931319e271b0f282a2b2b5be62b5be7284bf7284bf83131a038b7142b5bbf271b11284bd137dc3637dc513630303630313131a335db7335db7234eaf32b5b732db19f2db1a533cb4033cb3f32e899284b403131a531319f30a75f30a7b730a7b630aa4630aa4730aa452fc6f42e45de284bb62db7522ce7592b5b5c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 9 382 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x41272542271b41272342271c4127244027263f225b3f225c3e9eb2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 1, 0, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 6, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 6, 5, 2, 0, 1, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 5, 2, 0, 1, 0, 1, 0] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x4d4dc24c4e134bc5c24a124f4945c248805e47cdc24496894618de45924d448ad64396a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (76, 0x7516ed78c8557498da77c6ac76d4e076d4de6ee9e776e9e56c643b61ca696c64e36b19697516f06c64ab7498d973da337071f9725a1171c9d47073ca6fbc396ee9e86dedd56c643c61ca6a6c64e46b196a6a69806a698160bc045e538b694e1466c6fa66c6e165d4bc58d39c68f59167538b63878266c6ab65d4d165d4e9645d67618df760bc05638da262836b618df860bc0660bc075f0e1c5f0f575e538f5d4f465c505c5b5f905a63b1598d4658d3dd570aac5603d45602e155c85555c85650d0cb4fc80654c6ed53b72350d0ca5245e14fc80551bd384e838550d0cc4fc8074e8386)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x94be23934dbd92afc291895d8fbd2290275d8fbda68ec81e8ec81b8ec81d8ec81c82304087d4f087e9ee8decb38230427fdbf08c8fe88bcfc88154c0694e03694e2f87d4bf8a55d67d539e898785883a3287d4ed87d4d38654e28154ee5f0f528575f78404de83d0017ed3d4822a108154317ed45680d43b7fc3c27edeb17d4fef7c0c5d7b82677a13297a16947a132a79170a7a13287916c879135c79170b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x7526eb66c6c9a9521e66c68e7526ef9863df9863e29868fca8b037a7e96766c68ca659e0a149727526ea7edeb27edeb3a521747526f166c6c858e8b266c68d7526f49863de9863e1a4b52fa3218a58e93da25234a25238a2523c9ed2339bd7b89bd7b39bd7b49bd7b59bd7b69bd7b79ed2319bd79aa148b4a0d4609bd7999bd79b9fd34f9d56249ed2619bd77f9ed2329d567d9bd77c9bd77d9c40a39bd77e9bd7809aa6f0993d899aa6ef993d8a9aa6ee993d7d9aa6ed993d819aa6ec993d829868fb97ed9161cc439670c995c014)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0xac6ad7b3a26aabefe6abefef7ee10bb25ffdb150bbabefe5abefe3abefedb0b6349bd7a69bd7728ec839afc5aaaec5afadb6ceac6c54abefe2aa6610)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0xabef6aabef69c0ecfa98696bc5a2449bd5c7993d70c36325c36324c5c765c462c495c015c362bcc2e2a4c1ecb9c0dc1bb670c9bf5a8e986978b670c1be61c1be61c465d285be61bfbded8bb86496bded8abce735b670c8b670c6bb429ebad97ebad96fb9c93abad97bb9c933b86497b86495b7f368b4e03cb670c7b4e03d65d28165d27db5f169b4e060)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xd16ae4d06aafcfb6b4ceb02bcd9d57cd9d5fcd9d6665d283cce67ecb8797ca2cb2ca2cb966c6be66c6af65d4e2c72d6a5a63bb5a63b7c969eb5a68da5a68d2c8e996c72d68c68c51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xd3ad14d3999966c6bd66c6aed3999b5a63ebd24a6ed3a7efac6904d249ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 5, 2, 0, 1, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0xdcc14fdd3762dcc19adbc14ddbc164dbc18ddbc198da9d56da9d75da9d55d99db3da9d57d99e5fd99e55d99db2d8bd38d796e8d8bd6bd8bdbcd796b2d8bd37d796e6d8bd6ad8bdbad796afd5bd62d5bd63d643ccd5bde7d5be2353b71cd643e9d5bdc0d5bd3451bd36d48337d643cad5bde9d48339)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0xeb57669ed260eaf1a89ed22de557b3e8f1a1e971a2e8f1a0e8f1a4e8f1a79ed22be7f05fe6e2b6e5573fe1e27ae1e27be4e1119d56259ed25fe359c29ed22c9d567edf5b69df58429c40a9df5b75df5b6e694842e2e3e4e2e3dfe2e3e3e1e138e1e27c694846e04955de4b3ede4b3cdf5b95df5ba4de4b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xe8f0dddf561cdbc08aedd388ec4b66dbbea1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xdf5d1fe2e5f3f35908df5d5ede4d7bf248d1f1f0daee5d2defc08cf0ed99efc173ee5d70)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0321
