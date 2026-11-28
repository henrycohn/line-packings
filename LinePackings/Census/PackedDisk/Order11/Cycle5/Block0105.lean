module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5.Block0105

private def images : List Nat := [
  0x71992854045246e332149808a48c04351427424868086628509510f010cc509d09228031102541cca4e0e32eb22004869810509047564d20188128ce9d22243880342ab64c0472046652705b8cc10090aa55389e6fa28696100021aae828489354264914011d13ba804b09030952010ce84942451b033912a808c58c8053994122513901262a82441e75098895004744e02198e82848956af915a83c5420308e552603412374c096120612a82021c681152ab440830ce22255580869b1ca1221504a06121547b4a07514461a1348dc015606229126c0ccaba6022923809524500463ce074c8c4c2ab19c4a8808ca3cf34b8cc9d2202292370913a4004534e24408034aad72d02542540118f3808a3090ca464f62851a2080349e0550c24119193cc024a0e1299548806a29047424d01188119548ba60119446220ea4c024308a342547c5427d10401a4da284f92080341aa140803224d7540491848551f06d1408b088119d300a0a220ceac9a0509f24100683667abe2a1a584028147118244a270384c22a0644aae04c4681189aac69ac66c2adc604a807a88811991121e022a8d3c674901ea220466464081154121af38d754cdc56c0c033982012934aa2813a50a80cc595c6456120094d2a84865240341e503aa2341934aca77ca34515a81014285112019cd28255229e8834e3051e2449513b4a673040242a954c73a2d2e3c58401d358cd835b8801a66bab8f1610137012c240c255071a266c3bd440468a7a0536100612146012547b2240394ca08d09a4d0708049556c4a05055240339a51290401a927c1a2440803524d72c8064954119d148046611ca4429301a0c23848955601218a900d07940282912019cd280829b8cc52215011c81194c9c2a020a2c538c895404a88d074d2b6caa07a8881199101262339914d5640558a8a24f38c80aaa4f441a71d1e08a88811993011e244a913b560981ea220466440f04544408cc9a4749c5877a880ac80f511023322024448a2a677b5f404544408cc990145322674d230480f511023322004c8c899cb48c0003d44408cc8c8d463a001216571a0ca4c0242ca021a8a131d04488054dcc309148a9828100ea20d20189240a0e62a846023454dc61200434942a31c8811c09b1558184810150321c464aa2021c68308a9540224dc68214ca40d263aa01216520151650c2449ea13228a180474c041458aa38c8901847185492910,
  0x20813674200ce5c1026ca84019cb610115510233a6022a0814a8c33980238c2a494881a1263aa0121650288fa48c2441a600a6c23a0855046036504288eaa04a81812a308e300516128e42a4c0120613a8a44846035109288ea00c29b1ca2221501851a314443a62821d49808a69c4035144441cc999931008eaa551619c400a935a206a320e9808a48c54541120118f39a4c75220229238090e302b251188341420524e231c0240c2a3148928809b1c811a15819c81027461142012b03214c74cc014dc48214ca51027aa4401a0da204d940803396f409b49100682ea40454c408ce9c4809a988119d59204dac08033960409b28100672c40349048398aa0804820d2531d4100d25120873295012061398a44a840454c408ce980808a988119d31009371a08532805122ca184893d402410295186700c2aba045224d5205165080349ea409f4910068354403e54408cc8a8808d188119d30524c2284883ce0950c24114f8354243080a4a067480482054530ce7009581a6c509001198453a1245004538c265248838804cd90309545009240a8c71a0f202345204664ea403e4a408cc8c8807d14811991a809040a4a619c0201f2520466450282a55019cd28044819c8532930105161a4a43a86801a8149c455002238cc82152a89007a892819940104f5224c3428a121f49100683404748d0129954a8408b092419d4201915510233a603098453a08954068308e50912a99d444260231631224e85404534e254910a808c79dcc240c09d1424115064aa0121e73490400a156a9e0121c681152ab4402560a419927808c819c2552693329074c0452462552089008c79c4ca2152011d1381d311a04626ab3324ea44045246285148900ce694c893a150094d298049b98812a91619d1a4c0242cb033973a080462602436b23008a7d0047c9461220d61a137540242caf12a28a180464e802458a309127cc048b1461228f9094f450c02322e0126c51848a440ea9193341691b0048d1461224f4094f950c0232203418e98048594002458a309127804a7a246011913005372184542a022a0613994448403410e51194988048214e332553d6517a8ad408079d22960d6e200149919133969182702b5077a840]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4200 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 8 190 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (33, 0x20471b042089021044c10822808411504208b078e60c3c73081e39850aaf8c0557c98368a501b457f0aaf85875c5fc22eeac1b4d820246c786d372030f972072cc90b2d820557c3c26b252117759074245030be5016553e083ee2038916811f2e4070904000f3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4201 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 0, 0, 4, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4202 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (27, 0x10c796c8054fc3f12a11d95a90e0d16070687e3d1d1e1d88770e0d1587068782a33111715400d859604c056e32032c1a01568c80cac5468b4301d5d1716518a043a8583ddc2a343d1415a70980b8848056e22914e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4203 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (1, 0x455a76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4204 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (96, 0x3719c5a6135d9309aaa984dc34c26d01890df1309ae6984d754d08d6a6135d12e238495043d49a234a4535cd1ee0128d5cca1519c78a8ce4454671c2e2b0317158422c44f85467102a338a1519c3a10ae485c55fc2e2b001519c98b8ac1c546718882d3f4416a0220b50454672e2e2b061519c80a8ce485c56082e2b05438aff8a8ce24546716842b944215c98b8abfc4c05942602c71301648980b210672c6815ec132ae1f1f8ef04f508f87d103032ae371ea11eccab8e279716629088c1e5c604b83a507744ef3ba2771d21d18e6888c712b043895829b8ce28dc67186c45863544891a62860cab8de655c6d3343dc19571c0c4870862438630c7c816a2614be8a585c43972d443696501d0ad0e5e54406e2a2212148ae18a107184e879a26842712c11d090bf3e476394),
      (96, 0x739f7e391ca41c4efb2e15c336f3e733762f019eb996db1d726c88d7b59c2399eb99ad4723069c7a8b3d7329a11e14cf5ccc642d79b317f1594238cc85b0440af589f9273d3ebfb07e3bc24faf5827d7f5d3ebd5e9f60064faf7f27d80213ebe007744f23ba278b18e59142d04ea167e43895841c4ac0cdc67126e33883626e81b14c515eefd8af78003622c3abdddf95eef1eaf77f957bbc41890df4c48704af77d9622e19aadca415eefacc277b957bbafb04bac17cc7229f5ec15e2e1f2ed1be1724e507e3bc35b07921dd34b13ebd809f5ebf4faf8eac990b9687f0eb262e24faf8f97d00652a0c28b01d3f5821d72bddf3d589ae8ab775454c250a9cadd5485e48a36001519ffe25418792a0c1ea146f84fa00327cff4d3e7fa49f40014fa001a7cfded388888712b07),
      (34, 0x1fe8b30ff45997fa2cd3f4f02dfa7818fb75e87944393d1d7a1f2fa96f2886f7a3caa2c9158db687c05670ae6b4387bdddd51e510daf472302b3850bca21b83abdf8f18796661fc23b97c61d820429f40ce758e9229c4415085792842bc87422c2a4d1a35268d18e73efe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4205 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4206 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4207 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (85, 0x13f2dbc9f96e04dc9c5278bdfd3c6006a8c19cd460cea9c21574c588d2d443752a3c2a931d6b47886b87475bd117a66851d670e8ec7a0af87cfcf05a7880033a86f89cae664dce43262b3a5353f1e9943bbcc564a64c5d612e27d3931752498ba825a95fb2d4afc0f257f4a86b6e4c7bd9290ad99188771dcd0fe4c7bac712b063719c3c844a8a48f9772310ea389651c844a84dc68ac6c45888c8888474596e3cf3551e76e834c50847459623466226687b73121c4459c59a3222311671448c8887078f6fa2ce1431911050f1ede078f6ec3c7b7b1672a88c8894c59c7b22808251300bb88039e43963ea18c71d0b285584142e1dcd0f20d0e84712a80371a1e4161d0a045501010887)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4208 : ∃ w, groupOk (mkPar 11 5) tab11 300 [5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4209 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 7 95 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (27, 0x5ac6b6c10821808410d042087078e5ec3c72f8483f6e2425c9591c6ac369ab5698482039678d98a172c8e355632eccb017b101c4936c05f295f2ecc9e2f8ed7598d6b6eeb3588486ac4245558cb56aae1e55271aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4210 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4211 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4212 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (37, 0x1824019c6aff5e08ff9320ef6f8f77cebba6c163500671455578d3fbec69ff2628b3c7109ab58a2cc9c426e4621360ae05757702c35c395e45c0b0d3085791796396c11fdf604aeaefcc729796395bba6e45f5dedef42207796394bba6ad5c8ad3ae86789722b52b795a95c0b626de569d6c02d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4213 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4214 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (4, 0xc99555e54440f265993932cf1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4215 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (96, 0xdf9fc563590436c7767ca3fffe53002720b77b1a8a85c7272ec421f0635158f10878d8d4540db1ddc6d8f72b10875d8d452cdb1edf6350f331a87d38d4508da9fb762115ff108a51c53c10e120676e90e5774872fc1390bc431796ce0e4710c5bbbf3f8bde43d56e90e7770f185b63bb4db1dd96d57e7f10c887b38761c431f36ce0e4f10c855a710c0d7894c6bc4a5f4e2157a710afd7889ee9c3be6e421d5b11d5dd68b006bc44fb5a2bff74165bd40f77dc843bb543a3d741658d40f776207582e023617012a2cd0f3ce34780b1a3cc97012a1cd0f2de3479271a3b89881d72b808d7e207586e0235da7101dc40e9fdc046b71a3ad370111ec68ebde9402a2d80177980183d108e668569db3cb1f588638e3b9a1ee711584e254fc6e343dcd22b0c08a9fb300903970fab),
      (6, 0x31ac5c5bf3f87c6b2176d8eee7981e3fca5ef9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4216 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4217 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (16, 0xee97dd788a90fc08c25b63bb1ef859ef74ffffba5f89d432ddca88e876ddedfb31429d72855ea196af4dc3cba02399ce0b57)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4218 : ∃ w, groupOk (mkPar 11 5) tab11 300 [5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4219 : ∃ w, groupOk (mkPar 11 5) tab11 300 [4, 1, 0, 0, 0, 4, 6, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 55 5 16 25 [
      (10, 0x3d61e3feb0e9dc507dc62849371422078a122df4880e6284743cc3a89e511d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4220 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 0, 0, 4, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4221 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4222 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4223 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4224 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4225 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4226 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 0, 1, 0, 0, 1, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4227 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 0, 1, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4228 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 0, 1, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4229 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 0, 0, 1, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4230 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 1, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4231 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 1, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4232 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4233 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4234 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4235 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4236 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4237 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 0, 1, 1, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4238 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 0, 1, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4239 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 0, 0, 1, 1, 4, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5.Block0105
