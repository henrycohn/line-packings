module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2301

private def images : List Nat := [
  0x13a883009683552046e4618545490eb9011551e664d23052e4618525410eb10136522672d23b1011551e664d2391010552e2435e7146e830094735521220e200d69ad940114c408d4b45d312215019d76957351011a59e664d2301156119947a63333a8c100978a552ab8cc942e022923b38cc942a0229239b8cc85aa022923a38cc85a6022923619d4100968a552a38cc9da20229233328e200579ad10a38cc9de202292330090a284eb490d00904b38d2551913009262850b510f00904838d455993b204a84a80231e7a284c44ae023a27300905090eb564d1008871a0aa5e4da204a84ae0231e7a284c44ac023a27a204a84ac0231e73424e40815b308a12988200d6a464f5101265a82441e7300906284eb491400904838d255196200ce40950b5593200cc4094eb4e9140952200d4bbe0d100c86114e8565701186a2856741123008e5090cb4e1510088619ca95e1512a8861017940ce5091430092bbd91011c662856849141224a81817a308e01a044095675593408143424453eed12240ada0a230ce12280bca0a230ce12a80bc90c238d0019c482056651524081471a0455a4d2004a7198895e912004ab38c89519112240bd20a230ce01142bd192440ce3008ea284cb411200904b38d0549946101355a2675523b30d41008e9a551bc8d400910595af740cca4ae0229237199020056aad12740cc95aa02292371a0c100969a554740ccada6022923200cc40950756d301186aba0a122575204c952c023a27300925090e85e8d1009271a0a452ed83aa6610179204a51014732c244a27552c261012440ce51012652e2441e701182b514e341122004e41a0a64ed5819d220056aad0d40952200d6a3e0d83ac6610159204a300905090c7565710090619ca44ad55081432244646ef532c271014448d0552c09204c238d040812342c453ead200523328853ef112240bd1503388c011c2b3150349144081271a04552ed2004cb40c8551d301182bd14e34112610164094674e91]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (79, 0x8838b108c27a0b6770a7a867f137cfe2701e92be3b8410770824ee106963d323b841477083845eb29dc20c264f5e708680de0d208bd642541904a83800d3d401caf10a7a8e136b68d366911a7b42395f214f51826d6f996cd01f55a26111d0a589394b1f02961ce3ef0bc72d2f95eb1f2fb4b658f4e8af59114bd6912b5bc52f6e445eb194bd362695ea4a5ab8993d69296e5234f6a472be829ea484dae021d3d23ef09072d090deb181994d82c5bb85321d095add117ac41c659834c6d81a7ee039624069ea80e579853d4a09b5b80cb598153f6829997034fde072c4c0d3d5804a6d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 9, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x95a7ab26499964cfbabe4bb548bace96671ca4e536c6f85b321123847e3c95cac99f857c978a9175dd2f8bb94ff96d8df6b267d6319a2463343845cdd08b9b0a57d4422e6d805f5d0ca41564cfb3853b7548c7ccd41ea2b3bbb6c6e261a809134ece19e0832d0068450c0cb3fda1142f31d4b78052bcc34e861142fc167ce8052c0bd4f6e014afbf3be37b294ef98469eca541349cb25283e4a521d6cc823cd3da7724ceb267c95f25caa45d974a970e51b8dca37e2c99f170a744a918fd9a83cb7f5ab6d8dc6d718fdae2ecb4126766a106cb41e58ea5c30d3a214c972bd4f6970cf8ae19f20e3208b664196cc82a4c5fd472402b267cd5f25d2a45d8525266a250bd44a48a792564d322a94643926300239202),
      (43, 0x13247ca5cf3ccb9e7a973cf74c47c108c2ad2b4498f2570b267c295a2551b43fa5689746d1028da1f1e9235a142b53e8452850adcfa1169f42193e845e7d086cfa10ea142b93e84627d087cfa1199f42213e84467d08acfa10a9f42173846ee708db4d9e6e9b3ce33679be6cf384c91ee973cd72e79b25cf36ad9907)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 9, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 9 254 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (9, 0x580707af0f256019eabc57bd788f4af163f58367aa832c5485fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 10 158 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x30437f5b064fc10e037c1912f0321dd05b6b81bfb6c1926d4fbcd9859e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2301
