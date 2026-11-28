module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2244

private def images : List Nat := [
  0x202923090a6de0e1200a952c67119140a8a300928d98e201543090c7da50342ce408159b08a12250200d75d5cc12a88200d76ca0e0114c408d49d9d075a06610159204a100c822ad07ca8c008cc411509bad45524261017820ce1224a300978d18e50916300928d18e011c662856ac1120328471857929101224a81817a308eb38d15d6602312383a4661017a204a01844941c8b29955328271017920d002a4261015820ce0090a300928d18e12a4861014bc0ce22acc408149b8d0102125110675a8d011c6a284cb41120328471856929101424871817a288c1228a81812b308e8180eacac25118983806ada445090d91a142004e6d90a81ad22004e6d10a231c0a595381848019c492050b315440a92200ca6de0e00a50200c85d5cc01844b41c8a299301046b31ca922155328271016920d01014881a4465a8f1011271a04552ed03a06610159204a1010692890b3994611c0a5953818482018692854b3910100c8a308eb415200904b38d092994231409d9d4408d02018a71854bc910019c482056a31520018471854929100104c819c8a2ad3a99d02004dbc90a1cd2e5d6c401a0d02891952e919dedacd961a620229e7755961a66022a27759941a66022a276a242ade0a200ce89140b5192408ce6a282bca0a200ce018509bacd2aea9951f6011434c5865d5d61a6602322795df4011434c58655e34011834cdc65d9d41a660232279d9941a620229e7b51921a620229e71228a300919d98e22a20b5192408ce33a6c10091bd14855236011834cdc65522261017920ce33ab02004dbc90aa49f6011434c586a2a36011834cdc6aadd61a66023227bcd941a620229e79d5961a620229e7bd1921a620229e7b4d941a620229e7819d20090dbd144b3234011477c9025326271017a20d0b3db53c66022923b4d741a620231e705224618579290e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 0, 1, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 0, 1, 3, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 3, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 1, 3, 0, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 3, 0, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 1, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 1, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 1, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 3, 0, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 3, 0, 6, 4, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 0, 6, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x166be820c16036fa504603a0682000c6e0800634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (93, 0x1019751b34f23f37147e6ca0e5040259c742eb3f05d6848ab13a1562722ac4e06d53a0aae76155cea3227686454e8b8ec2171db22a4200547f20a907f151fc62a41f8547f10987ac130f56222cc044597888b2e2032e83669e07e6e30fcd951ca1544b38e488c218bad081562a22ac540558a78daa73155d2a2aba50644ed8c8a9e171d822e3b60548468a8ff11521182a3fc0548458a8fef130f92261f20445a2088b431116844066606ccce8fcdc41c8e4e391cac7237f0bad171759f62eb41c5589a8ab134156266369fcc557390aae711912542e3ba0644ea8c8a98171d802e3b5c5483d8a8fdf1520f42a3f785483c8a8fdd130f4e261e984c3d2888b2b111654222ca43c338868838)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 0, 6, 4, 1] 6 19 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x42450866275ccc54d158e6b2b1cd462416cc47d698905a311f58624164c47d594889a291132822d7d045af208b5d3f18fa7e31f0fc63d9e8bde3d17ba7687a8e09b59da4b71f59de3eb46c7d68e1da4b61f5a0c704de0ad6321ba843374d2062c16cc58aa8fad0f3160b462c550dd34598ae983446325e22c8cc49599892c3312b466256cbc48d0f8ee11f1d543e3b9c7c75b8f8eed1f1de4662758cc54c8f8ebf1f1dac5638d8ac71a98904a311fee62424cc4824988ff63121245e270c7c76e989048311fea624244a440814880e29101e522028a440594880c29101a522024a44041386a4270d465e271cb567215ac662f123a5a3a8cac71e14884f29109c522134a44251488492910965221309c35d1386b9),
      (33, 0x23aa25315bdc62b7b4cc4ec998a9c311f38623e6cc47cd20897e4112fa8225f0a43711486e13733ba62b73cc56e71989d8331536623e3cc47c7188f8d3f19067e3208fc6409e8be23d17c256b234ad64618b08431610662c20911177a222f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0x5a249ab3384d5e2e12a98de53249e9c2b5938b44a84dc24e2d4e9917092802f24cdc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (34, 0x212800b7ce0374a8ad07d7ddfe9cf408c5d7f9fdef35301f03c2bcd4317b1ea4f353b9deaeb3a5eb1715420e94f51c582039ba32716084df38bdb2a1db56cb36804cec5a7b99ea71324fc862a9e0c5534d8aa76b154bf608784c16fc1787f42e84de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (39, 0x1642576c1f11d7cdbdac5f8554f012a9e02d53c07aa780d5037dea06fc53539ca6a7bb4a2ab272355ce46e1a3c763437e42786a34a0da27b1c39391bea6e82e4cce14999e8d2f4e2e4e9c5ca078293a71ef63d5e47ac8c7e9818fd3011b759e2aa74c554d18aa979100dae1c1ea4382e1)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2244
