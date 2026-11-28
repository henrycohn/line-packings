module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0424

private def images : List Nat := [
  0x4789483424d01242520ce83402781043315100a00410cc53dd3808c04288c9c5c23010a23004140ce5a66c01050449a77a800708c04288c308102390b9b0002094833a0d008c46291093c8050986441d30104a3311193800101043314f000003088a434c024e0e48d6d10092821e76ac04638469ae080118e11973820486c0065cdc420052629e78a61378102230cb01150121b37184023d103b66b546622010e3315098880438cc20053541a77a66b1b9b0200c82004c83a674ac024194474d9101a026110f54d934c4043bd4274d2c010f1508c023a5048d6d100889c1e76ac4022a4889ded10088849e76ae517a8ec1008900904719526466b1b20e200c87412c010f350804719426c112508116c9277958e4cc043c5422004a9b1e78a448901b0238cb508127a1878940450a6c440ce1008a81a4f434067098444951019c440992540c01388c82e6912a408208e33402411c654593019c44099154902049b051de52004a732279a4ce8026c128895081244187794046194274112011c650a0d44880129c684989122009b88c32d4c9888043cd062c6e9408032004619d01224b5322220112338487826a3408c54a222010d33a466a0027c544549e220110330487824a3408c011869b84882d5288102238cd610114cd4f38c40248d043dab718116cd23594801323251de9011c29a8cd4440460a2a3490f122408a8ce2320e998806a04a71970009b2412066a0027c94481972009af411c604db048d65011c2928cd4440460a4a3410f12200928ce230047098a3491101202628cf44c80131d251e29732662020812840240ce4366b542404088e334801419251de92004c819527240c2464a48cef9b131010ef50a6e4b0043c5420289193d233b4734b970200cd118106c9c9594c2029e864e2503093545233bdc03098444951308086c951794460391064d659b9865c002414c2021b0549e51180e5c19349446039736452504a2f231233aa00311026494f1cd6e6c080322003110264d4f1100e9b20b49dc020a065490d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16960 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 1, 0, 2, 0, 0, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (52, 0x284c4099b4d24865888bb5222ed8594ce0473c47e4831f92106aaab1aaab0594ca0870e472d201cb4ac8297420a5d4593cd04745411cb21f92047e4821cb48472d2c1aaa486aa9319bd0002b3f16530c593cf0472c45596d1565b84aedd00ad004135a0f15b43c56e0f15a43c56a0d13d4344f30a1ecc21aee069d941a7660473c80ac1700acf011d1602b05802b41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16961 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 1, 0, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16962 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 5, 1, 0, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x68af99a289f544cf96539f594e49916593797d19a7ca4f57e8922b45e5d553d5fc4f90659165a3797d98a73d579f050c487618b8d5e7b0594eb578bb33f55bcfe10a5c5940de6465a9a955e7b8594e7965391395788e62de579b98e563a3994555e6dd5437c5351de4d7ac8f500e3d6fa9293d6398c45261604a4f2d05f2d537c59352134d7bf93520b4d7bd9293ce417d35447fe4d485135eff4a4f3d3e4274d483135ef74a4f5d293cc398c48de60035360925fe7497f6d1c3e345827ccdc9a30204d0c474417c94cdc202f4d24b47d93d4214f5c533a4d68fe1403d41fcf5c503a4d84e935c3994f0de6503535e8cd9733365a0c08b72f4d14b487a2b3ee0acb3a2b3efcacb45),
      (40, 0x395784e62dd669f259165b3797d59a7cb4d478535eb54f57ec922ae5e5d593d5fe4f906d351e24d7ad8e55e4645970e62df3797dd8a73e39ac21b2c9d470fc9a98886a62255129143127d862e668a261653ae5e2ed0fd5703f842cf50103d6fb0e563c5c5944e651637991d6a6b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16963 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 7, 5, 1, 0, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x57aabd5eaab57aab15e7bf738d3e88c647e78f55e7ae738d49f9c847e78215ea9557aa595ea9257aa4d5e7b7738d6288c637e6a0281fed7569f5f9aa8579b71d5a849f25427c9549cbb4a660919479ee51e799a914226ef19982554df1b537c725980e96603e59810537c814df218667d226efe756ac5f9dae537c5d4df188c308e30c1894924a04abf914c4105f577e6d65f12f093426a4d0a08c3092453118eb329f9c248c30662ab3b812b01f9a897e7791f12e07b47b9ed1f089bbf5da72d756aa5ce37186693e12ead756af5f9e42537c3d4df106f2235bc87b83a55df9c976f22320e95c812b4df9ab57e7865f12df7b47b5ed1ef79bb35da728756ad5ce379712505bc88e),
      (48, 0x8667bed2763756a0df9da3afbcadce34c8128adf9b4eac74f2aa1ef7e705e04a2c7e6a05f9ddab3b05dceb3c89bbf2bef2c756a05ce3519c5d267174a9c5d2df9e3eafbcb9ce3557e721604a387e6aa5f9e09b3b059ceb41b0bbf6bef2f756a25ce35c7e76895e7cc738d29f9b4dac75ceaa207a973d6a5cf6a6280df9c167e776692a96)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16964 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 7, 5, 1, 0, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16965 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 5, 1, 0, 2, 0, 0, 4, 1] 7 62 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (47, 0x166742599cf32506ac970a566741cd707728a1fca2ee16673b599ceb25064cd6d4728bb7c9708d66970c740931dbfac450ea5980ac33fff0cb9ac33ffb0cb995e2dd178b725e1c43048d95e2dcd78b715e1c3d78b765e2dd578711c11a2f048d8c1235f048d6be2212e89aabc234ee89aeba26aee89a9b71b06e096ab81b06dc635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16966 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 1, 0, 2, 0, 0, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16967 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16968 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16969 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16970 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 2, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16971 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 2, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16972 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 2, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16973 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16974 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 2, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16975 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 2, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16976 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 2, 0, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16977 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16978 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16979 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 2, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16980 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 2, 2, 0, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16981 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16982 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16983 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 2, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16984 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16985 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 2, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16986 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16987 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16988 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16989 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16990 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 2, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16991 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 2, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16992 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 2, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16993 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 2, 0, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16994 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16995 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16996 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x33b08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16997 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0xda1e8b670e9d701ff69467d9c4535c0c5d40ab750af3d30ba343094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16998 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16999 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (13, 0x3b438bed0e2bac212e8c46ba3119e6c43b94b2ce3259f80391ddc2a7770a8df0aab770aa)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0424
