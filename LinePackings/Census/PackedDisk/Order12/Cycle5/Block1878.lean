module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1878

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] 3 6 w = true :=
  ⟨unpackHints 5 15 76 [
      (29, 0x8da75609474b880e1358da75609474b880e1348aa92110176a0ce633c700823560c522576e908b28a11017920ce64071180eac2e464d2bb4078a98245a8401a4fef217326a11017a20d070ec7326a11017a20d070eb7326a11017a20d070ed7326a11017a20d0724203933b11833c68a564f042eda1a4b2bd02daa3008c8b11527d22cc30c011cc518568d1126c9c2326a055d6408d0667d92050ab6e033965f5e30118e32856ac112e8030118e32856ac112e340342ae600899d9424dc6122125008fbd1869489008c8b1150951ecb34492142852c4019cdb04392982452c401a0fe89c92142852c4019cdb0445323411017920ce652192142852c4019cdb69e01a42241d442996dc8a0322a11015920ce049b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (61, 0x99180726aa11a1766888008235e4c5228f74fe940ceaaee023123d846940ceaaee023123d84599180726aa11a17668a8008235e4c5228f74ff8aa92110176a0ce633a4284ca46e023a677185bc0ce9aea023123d28ab40ce9aea023123d283b40ce9aea023123d281b40ce9aea023123d284b40ce9aea023123d282ac2f23100d7a04ad4a2ac2f23100d7a04adf059bab0310176a04ac66f9bab0310176a04acfab12296518119b08ec15612296518119b08ec1a1611c054ed030914de0f011cc518538d914609b6100eaa66685d6368159204aa3ee0232273d249204aa3ee0232273da89204aa3ee0232273d259204aa3ee0232273da96100aa46c2449e7a765239900595591848d613b11805468e30912cf27611c054ed030914dde380082356cc5224f71bf34a978080b4b88c7824100c455110732d35d827118a05616408d25da60185283088a59cb6d00611c054ed030914ed48b11805468e30912ced8008c853892a5991dd68611c054ed030914de61008c853892a5991de49100c455110732d35e61008c853892a5991c4cf940ceaaee023123d612b11805468e30912cf23940ceaaee023123d60e940ceaaee023123d608940ceaaee023123d609940ceaaee023123d60c940ceaaee023123d610940ceaaee023123d60a940ceaaee023123d613b11805468e30912ced4940ceaaee023123d611940ceaaee023123d60f940ceaaee023123d60b940ceaaee023123d60d008c853892a5991c4d0232ca04dd4408d04e4d01a0e220559b1564f49a204ab3e40232273db7a204ab3e40232273d34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨unpackHints 5 15 76 [
      (14, 0x99180726aa11a176684700823560c522576e8d8aa92110176a0ce633e700823560c522576e948b28a11017920ce64089918e0595581848e663700861599092154f3a499180726aa11a176671700823560c5225771b2ac2f23100d7a04ad498ac2f23100d7a04adef99bad0310156a04ac6689bad0310156a04acfa39b2ce310158204ac5f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 7, 2, 0, 3, 0, 3, 0, 4, 1] 11 2047 w = true :=
  ⟨unpackHints 5 15 76 [
      (33, 0x610169a62675563454e51012abee2441a793d7019c415616629124aa8232c05468e30912ce4661014b25c254a27e753232c05468e30912ce94232c05468e30912ce6a0118234dd452217636db204aa3e40232273e9551014b4582449e7a91251014b4582449e7a913b204aa3e40232273e9651014b4582449e7a93b51014b4582449e7a93c23260546ce30914cf5a0118233a14522566ec222a40652c8119d1145a859c6456440094d69181008891a0ab51ae33450090435612531d69486019c415616629124aa92004a640c8a59d3afac40814938c455a0d2fad100883598a941d51912232c05468e30912ce932004a640c8a59d39c892004a640c8a59d39cab51012abee2441a7969f61014b25c254a27e75951014b4582449e7aa47a322a11017920ce64ba30092a090e85daaecf22004c748c855a15b9a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 3, 0, 3, 0, 4, 1] 11 334 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 3, 0, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 3, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 3, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 3, 0, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 0, 4, 1] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 4, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1878
