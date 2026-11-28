module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0028

private def images : List Nat := [
  0x138c0821b251040339102ae6c308047313192846011c86c24a11006439738b0ce1020c4cd44010c2629f282048201506cdc65104093131718480120a3be4c008c463973820c0111c86c24a1180e4122a9b040311cc4c64a01046521b09b804121865ba7000886429f28b0023110e5ce2c10088332327a800001662a04001046531319b804309486c26e40804828ef930807c24a6246720232531c919c049c0c243dab12184019cb9c52372e7161006339440090d9c4ce8204022a4d33a481008a8b4048204674d6d12144019938bcce51002449b10126e309106ac489b8c02322b12184019d35c404720466466b011c8119928ac487b08032e7194440229e76a0049c1023396d011f2408d05b60e20048934ea011c6122136ad629b8c0232299816e30910694025b8c02322900a2c3008a7a4ed53e70408040126e62a271a4f16be4a200483b5317c942011026c0c023a6b00a6e3220d2ae0d0091279d448c9634b880334807c942441a740a6e3008c8adb03be4a100899016e30910696628b0c0229e99896e3008c8a6428b0c0229e91bd898c944019c651002436711bd698c984019c68204022a4d8096e3008c9a586510024426f70a6c3008a8a407535f14900204c4672cad820007c14462467148c0229e98b0486180453e3300a2c22a4f3a40651002435f1019a81008a8bc483008a7c66c120c022a4f8b04861804549f1039023426b2b5ed3c64a100891408033a6b4b00651002441af01a081008a7b4cc1008a8be4879d4d9c524008cc4080453e7013944019898c9a7549f14900214080339699b04e200cc9a62a801f25118919c53200ce5a62c14c80332297a8126115138d2e048c2441a55b9a69204022a2f0444674d656a22651002449af0408a93ce34b04f011928a5663a5f19b08012a51011891adc603a4a231233c593011c91ae0674c40231278aa426c0c02392b419ea1008c9c58651002449f11bd319308032cce5080462632701336115138e029b8c02312b41a4a1008c8be0692040229ed3b5517c9020106963e33598041add14cda6010d020048935ea84c80339634b1931008a89de883402549e7490cc40804545f2129c6011914cd428b08033a69,
  0x1882839734b0041398a3c64820182339734c542620049c0ee0104c71970920806184a7c53330090129f34b0403288e4cdb0008c4521f26c006209d25c52c00886441b37a902838049b0ea1008a341b34b8c01408c4cdea008c4441b35b802410ce5cdb00100a63869818003088c4c56e00082339714b00e301901aca830044721706c806130889c16e0100a11a2e4b00a230489bcf1118085122c9b806130887c97011810411ea9b0c013a082b64a50082930f14b8023118e4cd70100ca440ad9b944048466c12e0100a119b04b8403220e2ae6c01046521f26c000010465b92c01882731734c4c07088c4cd7010106229f26c004131483be701200a818ad9b880530489bcf10104a6192e9c004509924c4ef3008e129b14ccc01388a4c5b201182548f14b8403208c7c57310088331717c800310486c16e12140848af3b04a601122c4ee01844721706c880628469c12e019c4121b25c080509924c4ef20182548f14b802311924c56e0104a339336c000008044b0ea01046429f28b0c40098e5ce08]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1120 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 0, 1, 1, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0x243788443fc07c1ae00783c00f0b801e10003c30042e2c10615801ab40697fc0a6eb006e5300dca700358600787800f0f8210a5003c4600789800f12001e2703b002006b1c084f8010aa9003c4a036b1c00d60801ac9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1121 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 1, 0, 0, 0, 0] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1122 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1123 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1124 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 1, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1125 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 3, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1126 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 4, 0, 5, 3, 0, 1, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0x1097744c235c92baa084b7f109700212e389849492575c10970c4f61009ec1f93d84127ada44f5b449eb6993096f24ad24212e20425c5940a200418600830a09eb6793099624ad20142ff4285ff1281522503044a064492bd7119184230b7a440a3c844a91089532009f83e02b8428200f4b63109fd43a2aec2854c0e148b1b92c6352750664b18c484610971e213fc408588810f3d12ca522fa4d8425c3884fed16b74e2a6cf45327886dd821353321b75b4394e886dd6c021712043fb84b29688ad7a109712213fb8425c6084fef0a17f4142a64284ea0788460418580830b8394eb86dd690697fe0d2a7032e0385a9db0a17fe142a7028600050a9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1127 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 3, 0, 1, 1, 0, 0, 0, 0] 6 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0xde29b14148b38e5c23a14d8de29a9089633663746b02e4d21401a42813485100373740686680dcde01a19c03737c0686799dabf33b57c084298cb91c99723a29636262c9d4c593b14b1bd3086825f0658425c6884ff00a1806142a90ba0501740a90213dc043ab0b6a1a161892109714042a9cac75e1590340b53d6143008ab8de94b1c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1128 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 3, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1129 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 3, 0, 1, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x4d86f62d6eb05add30b5baa14c9e0958f44221f79f546107c0ec0f81dc394e82563d208875a7d5190085c42596923a92de7525c932335820c2a48a5fa1ca75916d060443ab3c13000d2ff52cb481d49963a93320a6e9006e50a563e23ea8be0372892b1f21f546201b9468b6868f04bc0b5ba349349c26ad1924d268210a448a5d68e826c06f11a36f0901bc4807600006f129d49733a93340427b510bb79d497002154c8b686cea4cba2180044300288bad806d609dc5a63b8b46771690ee2dc9dc5ba3b8b7a730a08e61419cc28f3b8b4a7716ece61421dc5c039852e8313f90c27ca0c4fc418a0a8502dd0a0572140af418a08810288faa301f803f3ea8c67a0e7cf04bc9cc0e03a92e2771520ea4cc1cc0ea),
      (4, 0x4e0d16121bc824379a706a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1130 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 1, 0, 0, 0, 0] 6 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x1a4387348710690e24ba102a98208510a6c8502e54a2a9a885354281ca8502e90a05da8713e50e27e9fc3b9438a027f0f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1131 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1132 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x1604292accc35599a2ab33495c4d6aaccd45599acad29d95666aaa48c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1133 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 3, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (38, 0x1a009e3385686409b8ce159d9c2b3338fd26616daca14b99429fb28540641c82c73a91887422e8b005d1602ba2a1d74581ae8ecf608aa8ba2c11747683045555d1512c23ab5822ab2f80b15f0178ba2c157a756ad850d5d1514b93b356c287ad40e75a81d0b503a5660522cc0a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1134 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 3, 0, 1, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1135 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 1, 1, 0, 0, 0, 0] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1136 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 1, 0, 0, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1137 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1138 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1139 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1140 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1141 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1142 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1143 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0xd70351a806ab4c30e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1144 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 1 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x367089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1145 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x74939ee714a9c806ab889d07097ecdf2741b84e7b68bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1146 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x3ac0d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1147 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1e82953c89cf7817ecefbc4dda5fb35c9cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1148 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2024e83fc5437e0a86fa2741f206a3d80d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1149 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x1030355e406a3c030e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1150 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1151 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1152 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1153 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1154 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x84814d072bd60e157c1308c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1155 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1326916525a0ca4b469617bd31691e5c4ca4b0be49526df290bb64e5eec9cbe39217bb2368ea40d23c7cbde8e93291a265631a3845d36f8805db15b436205a0c4da4588168d0e68ea185f1c2cbe4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1156 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x2a64efd40097a761ed4371829a16e51547ca1b8bb4b8f7e9013dd1c526a2a8fb43717a8214ecfa3e19e370d3ac8e27599bce05379b15e7290ba26c156cd3094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1157 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1158 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x5a1a08b20f81641f0ace4d05907d09217a162adaac15d6c7cbdcaf14df5d29eab7999d67314ab661d55cbf6185e9c2cbe2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1159 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x17a8f1252599ca4b3cbc54a33169225c4dd5d9ababa4baf290b96e75285c5a9f9217af6f8fb6db50fc7cbe0af17e55d270231a3945d3748805e115b43a205a25aaa1d8816930e68ee185ed42cbe6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0028
