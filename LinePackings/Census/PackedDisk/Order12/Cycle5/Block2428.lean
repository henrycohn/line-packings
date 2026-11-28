module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2428

private def images : List Nat := [
  0x1202ab99232156008c4a2156839930090a818159308e001c481854629122014e408d365617201ca81856651120104c819d455a690018271012520d02018a71857a49102014c408d19d5d712010bd24c3396540a90200cd92dd62014c408d1b4dd512010bcaac3396581aee408159b08a010569b150451e70104aab99245a270104a9b2d0451e771ad02004bab51201054b3150449e71200abca8e232270104ab3290449e7acdd01aee0321a591a142004b6bd16bcdd01aea0321a581a4e40817ab08ab4dd01aea0321a570096408d36560b01a0e408159b08a0008e408d36560b04dd01aea0321a512a8861017940ce40812b2a8e341a500906a289683993100d05111575e4d01186a285674112300905091575e4d40952200cfa3617819d22004bbb51441a122004dbbd5480917200cd92dd501a049205673154019d02004bab51200910200cd92dd500948200cf9361530050611d444aeb100c86115784a8f1008871a165524d03a66610158204a10090619d444aeb00810a224c33965b3a121aea0321a5011c6a28568490d302125090eadda5aba121aee0321a5918106d2ea239235129230051bbd0d01050b30d4449cb008cea289285989b41cc1a6a022a67800d5611c895d631490a81817a308e3225050815b388c1224a81817a308e03ac48185462912101528190ca5de5302125090eb55a5bc1cc1a6a022a6701844bca14531c91014881a4cb51e583aa6610179204a8180ebcaaa231235005671192452270089671992552290005461150449e722a808d992408ceb55cc1a66601151452c26ca0a200ceaddcc1a666011511008871a0ab524d9aa35011871a6ee510158da6673123aa46c859c79a8801224a3008f8d196359d02004b6c91414910200cd5ddd554e35011871a6ee0288f9da28a34e301850ab1c895d650184e9b2a885d65b80449b8c8a299199140ab1d6408d0a99d02004b6c916b100e9a98685523b100c8aa6675523b900c8d14674d2305a2f22a8919db25de0e1a6a60119353275011c71a6f0b19d02004b6c914b2a33011871a6ae33236100897d152341b2009057de8a6a282bca0a200ce33a6c100898d954619d02004bbc91433af02004b6c914611409d9d4408d05100e9d9868552391a0e40817ab08aba46c855c79a88013a76200cb4c594142ae200cb4cd9603275119c92aef0122123008d7d1560118a309117d2575100c8da6675523ad9cc1a66601151922826de0a200cea11408d992408ceba2826ca0a200cea22c26ca0a200ce55a33011871a6aebd5cc1a66601151022826ca0a200ce055cc1a666011510100c8aa6675523032847185792910,
  0x9d791a0caa56501052b2a90435e71010f91a96895ab1200a952ce2322700a1741a4eaada50105462ad243e277418291016520d43480ebc2aa23123202d112a8999ded2019312ac9a9e2facdc6610178204a802ed11a49595f415810a224c3396580af5019c55a66c12993011c74d6d0341d5011834ceca101d35119549e3701257122076aeae00a4f2228b69e36b0a15019c55a66c80a57019c55a6ac00a15019c55a66c81ab7009056be4a81af2009056be8a50a933008f8a596902ed309117957561ad4100898bd52b0ab3019c55a62c1410a3008fa5993038943091155a4d13148200cfa4a170508e408d365a0b331d02004bbc91415c10a224c3396504c5661150451e750ad3011878a6aeb0993011c74aeb000993011c74aeb098229232af38d771550a818179308e002292326f38d75b0953011878a6aea02cd122477957015608718179288c00953011878a6aeab98281016520d29d5c6610178204a65671011433bec8b3271011433be8863ab3011433c6c8ab1d01a6e03496512995011c79a6f033a12009056de8a12215019c55cecc1291501a056cece14a17019c55a6ac1225701a056aeae34914009457c6cc00a9122acd79e69009d551190ba6670105271a14436eb74ea6610178204a011d511a099aeed75606610179204a712d0100c9aae4d712d5100c99ae0d05086928567410d041c491856629140408a918566510f12812b228e341a51200ca2ad023a6703856611524522700893819d6626ab0398281014520d2b4dc6610158204a40a543008d7c55620154309117b65740a8a3008f8cd9640a123008dbbd54201523090fa361740a4a3008fa45962018a30911a3e5712010a4aec339650105462ad0449e734a0e40815b308a342ae40813b308a100d42290d93ed1342482004da3d560114c408d1b4dd512a88200cf93616100c822acd93e9175a66610158204a100d222a8d43ef165a8271012520d0008d6411536468f008ce4289785593509163008fa45935090c30091b4dd502890408d575e4db454c3cea023923ba470655c55c8c081a4e1008baa59601844a4a16531c98009511a4972eed01a44409558399663ac281014520d250096309136468f0095041a4c23ad5000943091153e4d5098871017a48d02014c92057a38d00104eb2992342a910146b3092441d510106a28968399320186a285674112010ce4095785593302049205673154202869285663910010cc4095574ed1011829d9d4520d030090a28567490d100cab389245191011c29d99032154100c8a30968494f10088b38d454a0d0114c40813a38d0ad94c3c660239235090c91817a3890,
  0x12912200cf6de15aa5d01aee0349a5b4d8e1a6a034165acd8e1a6e034165b4d8a3c680121e512914200d17b65750995011c79a6f00189412a49646ef341cc100899d9540089541a1372eed12910200cd95dd50089333ad1626ab612ce100c9aae123024f509156963750a8c300919a5d66d8b0452435b8c001896409536468f12912200cfa36172019112ac999df4010d2509178368f011d511a095b6f201195119c99aef0655d01a6e034965010549aad0435e73028f5091769633350106caea2392371acc100899c55440a5701a056aeae]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 5, 1, 0, 0, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 1, 0, 0, 3, 0, 6, 6, 4, 1] 5 29 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x704)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 1, 0, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x8a12f84509ac42579611425e08a135084af3440425820213a10109688084ec40425c20213c10109588084e43e141e1f0a0b0f8505016c2000b60fc05b07702d83307b10e03b88581ec4360ee21387710d03b88441ca8ba0dd99686ecbe43424f619bc0a0c534d8450a282e53161142bd0b4cff8450a242285781597a20a1d8c84d088c165630143b1409a1108450a2022851a0b2b0e08a160050ec0826844011428708a14602cac1422857e12407308a1458450af8200f020f0c5707450783a282c1d13fa0d894d06079582cacd416565a0aae5f0409fc826a2fc155cae0aae5805572c826a2f8155cac0aae5504d45e826a2f00b5bfa05ae1b040a03016b7780f517406aabe03555e812ccb409665c04b33002d6fc816b84409665604b32c02599780e096c05055c010274),
      (63, 0x8eaaf03766541bb2f614463d0a2320051192a05b07a02d83f816c1f03d886e1ec4350ee219072a2e03766521bb2f5040a4d026a2ec0b5bf608144502d6ee81ea2e00d557804b329025995016b7dc09664e04b32813863d09c32004c12f42597a011d55e86eccc03765f816a69b112145084b13044850e22428c1096270890a2044851a212c4f0c4cff8890a24425896244073112145884b13447557c1bb32e0dd97d016c3240b61861ec42c0f621387b10982284ba1142691095e308909784484d4212bc9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 1, 0, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 3, 0, 6, 6, 4, 1] 8 183 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x1a0b368d058c4675ca632a9a218d9988c0a6885f660e29b2d014d9658a6d0105c604a2d42161658f48aea2dc5366842a2c4114d98e0a6ccf053663c29b30914d9690a6cba8536598000768)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 6, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 3, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x2815369841218c09fb85fe5c728e59d179d7a0bb140451cbf22e67f4903539c7e1d6a40d4212df4729669a90b4d1be59ab8d2cd5c5966ae3cb1d1005728542b2a0f1560848a8054e5304d12934ae0e7b834a3549e504c0b28154313e12109f09044e0b8326c0a3931c44898e22848e170263888915514098e2264c711525ef5310dad0486d67c4af05d216c63925c49081a61e3f0e901f29778df65a492e24e4971231becc2125c49891c2dc39edf61df0740e965cc6fb2e64971252470b78da22a86b0444477644227ba68e357048cebfe455451227ba5913dd3071ab7c436b3b21b59b0f7c16085b18c4171142069860fc3ab47ca5d637db5e1e7bb50f7c44c6fb75c3cf76b1c6adf8e7b7bc77c1ce37dbf71be1e48e965c46fb70039f1211c6ae00df6f146d1290358259),
      (39, 0x1c4ed1cee41967698193accdc1b693d8db49f06d9fd436cfeb1d66d54eb337274281c39cb161ca63d4e276ec70aabe37e1ec1baa9b4db49e46ca8bd359ec61aa9d00c09fac51cb3732b18797625f4a397de5ccfe8206a119a58c88d1871867631233216e9958c40c978c856541b31818f18a09dcc2090e51aa4c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x124deae919ad9483306a3d905d1c33008de3af462e7c22ddbc915eb7e894e0544a71922193810fa79a86e52042f276a1265950677ea82855f4070789dc2b9d02edb87a3db44079c41ffc968f463d87716b53f391d1594ed0fb07ea7c00ab3de70d1e93a58f39b6c780038)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (57, 0xb48ce55986462ca44596572dcb1888e5804f9ab83c315f6376ae2d3456cdb02b2991d595404accbb9559fdb2a8ef1953bb08a8f22d53c52f2994d8d49c618a4e30e52ecb62938c3547a420a2675d508516a7f389d3f9e1a9fcdef502ec9a7b77613dba189fb2844f6249905c6f885b18a40d3b81f8759271dced3bbb149c773d4aaeffa6fda5134d4d49a6a694cf0d08e7c4dd2abad639f1384c750f8e7c4d92aba489760e14b39bc25573fd29c1609302b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x6fd4a7382b8c1b3ca48c2e3d46fd4bcb72a825b953f4dca9c16e54f1b7a6d39bb5564ddaab06e5420b6f9ca1b1a56ad48f326d425936793e1b1a568d48f316bc24eb5aa0b5aa7c74d48f3069c126349cd096bd0f8d273646939b2b49cd8da3d29ed0389c681b31b40e1fd9e6b76cf35c3679ad6334fbcd9a7e00cd3ef9669f7bb34fbd99c8a44b8bfec669f7f925c55d85cffcc2e81f26389f931c4f97bc61842d67924b8a72edabd092e29a49714c4b3988ae2ffc56f9278ccc39065d75f32889a192cd44b5e87f641c6e31db6d58dd47cc5d0f862dae2aa3b4e185cff6c2e81a622041b03ce6d8698dcc2e81e60e3ccb03ce757fee06bef6495ef1872f7dba485acf042de8e5e088c8f3dd9576d5ea3cf7661cf8a40e7c51975821ab970d65c6037adf24e56c0a9cb5e7f8),
      (96, 0x617478423373585d1ecc0f3be885d92c3fd8a61dc180b7a62986ea33c31db0a16d1db0a5cf384a8ac423385a0f1d0707acce8344983b8599581e776fac3588170b4c0b85a2094d6305410482535cc0f8589f586b902e16b8170b5404bdb1f1ab67006d9c7d6ca5c01b9bdf1ab60c0f3ba6079de3d7a2edfd4ba8f8d5c37fe04a3fb248dfaea4afc3b837c6ae23efc379f5b29ef975347c6ae13dd43a5ecc062f5e8237927653c93b1de49d88f24ec1216b3e3d37325e9b974f4dcb87919163c8c8a5e4644cf231c5791911bce77297186ccb8c360791907bc74a19a4e682f071ff77af743b82a8199b768ed8d267618bcbaceaad782258ea02d774ca1d3a25e3dcf4ce6e63aca7290433908325c79b4ae22fb271e6d1388bec5c79b4ee22fb96fd4c3b82b8c5c2d2c0c2e3d6),
      (29, 0x10dd7ea8d331ec6998f236ac071a65d58c8e04c6078a6303c506563508770632de98ba1bbd8917f54385b415c59863d85d054dccbbd6e65ce4576d4d85d1eec0f3bf8a28ffc4ca61192a3eeb5e8657454aa401a40225d323114dd6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2428
