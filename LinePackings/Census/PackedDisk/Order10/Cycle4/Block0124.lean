module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0124

private def images : List Nat := [
  0x8c442a6c8bdc6830405913320150309e86cc0673040591310090a301847448c03953824672300a7491138c0e60206509052018e119305c8c01110e8b26b0184c4122a7cc04028c27a1b10288c409c684c460208a6c9f10184c4126a8bc46040885c9af3004e441935954020992821e7008c47324a8a44032a08649e55101230a287b404028c28a1ed100c874152694041190a9b22f00004309e86ac062098e9220b301c26124a8a440419449b22f0104c429d289c48028d0649e52014c409c684c04128cc7ca290114293206724c0239428224d3004e5120c9a40460a4a821e7100c86120a93c402218683a6b000c440a2a7b44850250719a51298092206794061110e8b26b2018a30a287cc06711029aa2d20142932067248060a4a821e7008c49320a7a404129c69322900002201a65a5b379e2a408041008a339b38a57348e2d7980420048648ef8ac80120cc7c66b20048331f28ac803384a4c66d82040748ed2acc40098a9bd317c9a78a90201140230464c26f300487122c9ac440190a8bdb311006532297cc46011cc8a57331002629f14cc02330885c26f30804721b05cc00228464ba2d11006429f06cdc2440043b26b100cc2292f9c1f148e6b6980411804645e95cc44019524bdb06008e50a4889cca101128bcad31002649f14ac4e302134acad800ce1293369413611c938d7032040849ed2adc2010c88c9ab138c04426b2b4c8101d0934ab130c074e292ac4c302517a4ab9808c50a0879ccc201d38a46b13080546693bd82010d07cd6902046548af8b044019524c5ed331d0010699a92d58e6f898043100274e295b58674c022aa291100664d698bc081188a6be330308a119309be4d79e2a408046be279a90201004540464ba6d0288c120ef9c0c2012127b569100ce82152694c01220e64d6500048339915960a2024f69c69009102317379e2b48e6d79804121d3010ec8ac0b48e2d798040288083da71a62d79e6a408041100642a717b444019128bdab13910018ab9b0023388a6ca2911006532698bc44019519a5ed62880945e71a4023398492a29308047424d5a40d79e2a4080401848231738bc0a2019179c691180483a695b446011d38a56d,
  0x48838805999271a6c010698a80e3098492a290388281a486ac4e820c0511931410a3018474dd3602065090550052231f13a440548c88bcad41a12008aa7b1c284c062ad2c740c09b14448c06740022a1aa80a4e018ab4b1cc99880409510088c33a334ac0c718804095100892331f14ad426208079a134cc6e5c18401a321b12e51006010cc129338bc113a5ec5900274ce98b16400902828c0611d38190e1016464c488024a71187201ca30a28936713a5ec590022018a309e884c06711028aa4d00184309e882dd060246509058cc6c4b944019d06188040953001862010253c000388c5a467100c442a6c8bc02220d07c9ab008864426e5b40620a4e821ab008868224e5b406209d0921ab0104e5321349c80609c69220b50988202267cd4292080799b140a0e201a65cc04130ce8cd2b2018650a0893c0e3020c511231008a81a487b4c014184939690100a7311138c0030984829e90008271a086acc024142921af100ca7124c8a40231208929ed0090471a4c8adc40414c92467]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4960 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xe2d704b50dc9081983cfb4079f640f3edc1e7dc83cfbb079f7c0f3f081e7dc03cfbf079660465b241e597116cc70796700f2cf81e59f90ea1d0796880f2d241e59d03cb4520ad3a0f2cc47d5d783cb400e2d943d334c5aa1b8ecb311c2d3a062bf82a75b8e169a0a9426365b946a4a40988c60e2d4c1c5b24645970c14d7170a7a2d52741195101854f04653e08ca805793202329a04653808ca781194d82329d12a534152848524a40a493f13118e254a6c463d988724f10e4a221c9403f8d987f1b40e2d741a463c342e506029d079f74161eec1e7d9818abd0a9d6c0f2cbc255c403cb2d0947880f2ccc1e59e028af308348a0f2d041e5a303453c05294a08ca840c29b81723502e46c05c8e0061bc8042ad),
      (2, 0x38b5b0716b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4961 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4962 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x2f19a65372f4d7274172a5334544a5e310c985f01a2a1f3397e4657004cae0118997429b97e61730098842178afe2f150c5829e0a6e5e16dab92e54a25b6920b04dd130bde2db48e582650ae13b95c2782b84f6550258aa04b94dcbe28d4024c2f98a6e60146b9c2621144e6ad89cd5d130be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4963 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4964 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xea3e195409539012a711f0cde0691b00d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4965 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0xbc603978abd46934055025114b36224fba388f60711ebce23d89c47ae388f7c896df0e23de9c47bf388f78893ecce23dd9f409643a92c79c3d4f3879a102223e8128711f0504d041c47c0388f84810664fe571194eb63e812e7a277cf387b1d808b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4966 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4967 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0x4a93ba9c5a5938b4aa716944d131a994a88524a10a4943149288292514524a30a49471492829722392a566a4c99f4834628e223d1c448a38890)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4968 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0xd4112)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4969 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4970 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4971 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 2, 2, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4972 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4973 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4974 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4975 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4976 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4977 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4978 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4979 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 2, 2, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4980 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 2, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4981 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4982 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4983 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4984 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x27b08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4985 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0xa302994257aa842af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4986 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 2, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4987 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4988 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4989 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0xcc6915865a0b0cb466317bccb691d904ca318be46226dec30bb5825eeb04be35f17babd68e974d23ae4bde5b9328b4265565a382c536f5505daafb435545a0ab5a4555168ca868e94c5f1a94be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4990 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4991 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4992 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4993 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 2, 0, 0, 2, 2, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x1da4efba80977461ecdd7181ce16e37d47c6eb8bae58f7dc413db845266fa8fadd7179b614eb623e16b370cd4c8e1a999bb485376815e6c30ba1a0156b3b094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4994 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4995 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x8d0fa1286822343e04687c2939341248f1186599b0cb3c9154a2cb6921904dd481aba7a3a191e975e3903a4683a56185b0c30b95e8e99466a50645e09176a6e2ed4fc572fd5f17a112adaa215d6ae4bdc8214df0329ea1f999c3731485661cbe2f5e131f6c1ea1f5c97c1042fca064e02cb47258a6d8b14dd15417840247557da1caa3ef9f8b5c3faa1d551688aa3f09545a4aa1a9e543476f474d5f8b46be89477c653cf7c941e8e9bbcdb7779b6f0f0cbfddeeb32a9b84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4996 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xa62f4d4a5f1298bda5297cd2e52965861e4acc3d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4997 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x4923c36196b0c32d764551a32da46641385206aeea9191b0c2fea959895049ae9ce98c5daa55f17ad098f9e0f50f2e4bdf8217e30326fe9b9eaac53719f03c13e07929763bd252c6a3525d444dba848b6cf8a4ea0ce073e294a78d133df3839d621b3866c66c93aa98bd95297cb3562d66785ccc30af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4998 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4999 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x2f001ed8d92fb1b267636642d8ca3db1944bb5d796bad96eaf0e5ca376b7c14d6f82cae21f258d932b7a57563663ed8ca45b1946b6328b6b8e5ed11ca590814b3d203642056c6c985907f7b1b26961c55670ccf57885baeb0435b171ab396655c21d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0124
