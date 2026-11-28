module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2400

private def images : List Nat := [
  0x584a7c8c46511115c069d1488388c64c808de861214f55804a204c740d243d428de8601193754809d9861215101233b29f548ced9d9026d6060114f8a84861016a48ce00ab771a1269569102b6819cc9a5659d8808d1861214f00af59220e595a7102965118e9a627142ab019c54cecca58049204a638d00284861014940ce9d4808d9861214fb284861014940ce04c808d1861214f33a50009056de8a48e17655c55c8c05444861017a48cea32f1011433be48b32ae1a66034165010c2aba164364ba324a3c6e0121e53418e100899d954120c0bca0a231d5010c2ab1d644a0b33840ada0c2291233840bc24c22914302505090eb55a55304871017a48d01024871a0aa5da595c0482054530cebbc0492054530d0adc0482052530cea3c0492056530d054404a2056638d2a3c4851017940cc12080bd15033993a480482056530ceb3291011433be4805a752322b48cef8a84861017a48ce34257009056be8a142d5019c55a66c05a2f22a6d38d3564ed1011433be889b2d1011433be88a284861017940cebc84851015838cc121543008fbc593011cc408d3ade0b009c65119285ea930102bc24c551e512212200cdbadd512912200cfbb61510206a224c75d65b3ab01ae60321a50188c82056a494f3221250815b388c1215281817a308e0284861015940ce9b2ee1a6a03416535c02ac1d24288c35440bba0c2291203944818566511235440bc10e23152150c09220a231d714880a21503399615c807c9103315415480bc10e331527dc4851015940cc7d00492056530d08a804a2056638d27d04851017940cc03af511a09595b203e7122aad38d3704ab7122076956ebc80482054530ceba80492054638d090880bd15033989a280492056638d095c4851015838cca484851017838cc15d123008d7c554159103008dabd52349d040817ab08a341d6408159b08a12254200cf6ae17508809d994341c933a502004bbb51433a162004bab51253004a2056740d2341122004dbbd5412212200cda2dd750880bd192341c935dd0408159b08a029c4408d3656179baf01aea0321a535a0e2004bab51215208200cd92dd6702069daaa121a59500482056530ce5504861017940ce34002ad9d24288c12006bc9558388c71880ac2c812993128c0bc90c23a1514080bc90e3315403046a28967411205046928966391034802bc1d44288c1494881817a308e32002bca145308e12154818179308e0308a71857a491034040bc90e23154130c0a290e24257010c2b31d444a0b128c0a224c23a17028c2611d444a175500492056638d00480482054530ce0280492054638d00484851015838cc,
  0x121f551013b40cc202747de2662d2381802ad9d24288c64ea9011c71aef0818406de4e22914918407d11023156408c06d24a23a1771840ada0c2291281840bc90e23154408c0bca0a231d5a98029d9d04288cb88c06c90a23a1599840ad9cc22910b88c0ac10a231d3b00c25d5c444a0da88c09d9c822991501848da6675523b88808d14833993149483008fa4596155103008dbbd5258dd595e074b080bd2121adc83008c12914200d17b65712912200cfa3617a8dcb95a074b0803560e2004bbb512355102004dbbd520120e408ccade4b011d6408cc9d60b202ae9a98685d2348d9585dc79a880921427de8601191b41026d6460114f2018e9aaa685d23941026de860114f202ac8aa6675d23aba69011833c6ca33a502004b6d11665a69011c71aeb089553b3d07ab040349142004d7c556302505090eadda5b3a69011833c68a742a9011833ceca33a172004b6c91412912200cf6de15010d092856ab50f0188e40957acd91658804d5c234a0b64c808da861214f935027de8601151650804cec2341cb010ce92854b410d101528190ca5de51011271a0aa5da512217200cd5d5d3011d6408d3aae0db4c808d1861214f121563008f8cd9533995100899c5565444861016a48ce6d5027de4601151201f69aa28a34e301297309138bdabacd026de060114f33993100898d95401297309117b64b012d1119c99aeada5c049204a638d0102f48224a79da5012573090fab60b61156300559c50f85c804d5c61299334802ada085308e758804ce8612991a5d8a3cdc81009085404bc8ce62848858804d5c612993838d261017a204a650808de461214f449427de8601191859026d6460114f1d9cc4d60a200d202ab37119138d37052ef12247695706284871016a48d0ac1c65cec20118953004b204e848d433a152004bbb5125584861014940ce00a886115095de712006bd1528388cb518a3cdc8100903221250817ab88c1494881814b308e03046b288e84914849c65d6c201189b41c65ce8201189732a9012071aef215006b21528388c5304871016a48d0936065d6c2011c90308a71856a491005846a288c741129b2a9011c71aef0754804cec612991902f471a0869563]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2bb0d1168ba5150f962b9074154cb6154e8d154d2603ad5f1531de2baf82168a80038f471510cc2b90402a0888290b6f1747441530de288c3b278714263f0d263f16253aee03cca220dc831a62ad1a62ae2443ff236039154c90154e5b154cf9152d821530fc22b5cc22b5cd21a4e803ccc003cca420dc841feec41feec51e32ef1d5872154c95154e61154cff152d4e152d8c153103168953150f31150f731c3b3f1bbccb1a62af154e3e19a4ed182835174745174746152e91152ea0168a7d15100214bbf713535612e5bb03cd3403cd0911d393100c530f89b80e85fb0dc03b0dbde30cdab50bf1af0ad32d0909c403ce9603ce4c03ce6c03ce470871c007f3b206102f05db3b043de303b1ec03b0e503b1110182970280800180ab00006d),
      (19, 0x31acbe168ba62b9075150fbb2dacee2e89572d8eb6309dd92e89562d8eb52f13922e89232d8ea6290a4b290a4a290a56152dd9152dcb2c25a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x33b96f348cfa339119320c87350bd633b994348cff339138320c9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x3e23e33e23e13e23e43e23e23dbdcb3b4e441a66a8043cab3c27ff3b4e453a684b39a9ed384e4e3830eb348d35348d25348d1f348d13348d262e8a94168bb92e89cf168bb7168bb82e899e2e89a12e8a852e8aa02e8aa12e8a9f2e89dc168bbc168bbb2e89dd0280880e86130e86120e8618370c50370c54360771)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2bb1a94c2c9851af642bb1b02b90ae2b902b4c2caf4c0e80290a54152f312bb1ad2b90ab1510272baf632bb1ae2b90ac2b902a4c2c9b4c0e7a2909882bb0ca2bb0c42bb0c52bb0c7502d7b2b906a4c2c724c0e464f981d4c0e452f13934c0e474e2b7d2bb0c82bb1ac4d239e152ec82bb0c62bb1aa4c2c92152ece2bb0cb2bb1af2b90692b90ad15100d4c2c944c0e754b07ed154d252baf5f154e8c4acd241531dd2baf622b90291510cb290b6e263f15253aed20dc7f1a669c49b31a1a669d154e59154cf748300422b5d021a4eb20dc80476e54462e2245688a154e5f154cfd44b008152e8f152e9e15100013522143668f0f89b01a66950cdab640d2af09098a3f02821352204275c40f89b14171060cdab440d2ad09098c3f02833f00a0),
      (33, 0x52395054223e52395552394b5239535210f8320ca05239575210fb52394f5210f5320cb5320c8852394a52394e5210f4320c865310ef5239455210ef4d239f5239565239585210fc320cb82baf612bb1ab4c2caa152f4a3e2b94152f2d2bb1a82baf60)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4e2f883e2fb53e2fb64e2f9a152d9314bd7403cd194366a20dc18303ce7c1a66a96643015e5c7803b126263f5403cca965e6ad154c92152d86641c9f03ad65038f512a08dc6126f603cd1f11e87f6036eb03ce82086ecd63ab895e5c7903b12b22b5d203ccad1feec6154c97152d8f150f77154cb803ad64038f502a088c14bd4503cd1843668e0dc16003ce7b1a66946233cb5e5c765d2e8e6127a703cd1e11e88f60378f03ce815fede1062f685e5c775d2e89598d3a598d32598d1c598d28598d1d598d2d598d1a598d1b598d195c89d25c89ba5c899a5c89a65c899b570c14570c135b8c11570c125b8c10570c0e2a06f12a06f05a86e858b982598cfd58912c570cc103cd3c4c2e8c564d2a03ce9b4c2e9d03b1f5558ba44c0ffe0390d0),
      (25, 0x4e2f8f6939656baea269112b570cf969396769110a693980691128570ce86ab4ff691127570ce76939646939666911096822436722676722683e23f03e23ee3e23f15422553e23ef3e23ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x875d8c7cdd9588f35b865d86875d8a7cdd9380773b865d8485d56485d56585d56785d5668409f08409ed8409ee838a0e838a0d838a117e53cb81e4347cdcf982ef1d7f60f07e53cd81e4e07cdcf88076dc7f60f17e53cc7d99617cdcfc7b72447ac01c7739b6791e207739b87739b474ad2674a73b74a73c7739b27813047739bc7739ba74a73d70b3376d2e2070b33370b3346d2e0c6d2e1970b3366d2e17762d0b75a7d270b3356d2e1474ac8e74ac8f74a6e274a6e374a6e47393ff7227227226c870b33a6d2e02710f726d2de170b33970b3386d2dff6d2de06f02a46f02a26d2de26eb0896eb0886d2e006c8234)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0x773a46773a50773a4b773a40773a47773a4e773a42773a3e773a41981138983994773a52773a4d773a4f9133e49544506d309b9133ad9544489133a49544459133dd95444c6d30969133f69544526d309e9133a89544469133de95444d6d309795442b97c10595442595442f31b1136d30764f981f961bad91337995441695443e6d308f91336995441395443b6d308c91337095441495443c6d308d914f489133f994c86a4aaf87263f12253aec93e2538e737749b3038e7376914f62914f38449cee22b5b192a5208ad0d98ad0da462e1e89c85d914f6689c85c449cf290a87990a8818f5e768e73708b8d2b8d71208cdbc540d2ae840a7e6f02c48ad0d889c85e8b8d2c8ad0d78ad0d689c85f840a7f6f02c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9916a1b34da6b2af26b2b17eb1a6e5a928e9ae39f9ae3a00af3865ae39dcae39ecb0ac48ae39f6ae39c7ae39c5b0b633ae39f34aa02e6eb1696eaa694aa5aa6eaa6aaf3864ae39daae39eaae39f4ac9df4ac9ddfae39f1ad2d3cac9dde6ea7e4ab348caa1305a92978a6ae4ea6ae4fa6ae5ba6ae4ba6ae4ca82e35a6ae52a514f5a5191fa81b84a6ae51a79f31a6ae5ea5191ea413656eaa2482ef2181e4327cdd5382ef209e6ac682ef7c9ced129ced106d3375a1f0f081e4de7cdd51a3781d9e6ad7a2f2589cecfc9cecfb6d3366a1f0ea7d995e7cdd557b70f17ab70c7ac01a9cecfa7ac0176d336fa1f0eea0e4a87cdd509f73889e6aec9df23a9cecf79cecf66d334f9a651e9b98d77cdd549a6520991aee9919659a64e29919646d3355),
      (96, 0x7cdd1ec669cb8d70827cddf588f35cc669c7865dac86445ec5b8957cdca3c4e724914ef691326a8f55867cdd1ba3781e8d70757cddf2c3f8479cecfd865daa86445b263f567cdca1c2f501914eef91326385d56b85d56d85d57185d56c85d56e85d57285d56f85d57086445c22b5b585d56185d562914ef29132668f55d87cdd1a9f736dc1ed507cddf1c1edf49cecf8865da85d314d8acc2e8acc308acc348acc2d8acc2f8acc338acc328acc315d314b914e18c0698cbcd1fc40d1fcbf73d4865cf0bea983bd68f6914dd2b76865bcd1f740d1ffba73bfbb5b53253b25ba73be914dcd914e16a917a17da6f5b83d77b9a6fbb83d76b83d7592a52bb83d72b83d71b83d6cb76866b6c65240d291b56738b425139913339916a39913329916a2),
      (6, 0xae3a5fae3a5bae3a5dae3a59ae3a5c8f5584)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] 6 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0x9133ae912fe09133a5912fdb9133a9912fde91337a91336a913371263f10263f14253af3253aeacd3eda93e255cc450f8e7392cfc2b98e738ecea2f8cc44e4c940e8914f63914f39c93930c71dfc91341822b58822b58992a4cbc81b0ccd3ed893e256cc450e1feebc462b17cb6397ca1aedc81d70c940e7914f67914f3cc81d6fc71df991341b913351913356)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0x320cc2350c002bcdb6152e8b2bcdbe152e9c168a7f150ffd2bce352bce32d946f6320c9e150fbc290a4d290a4c290a57152dda152dcc152dd4150f97d8ce49d8b0dd288c41d7871d263f0e263f18253af003cca320dc8bd6739ad5f4aa2443efd473c0154c91154e5c154cfa152d831530fd22b58e22b58f21a4bf03ccc103cca520dc8c1feebd1feebe1e303ed3689b154c96154e62154d00152d4f152d8d153104168954150f32150f741c3b401bbcc1d27395154e3fd1a527182831d0e847154e42152e92152ea1168a7e15100300006e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x320cc5320cc0e8bffd2bcd81e7ecc4e4dc73152ed1e6401b2bcd7ce57259e4dc74152ec1e3195f2bcd8ee264dfe1cc64152ecc15100b4b07f8e6402a2bcd7ae5725ae4dd66152e8ae3198a2bcd8de264ede1cd91152e9b150ffce0bc092bce08dfd3aee0bbf52bce05dfd3b4de12532bce10ddc5dadc0f6fdc0f2cdb8910320cb6320c9c320cb9152f4b152f2e152f32151028150fba290a49290a48290a55152ed4152dd8152ec9152dca152ecf152dd315100e150f954b07eeda3c78d8b0dc288c40d7871c263f1a253af220dc868e7381cfc2b68e737d154e5a154cf81530fb22b59021a4c020dc871feebf462b12456877154e60154cfe1531021c3b3dda3ca3da3cbdda3cc7d1a526182830da3cbbda3cc5152e90152e9f15100100006c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 6, 6, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x263f0fcd42b4cc43eccc43f4152d8122b58dcd42b1cc43ebcc43f3152d8b150f725c8997e90aadcc4386152d4d5c890f150f302a07ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 5, 2, 0, 0, 6, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 0, 6, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xea0bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 0, 6, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 5, 2, 0, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2400
