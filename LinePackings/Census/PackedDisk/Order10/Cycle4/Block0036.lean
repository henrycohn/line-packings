module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0036

private def images : List Nat := [
  0x9022a23c676a04801a0a71192019424122c9b8c800950611d361880149ea4c606408137b4ab338402222a6c9409b09119de84194204a2f2b602718134acad54448901a671206408127b4ab03c488016661142610119a4ef340801324a4b850200ca9b1e804d44609e88184a300889b9b004446611c8928cc100907a17354404609c6921c6610138a46b120c023a2c5cc4a300904b9b2121c604e2b2b64f1220059984011c614dab4c4809b14e1a60633880132295cc04408d05b5f22022a9306971840722062ae6c54848881a6711c0818532ad2c6188014e295b84e200c8929b004846611c8829c09b0901a56601880132295b8483008e9adb05300470a069204a300889b5f09a60b1b9a601186200517a573508803492c7c140408d22be2c120c023a2b6cccc1008e8217301880131e95c5c62004c8a5730404878166611938246e59804101c6640ab9226c5101179c6903144045e71a6717246c59804708c024d2b6c2517246c5980410104540ed9b804119ca8224c71840241a85cd02019ea81192128803492c7c04033a044b24a92804609c68218a011c281a4800a06720ad92942300886be325ce0d1b9060123372c6c418048c9cb1b106010043090a8b1f2340024394464c02200c87a9b000046611c882804119ca6a2120088a8192c938061008e6a171018025392464002611464ba7001102329af8c802511883be709c5cb1b106010043090c5ba32008803292c7c01172c6c41804200c24316e8c8023008e4adb02014c989e88188054a226a1c62020e6197240942200d28b1e8010c24326e8a802200ca8b1e8120067aa0464a6b8346e4180454804609c68204a300886be329320b1b9060100c119c48224a33840241a85cd8e200533a570128803312e8c848200ca8b1f2120c02416d7c80c82c6e41804010c2439709b26c82c6e4180401102349af8a80a0118271a0801046829e89324c5101179c699454403da71a5935101179c699b2091b966012505100f69c6900046711a882a327246c598048494403da71a4117246c598040414403da71a40001182599c812080341ea6ccce2004c9293101102329b07c804408d05b9b21214404a2f3b404820535b4ef,
  0x130c0249315b8ce40810934ab3390204a2d2ac48200cc5c5f20110233a6b6c004408ce8adb394404509a871a0e009043aa6c3b62f9240458c697c66c0114783448901447199174d662a04098986045e92ad862004a9bd3169e4f8a802415c09b08938d7001902041ed2ac043090e6ae3200986045e92ae0d12a40491c63388012a714b1e76ce2a0090514c06611ea820ce1008a8c9a8128c0239336c004618519ad2f200c2441ab9b8803090e6ae3212080332717a8ce100889b57079e336a40458c80731501a6462018a938698184a200ce9a62c64944045e71a44a200cc8a5f27ca291b16601192011427a20650880331317c800408d02b5ea010c2431717ca2f934ea408040018453869818003090e2ae2c00888828ef9304e3008c8a5731280461a6e820ce0090492a2c646691b96601193011427a2062024a644677a04a300909b5e82014c74c678a00e2326a3c50203004509e8818005119119de8010c2441ab9b84a011864ba7048e717ac06696299ac6e6980493e291b1660100f8a46c598048be691b16601048200ca8bdb2010c2432717a804122065ba4c338024122a9b006009047aa2c00004509a8718005100f69c69001e91b166011237c66c0114712080332327a804408ce5cdb0320025122c9b91012a40611c6138066122a92040820933b56e038488014461802200cc4c5ea1200451a2c9b902818135b4af61880129f14cc02200ca4bdb033040222705b84a3008e8cda81388032a326a052019847aa0834002411ea9b0483008c8cd6e740cc9812450942610124c4ef74c4880144618483008c7c57333040221f25c050019c44b24a01186149714bc803090e5ce2c000487014461902011468b26e200488196e93004119885ba70200c2431717c8023008c4c56e12080329f26c004408d06cdea010466226e82942011869ba0812880331317ca2c9ac6e41804010c2432327a802019847aa0883902048ed2ac48019c48b24a120c0239736c004119c86c24a01840221b05ba0e1224051186010c2439738b12374e2b019a593c0460966820049b14e1a6066188014a0a4bd02718109acad409c604e2b2b5c640810934ab7098604e292ae42618117a4ab,
  0x4a200d24bdb0310024322a9b84e300905cda874d860406b2a0c8100906c96e5008c909c6820440198892a0e11006621ea94002332447220a31002431ea8c844019ca4b2507410204ced2ac460114e4b270]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1440 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (17, 0x24933024e86024932024e8502809e024934024e8701c50e0140b50081a60081680082a80082870082b400823d0041f9004215)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1441 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1442 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0x8cfc307531307531607c8980753120852f60852f707c89607c89507531707531507c89907c89707531406c79a0548dc0548dd0648780548de05f0f70548df0548e004c87604c8770471a303f19703709e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1443 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1444 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1445 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (64, 0xc0e760d874a118a5d08cfc40a58630d86e81394a21309b512e4da0a58640a58650d87a010a5e01219d90fd9d90f65e00e41eb1184f70d87a10e44f71133081181eb11321f0a58530ed8520b72e20ed8600d87a310a5dc0d87840a5855106e180ed8540ed85a0d57d60fd9da0a58560f65e10a58570ed85c0e41ea0e41e80bc5e80d86e90d874b08d4490d87a40e44f60d87850d57d50a58580cab260c0e690a585f0a58590bd2d00973070b72e30a85a10a916b0a585e09cb6809721e09721c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1446 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (50, 0x224a5f08cb4a02805717c2f82187a62125da1d57342099bb1cd7311cd7371cd7321cd7382009b51fd9d31f63251ed4891e65df1dee201d57350ca31c1cd7331cd7391c007f1bc7a21b30e91af0eb05f0f81604ee0d86ea0d874c1a494b0d87a70e44f40d878719c99119316c18f2a41572b6184bd50cab2117cb53170bd216d736160a4815b3051572b41572b51481da14712903709f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1447 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1448 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (96, 0x3254bd0c0e4902802231d71e0c0e3d0c04d8314130280601280638074d8a2c480c074d8e28063730ca0b074d8d2c483628060228063930089228c7e20548f20fd9d72be3262757ac0fce5b2f93c62f1b422757ad2806c310a5db2ed7690c19ce0fd9d82b607f2e00620e41e92dc0790fd9db2d45582c43ca2806c40e44f52cf2bf2c43ee0fce5c09721d2806c510a5d92a57040c19c50fd9d22be3242b60832ae97d27583b0e41e62a5705298e202757af27583c29545228c3b52806c60e44f327f2a81601c627583a26b1a521865e265389254d8b25c26721865f254d8c06d384084d5e0e41e724f20624f20524491a2348eb2348ec24491b24491c2348ed2348ee23c7fb2348ef2186602348f02348f11931510471a80471a922817c14718f),
      (2, 0x31d71d0c0e54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1449 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1450 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1451 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x391a7e35d1fb360b79391a88391a8c391a8d33091238cb8535def935def138cfec35d20e35d206381d6038115a379cc735dee835deef35d1fd35d1f928096c0249810c1a1035ded0375a232e021036c0e4360b7a360fe735dec335deca3569df356b8234c188345d4b34514133c50833091832823f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1452 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (85, 0x35dee6425a7f4109f935d1fa3a93d8434573360b77425a4042c85f35dec1425aa73caa3b425a414109ff4109b2345d1f41da134109b133091133090140c1a840c1a740c1b440c1b140c1b240c1b340407740407635def835def02be3133a0c4f35d20d35d2053a93d53c15043811593b5b3f3f8b2435dee735deee3b5bfd2be3063a0c5035d1fc35d1f83a93e53a93de28096b3f204b3dc8da0c19fe35decf3ee29c375a1e3baa583a0c0e2e020f0e41b736c0e3360b78360fe63b5bfa3e68d43dc8db3d09f735dec235dec93b5bf72be2f83caa3c3c2a753b5bf83baa213a0c523a0c103a0ae934c158345d453451293b5bf93aa98b3a0c0f33091739b1aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1453 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1454 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 1, 0, 0, 0, 0, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x44040e44040802493933090833092143c847)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1455 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1456 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (19, 0x4b82324b42084b422e4ac08c464243499ac94a5ac1499ac1496eb64880a54830f04788c947050f46c50f46cecd464a8a45b1c14548c9448a8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1457 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (9, 0x4f02434ef0a34b813f4e42324d82084d822e4d40a54c808c4c70f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1458 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1459 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (23, 0x55899a51c88451c88551c883555a095481935400a253cc0353caa451c87f51c880521c4952107553423e5298df52107c4f80a151c8614f80a4514089508aab500ebb4f80a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1460 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (57, 0x4b80cc4b80a95c47d45b85075b40ac5b40cf4b80894b80845b408c0081960081570081870082120081f300421700422f00820500822b00823500422e00420800823256caa9558997471a1b56caa651c88251c881555a0759829756caaa3b4ebd53cc023b50345ae9eb56caa73b4ebc51c87e5a69535340bc5589985980ea58f19b53420c5298e05901fa58f19458314057c23556caab3b4ebb514084508aa83b5032576b8d56caa85630f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1461 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x813e00813f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1462 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1463 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1464 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x46424007c9ad464a875d70ab5d70ac4d82175cf0a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1465 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (28, 0x60039860038909c39a4ac08a4642424a5ac7495801499e254958005f80e94830ee5f0a7647050d4485565ecead464a895e71bd09ccd5448b054f02bc5db0ac4e413e4e422b4e42054d822f4d40a44c80cf147140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1466 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1467 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (96, 0x74c306fc5667045d46fc2f16f23d6074b906f23cf6ecb816e1a096dc8836dc8856dc8846e1a076dc8816dc88268dac3684978471a1a6c9ca36d0b816663cf5982846c9ce56c90ec6c9cdf6c90cf2c45406849795980e064b1e04482a36c71d357c2126b18df63507c6b80ac6b18e02550a567d2eb2550a42550a72550a65e71b16af1da24f23b6a31d357c1f361c86169c1fa61719469419269419169419368dab4254c2b684980471a0c6283ab67d2fd2769d6254c2a670b906682f16663d66585d45982835982822769d8254c2d276b7c254c2f2769d7254c2c651d69254c2e2c45d12c519724f1e0314ae764b23b6431da314b05638cd557c18757c157635c4961c87f63507561c88028c5076287d462695361c87e61719b314a8a60c8c9),
      (19, 0x6002b56002887191977185d13142a33142bc60023e60020c31424347050c684e84448ae74d40a17096dc074c29074c317109ae7096cf074c28)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1468 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x72839a72022e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1469 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1470 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (40, 0x53cbfe670c2b391ab4391ac36710a5765801391ac7508aa9391ac1391ac955899975c9ae670c31670c297556dc5481927480af53cc0053ca9d670c2d670c2f7429d8742b7c5342b573dce573d0ec33c50c6710a733c50d5140cc508aaa500ebd33c50f32824032824232824353439851423273008a73008c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1471 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (77, 0x79499953cbfd7b9690794996670c2a7ad2fd7429d641da0c7b43ab41098073dca341da1a4109786710a47ad2eb76580073de2579499a508aa641da1b7949977a6eb673dac140c28f40c28240c28340c28440c29779c0af79c0ae4040a241097940c0e079499840c0ea3a0bfe55899678d6903a0bfd670c30670c287556cf54819159828f7480ae3a0c003a0a9d53cbff53ca9c3b5c073ba9db3a0bff3a0a9c670c2c670c2e7429d7785d6953428873dcdf73d0cf6710a677b1b177b1bd57c1963a0c033a0aa45140a9508aa7500ebc5010343ba9eb3a0c0277b1c153438977020876f0ee76f0f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1472 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1473 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (16, 0x6685667185407f0e84328a87328a897e8ead3145566000bc328a8a33cecd7e050f7dc0e97d40a57c89ad004a767c48c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1474 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1475 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 0, 0, 0, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1476 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 0, 0, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1477 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (23, 0x85caab854ebb84d8df83d07c808861840c0383dc4980887f840aa483d0758088808240a58240a483008982823e8240a180888481c99a811a098088838088858041937fc0a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1478 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1479 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (1, 0x8600bb)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0036
