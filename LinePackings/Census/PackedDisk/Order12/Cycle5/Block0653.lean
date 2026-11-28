module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0653

private def images : List Nat := [
  0xbb68f122478a880644804cec233aab010d0928556a1f71215281814611d6ab66b342c34b88093d026d6c034165a3d026de4034165010ce92856821b5658804c68612a4f1011271a14bb4ab849026d6c033965951026de0033965550807de461220d558807d2461220d95d027d1460119164ed1011477d102011d7408d55c1b2bbd026d640341655444861014919d6a3c049204a61a17758804cd8612a91a48048204a619d7658808d1461224fbc9026d600339657d1026de40341657dc808d1423326913ad3019898d1447dc80ac9461220d8dc807d1461224d8b080bd1461224f8a84861014919d67d0049204a61a17142d5019cb4cd84a284861012819d6bc8048204a619d5a28049204c71a1715d123008f8aa8c15910300957aa4c341d6408136115412254200cd5c2ee93ed112a874b080011d6408ccac17233a17200556a24a12212200d45baec12912200d46c2ee12217200d25baac950048204a619d7229964081471a12010d0a284e921b71215481812611d6638804cec612a910308a718549221675404bc0cc50912740804d58612ad3010c2aba0a449b7530487101491a16550049204c71a170284861012819d4048048204a619d5530808da861224fa49027d94601191936cf122878a880b30808d1461224f3418e10093b2a883399610091a2a4894102bd1460118f5504861012819d6122d0019cb9d184a3080bc9461220f345961008fa2a48355d62004d8224aa01448de6e62467a8d89859d35100633a162004d9228a12212200cbbbaac546d3011834d5c69280482056619d5b4e8c1a620229e7a2af1011834cdc6a2ad1011834cdc674c04bc0d45090da3c049205661a0b95c0482054619cb756cc1a66022a278a84861016919d58a84861017919d55d6ce1a660232273399310091b2a88a284861016819d333a172004d9228a552d1011834cdc6a28049205671a0da284861017819d35504861017819d39da8c1a620229e7bce8c1a620229e79d6cc1a620229e704e8c1a620229e7aaece1a660232270308a71857922158aaf3011834d5c68aad3011834d5c67d0049205661a0bbc80482054619cb032d3119c55d6080480482054619cbb480482054619cb9500482056619cbabacc1a66022a2753c049205461a16120c0bc1ca2327512080ac94e332375480482054619d67a8049205461a161ca8c4c6c03396533a160090dac94464697011477c9025484861015819d613a96019898c94482e9333ac34b0807ca8a3c6c0231239ae9133ac34b0809280482054619d6b424a3be8023123bc24a3be80231230308a71855922160280482052619d4b2e5133a834b080,
  0x28c2611d2442b6120c06ca0a23ab715510200cb9bacc626d3011c35d606aa80482052619d6ab6d3122055b8c034dd60090dac14414554300899b2ce83697122477a8800488a61856821d45484861016819d464696011477c90248d96855d351006548807d2c233229201968aa6eaa467a48807d94233229a58807c9461220d202768a98eaa46795c048204a619d5a80c26de0a449e58a9027de80349a5b30804c68612a4f928807de8233229a29027de40341a5a28807de461220dbc9027d146011914b0808cec612a8f4b8809d58612ad18b0804cec233aab9b0804d5c2342eb7a8808de82332698a8809d98233aa97d0808d94233269bd0804c58612a4fb48807d14233229bd0807c9461220db38804cd8612a91ab804bc0cc5091212257200cd5c2aea21428d986011d3aba69011878d942b3a69011878d142742a9011879d94212217200cbaba6c12156300919b2ae201f69aa3469c695444861014919d7012573090fab570102ef922913b4ab85404bc8cc5090f838d2610144095695d428d186011c9628487101491a1703aab11a056de4800ac861152a3cf1b3269011c35d606530487101491a170308a71854922179b2a9011c35de060584a7c8cca22258a84861014919d7102f5819d34acad142ab019c99d9840284861012819d5102f3819c9aacada58049204c71a0bb284861012819d512912200cdbc2ae011d4408d3b416d48d9585dd3510062018e9aab0ba467202ac8aa6eba4675584861012819d5aba065de40121a5011cc408d5bc17212212200d75baacb3a065d640121a5011cc408d5b417203291011477c902012cc119d1a4d68756065de40121a575a065d640121a51024871a16a34abb3291011477c902a32f1011477c902]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 3, 0, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x1e69)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 3, 0, 4, 3, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x129aed129aa5119612061ee20f968d1014090f96a80e9aaf0e9aae0e9ab00e9aad0e9acd0e9ace0e9acc0e9aca0e9acb05967b05967805967a0596790d068a05967c0c99020c93dc0596a30593330b140e0b147c0b148c0b14270593d90596a10a49890593da0596a205933209068d07220308221a0722040593db061ec7061ec9061ec8061ecb061ec6061eca0593de041ecf031ed00208ab0180d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 3, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2e9baf2e9bae2e9bbc2e9bb92e9bbb2e9bba2d938e2d938b2d938c2d93842d938d2d93831bb6c01ab6c51ab6c71ab6cb2c9bbf2c9bb82c9bc02c9bca2c9bc12c9bc22b36c02a36cb2a36c72a36c52b36a82a36b024bcdd29bcde281a1e22297624bd772726f5269a2025ca1625ca7825ca4e22294a24bd75224b8e22298424bd762326fb1788bd07477622290a21938e21938d21938c21938421938b2193832193912093821f97321c090f1e80e51dbcdd1c08bd1bb6a81ab6b0199bca199bc2199bbf199bc1199bc0199bb8199bc914973118938a14973018939114973215938217890f1680e5149735159389149733149734159388149504139bc6139bbc139bc4139bc5139bba139bbb139baf139bb4139bc3139bb9139bae139bb3139bc9),
      (31, 0x1f950432938a1f97311f9730281a20269a1e25cb8e224a4e224a78224a1631a6f530a6fb1dbd771dbd761dbd7526a97625a98425a94a2093892093881f97351f97341f97332f477625a90a2e9bc62e9bc32e9bc52e9bb42e9bc42e9bb3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 3, 0, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x34addf0a273333944334b0753393ba3a1276399274382ada382ad9382ad837420b0a270536a8b6352c4213ae6634ae6313ae650a27100a27390a26de339404)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 4, 3, 1, 0] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x13ae620f931b0f93380f92e40a27363394990a26db3395eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 4, 3, 1, 0] 5 29 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 6, 3, 0, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (94, 0x5f31775197a15e27355d94c55e27345d94c45e27365d94993d280e3d28013d28025cbd035197973d4b4a3d49fb3d290451965c5b8c3c5a8716593b05593aff5843fe57e31156ab224adf703d4ad53d4bdd3d4b283d499c3d27833d2a3855a4fc55a4fa5432ec5368a94b4e1b522e234ada563d4adb3d4be13d4b2a3d49a23d27523d278c3d2a3c5194bf3d4bc93d4bca3d287a5196513d288251965950f6184dca664b4e194fd44c4ed3324c091c4dca594c08ce4b4e1a4b4e1d4ada55495b33485ac1485ab54859a547bdb447bd3047bd6046023c458104429c98448cfc429c96429c99418c56431151429c8e429c93429c97431155429c8d429c923d288f418c4b401ca2401ca33f149e3e0f653d27f33d2a743c1f903b874c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x61373c609c9b613740628b09613737609c9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x609d3c609d40609d30609d2b6615e7679940679948609d26689221638b01648631609d42609d326799265198235d966b5197fe5197ff5d95ce5d95cf5198125d95b45198115198085198095d95a16615e56615e65198255198265d95dd5d95b85d95a55d95e05198245d965e6507ef5d96655198225198215d96665d96644581164581145d95eb5198285198275d95ec458117648748648749638c48638c49638c4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x42a3ea485aa7485aa84c08bb4c08b64c08b84b4d9d47bd35)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0x6d36ef6d36f2702f9784268b7b674f485ab8823350834a85834a8482334e81225242a3cd42a3cc3d4a038022457fa26642a3f642a3f742a3f526a90a42afb9702fa27e64cb7dd1f87cd1f97b66be485996593b267b66b83d499e3d49f73f14997a98e37999a47a98e47999a57999a37a98e27999a27999a17999a077c5d578c65577c5d36bd3af7625457592187492837592177492827492817388c2710f2972893a710f2a710f6d701c9c42afb86fb2476e98e66d37496c9c9d4b4e355e28766bc9fd6bc9fc5e287c47bdbe6a97a0698c505e2886)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 6 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x6136bb6136be6136c18b269d6136a96136ae5cbcf842b5d95cbcf35cbcf55f30f35e26da5e26d95e26db5cbcf65cbcf45cbcf93d4b473d28fc8b4a8d3d2903593b038ab30f7b67483d4bdc3d4b273d2a3755a4fd892e08884a833d4be0884a823d2a3b3d28793d28817b674c7cd2ab4c090646022e884a80884a814c090846022f6507f53d4b4d3d290726a90b87ae3f42afbe702f9f702fa73d2a3e3d288d80224942a3d74c090a8601c5401ca43f149f3d2a73859e8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (95, 0xa638b3ac69339c5bc88234278c4bbdab68657dd1ff7cd1f7aa73bf9c5b5326a9849168f78c4b9ca1536a78c6537cd28fa1536c762510a94da76fafb92828eaa6381aa63831a637eaa8ac49a637cba637e6a79deb2828e8a63816a6382da521f12829798c29e38c29fa8c29c18c2a09a41b4e9aefdaa356a59aefd9a2ecdea15370a1536fa15371a2ecaea15372922ab49838aca0439ba043909f8e868c4c248c2ac526a98587ae2d9168978c4c1e9eaab19de7337cd2a79b095495025f9c5bb49b09309aefd69960fc9837bb9837b79837bd93be3792283e97b2b292284193be3a92282d960f3095024c93be3b92285194a63393be3892284f8c29a926a8ef26a8ec352c3c91688490a1eb8f44ee8e40e58c4c1f8e392e8d1dee8c2ab5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0xaf4e32519653b0ca0151965b418c543d2885418c4daf4d3caf4db6af4d9c3d280f593b01ae42234adf723d4ad63d499d3d278455a4c74b4e1c522b184ada573d4adc3d49a33d27533d278d5194c051965251965a26a8ac448cfe352afcad5ef5418c574311523d4ae43d4be33d4b2c4311563d27973d2a403d2890418c4c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x8f43f63d27828f43f53d278b8f440a3d2796593b02c84220c62b25c7127bbdbc0ac62b2472894d710f2b710f6ec322f5c512acc4878ec295aac29595c295d2c33ad83d2751c29483ad5acf3d2884c15acf3d280d26a8c0352c2ead58d53d4be23d4b2b3d2a3f3d288ebacc64b9dc74b9dc73b864dfb77259a06cc4b6195fb5401bc0bffdbfc5dab0d3b4b0d3aebe1253bdbbf5bdbc09bc8910bb0f2cbb0f6fbacd91b9dd66b864edb7725ab6198ab5402aaf4d37af4da3b41a1fb3c5c1b21273b18780)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 3, 0, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 3, 0, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0xf92e60a27353394c50a26da3396650f92e30a272405948d0f92e2ca271c05948b0f92e7c9225c05948e05948c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x5967ed092e6d092e5d092e40593a205939d05939c05967dca49560593e55b8c3d5a8715593b045843fd06453b06453c06453a0a270955a4fb5432eb5368a8ca4aabca494eca2708004533ca4aa40a27270a26c90593e7ca271dca26c40593e6cf759e4ed3314c08b30180d2ce9202399256cc99150b190ecdc60008473f0a2702cc9472cc9470cc9473cc946fcc9471cc946ec9250cc925040593f1401ca53f149dca27420593f0cb05bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xe9ab10e9ab20e9ad90e9ad80e9ad2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 6, 3, 0, 4, 3, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xe9abc0a2723059428ca271b0594260596b4c9225b05942c0596e40594270596ea0596b5059347)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0xa27323394b70a26d83396273393c73a1277399275d245e30a49c9cdc6010a4aa80a270436a8a9352af7d1e8080a4aaf0a49520a270f0a27380a26dd339408)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 4, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 6, 3, 0, 4, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x59344059345)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 6, 3, 0, 4, 3, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0xa49430f9317ca49400f93140f92f00f92ed0a49470f931d0f92f80f92f40f92f20f92fbd3be0b4859850f968c0645620f9318ca493f0f93150f92f10f92eecc94630f931e0f92f9401ca00f93090f933a0f940e0f933b0f930c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 3, 0, 4, 3, 1, 0] 9 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xd43bc2)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0653
