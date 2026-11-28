module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0656

private def images : List Nat := [
  0x6d66b342c34b88030048a3090929f76008a7185492216530808d2c233a69819d64081461152a99d64081161152999d640814611506caef122878a8808090e200d3b328a9d9c65d600121a58808a71854921b7322570094f8d18433ad3100898b28a95daf122878a880951af122c78a88095df112a874b08001a4f5090d2c6f412a93300914b2ce41a16508137119433297100917aa488b0809d2c233969b008a71852821b56d1f1122c79a8809b8804d6c2341ab7008a81854921b77c9026d6c034165100ce428959b236122573008f8aa8c12217300957aa4c100ce92896a3131b30804ce86129f14095281814611d60095281914bbcad0008a71852821b5041026ce8033965332971008f92a087c902bd1460119165a71011477d1029a8808de86121af7d1028d9460119313ab3019898d944100cc82094929f7951027d94601191bc9027d14601191009107181251194122150114fbc986331d610091a2a48b51c68c98201149619d6200558224a9008a408d1a32cea89107181251196a99d62004d8224a9008a71857821b5a19d62004d8224a90910200cbabacc6008a7185592216b19d52004d8224a6008a7185792215b4e8c1a620229e70308a9da3479c69b55cc1a66022a27610028d952451e76a0408d2ce22a677008a81856a224da99d72004d8224a756cc1a66022a27999d72004d8228a6891281814511d68808a71856921b58808a71857921b571a172004d9228a7008a81857921b55d6ce1a66023227a2ad1011834cdc6331d310091b2a8855a91011834cdc6532d3011c34d60633a15100899b2ca1224d01a0bad9c4552f1011834cdc64095481813611d6032d3119c55d608332d11008fa2a48142ab019c99d984019d52004d8224a8091271814511967de4a3c68023123122173008f92a8c100cc82097929f59de8c1a620229e7acecc1a620229e704e8c1a620229e750910200d5b3a6ca008e408d3b416d53275011c34de068091471816511935de0e1a6a023267332711008fb2a88121ed01a4bada04619d5200578224a12215200cb9bacc55a33011834d5c601a17509057ca8c12a57300898b28e928408d2ce23127819d6408136115403275119c55de08011523090dbc2ae008d051115b49afbd5cc1a66022a27055cc1a66022a2713ad3200c98b28a9d2cc1a620229e7ad9cc1a66022a278524a3bec0231235008c9205671a159008a82056619d55091261017819d5941026d6c0339655091261016819d4652d1011477c9025091261015819d69008a82054619d65008c9205471a16b89105101371994a89105101671992909105101571996909105101671994,
  0x338408557769533010c2652335a5f712080549f789db55104095df569d311200485ab35b4ef008c4652377a5733004475a714adb51180e44aeb2b634100c475a756ad310104654af14bdb501048652ef3c57300886442b35b5f7008c4442b77b5731008833a756ae3700000595a77a0400104654af56bd31010c254af14bdb54080485ab35b4ef122b071812511961221651014719921221651013719940115282054619d60115482056619d312212718145119601156408d19b2ae01154408d78b26eb41026ce80339650115271857821b5121d6200d1a324a121d3200d1b328a01196408cb9bab033ad52004d8224a01154408d1b326e9da8c1a620229e733ab72004d8224a920407de8c22a27b09107181251194b99d5200536a20ab19d5200536a20ab090e200d1a324a8008a408d79328e138c05d6c823233038c29d2c4441ab130c09da88229f171a17200556a24a628808da861224f30048b3092a29f16008a7185492217710029d9885522701a1650913ab4af75a69011878d142100ce42893b323465a69011c35d606aac69859d36100601a4f509058d2cc12a91300899b2ce4095681813611d503aab11a056de48ada065cdc2011894095481816611d38b0804cec233aaba28807de461220db88047c90c55227b28807d2461220d50910200d7aba6c9a8808da86121af33277100917aa884b880acec2341ab75533011878d94233ab3100898b2ca8b0809de8233969b89127181451191332371008fa2a4814175019c99d984009127181451191]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 6, 3, 0, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (59, 0x10a5301084c0007e5010a4701084b0007e8010a51010a450cacee0b89570c8eb6010a4b062c72060e460a30760b8aa00a2de1010a4d010a490a30750a2ddf04ace405891d048ea304ace305891b048ea201084d0007e907225d058913048ea0010a4e000b0d062c66060e3c0993dd080e30072253060e440589c90589c70589c604ad1404acf805891c048ee40589c4048ebb01084e0108490007ea0007e60306b9020687010a4f010a43000b0e000b0c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 3, 0, 4, 3, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x3078705876a010a5b04ad110588b3048edf01084f0007e40306ba02068603078605876b010a590587460206c7020741000b0b030784058768010a5c0f93920b89230c8ea6010a560f9393060e470e9bad0b89dc0a2de2010a57010a55010b280d1ed5058ad70588af048e92010a58)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 8, 6, 3, 0, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x100636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 8, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 8, 6, 3, 0, 4, 3, 1, 0] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 8, 6, 3, 0, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 8, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 6, 3, 0, 4, 3, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 6, 3, 0, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (89, 0x1c9fe93d97973da0f73841b03cc1ab3b1f2b3a1f3030caf033dad9162e8d30a7a737bd45382242399c9b30a6f638224337bd7436a977351a172aa4db2fe90b1c94bc2a9fc434ca4f2aa4d533da853265102aa4d72fe90d162ea416288b2a9fc31c94c42d126a3153a71c94b61b462430c9c519d3f518c5b92fe8591628872e88f72885fb2d12702c0de22b81042947422aa4d82947431628892886f22706892693712693702597232597252597242480e4231fb722c1de1ad1a921e082162e931ab78f1fc16020a3ca1ab6eb20a3f01fc183162ec61e12b61d61121c94071b46231ad16c19d3f318c5b81762b9162891158b8c1406e6138be90e9b910e9b92129e02129e03129e04118158)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x4794834614833d97a02594fd399c9d26936f4614172597224593764490470e9b90129e00129e01439b8d42b5d2413f54162f2b0e9b8f129dff402f883f94c03f94bf3e9ba0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x4c947e4c947c4c947a4e85f84d9ec92a9f134c94792a9f234c947d4b1ed44a9409490df4481409)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x71b88f73640f6d67c6162e8c1628766eca856d674f16287572af6871b3cb70e80e6fe0ef6ed0416d673d1626084f947d6c13dd6b2c664f9414669aca669acb669acd669ace669acc67225167224f6722506722526722536a1ed36a1ed26a1ed45a2b8967225569c301162ebf686fa367225460e6a3162302669aaf669aae669ab0669aad654f4f2aa50f60e84616260209967b09967809967a099679648c0363868a56068c56068d62465261e8662aa51360e7385f52910996a30993330996a10996a20993325e01765d80d14f948e5c12045b22394f942c5a1ca75a1c845834a559b4a05834a6162886570a715523935523925523945523912886ec56068e5523a854223c5523a75523a954223d53817552874a51141e509e7c509e7d4f941d),
      (15, 0x6741b209967c3cc1ad761fc0751f43751f3f751f3c751f40751f41751f3d4f948d6c190374e4d24f94285a1c88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x7d147a7d147c7a1f13791ec97d147e7705f87d1fc50993de7d1fc67705f17e93da7d14127f67420993dc0993d90993da16232e0993db7e93db7d141578a32e78af4f7e99027d148c7d14277c498916232f7b221a7a1f177a1f16791ec8791ec6789c327705f77705f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x448ff455292620a9205529275529258e4c978e4c92162f298d94198b94a68e4cb88d9484402f9a8c1c9f5529288b94b38a1fba22c1db22c1da6b0e49231fb689bfbf8819e68753384f93e78666556d67738564196d67c7162e9116287a6eca84685ab8162878685c77685c76840e306b0e3c6b0e3d20a3d020a3c920a3cf20a3cd6b0e44839f4a685c7920a3ef685c78162ec48212595b24e04f93f158358c5835c75835c85835c95835ca16288f81103f1406e4138be75526255424e320a6225526265424e4808181)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (84, 0x9b14c09b1fde9c97509b14a390e6dd162f4e44909062485a20a9218fe752162f4c9aeec66d66ad162f2a90e7ef99e69120afb639af203cc1ac751f56751f5598638d6d6771162e8b98688f60e68e2aa26398687f2aa26860e6a2162ebe1c94c52d126d3153bd1c94b71b464e98638c94e12593c5fe2fe85a1628852c0f45974e412aa4da90e6e31628882886f356069562465490e6e12aa4e690e6e25f5290538174231fb822c1dd956de26d6774162e92956de18fe69420a3cb96eecd20a3f18fe6a9162ec51e12b71d61161c94081b464b956dde94e12493c5fc92e86e1628909190ce1406e5138be8624f8c90e7f020a6238fe73f5f5295808182)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 5 18 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x1623329ea2047a1f14791eca39aef71623319ea2037a1f18791ecb9d9c9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x4c948c4e85f74d9ec82a9f172a9f274c948ba69ebf7d140e7a1f19791ec74b1ed02a9f46a59ecfa49ed04c940e4e85f94d9ec72a9f19a305a0a285a07705f9a18f33a008ab9f87f04c948d4b1ed3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 6, 3, 0, 4, 3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 6, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 9, 8, 6, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 9, 8, 6, 3, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0xab948aaa8609af1ef4a894c2b39ef7a894c1b39efaa89497b39ef9a894968d95278d959fb28663b185dbaf1ef2b09303ab940daa860baf1ef3ae058fad05c2ab9484aca06bac8d92ab947baa860aa99372a894be0e9b93a894bda7193d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 9, 8, 6, 3, 0, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 6, 3, 0, 4, 3, 1, 0] 9 191 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xb6077cb58712b58684b486b8b486b6b60731b7070fb5871bb5871ab58691b70680b6077db58713b58685b7074bb60b07b608ceb60ae7b6077eb58710b58682b486b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 4, 3, 1, 0] 10 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 3, 1, 0] 9 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xa89495b89e68)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 3, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xbb8634ba0635b98bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xbcf888)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xc49250c38dfac20635c11251c098dfbf9251be1250bd18df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xc58635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xca0dfac91250c818dfc7f5d1c698dfbb9250)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0656
