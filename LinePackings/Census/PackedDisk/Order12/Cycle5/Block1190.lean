module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1190

private def images : List Nat := [
  0x8cd840592233aab95a88129e601191b5144049e61220d95e08155a0339657d24812ac60119189193b0155718488cd840552233aeb65944052261224f5518405a2233a6995144059e2332294c58405a6233aab4d18405a2233a6b4d9840522612a4f4cd8405a2612a8f61156a01d2408d030804522167d24d008d26a2cb2be917d14405a22332698d944051e61224d7d14404ae61220d92040251ec55a27891569b009ab8c29d6ce34160121a5b11519b009ab8c24d9c405662341ab4cdc405ea2341ab4d18404ae6129f18d98405662339697de48155a03416530804522147c9b7452cf6c8455c0c08d14404ae6121af9d2ce33222011496514404ac61220fa11568b0099b8c26514404ae61220f34902052ec22a2fb9151a0192408ce159c60526a23229b915490190408ce130803522b75a69a1151b0192408ce15984056703396989154bb0099b8c23410204aec229f5130803566b75d313284025a8964e2fa004ab10c99b1d03100242997a3e33138c0256f164d2b4514205a2e232671100673155b4d313204025256545ed138803566d85d699808ea984dbc10a3204024a16551ed31002531d1b4d35048c2436f17957511006731559a6363de34549e0121a57c6f454ce023123048d0bb683595e83c676551e0121a530804629138d9f430804522517d1b71180463a134d57730804522177c9b50204684a856ddea11006731499da341cd3565a20229e7118047410baddb230048911d1a29961180463a09add72308045220fa49b700910a9893b398a01a15b888f9214c100d0b11499b994a2ad16090e200d21008cb190baba1201151a0192408ce0008ca08cf929101180463913b55703de6c55220121e57008cb08d1a291249193b01d4508d00308e4cecb19e343ceac55a20121e599151b0194408ce0388c4d6071aef27d942056702312730048b11d19a99561153b01d4408d0018486ca0f2aef530048a11d78a9937008ca08d792910a594204e2e23127b1151a0192408cea22cf50a4c200d001848941c55deac30048a11d1b299330048911d7a2991100ceb1111a315280048910d7a298ea80ce99051b3148b008e9984dac10a140c024ee972ead9808cb08cfa29103284025249646ef320402525153eed138c025613626eb138c024ef1626ab138c024e16626ab138c0246b66266b1100673157aa67189196981557184890048a10d1b298e3204024a1453eed0288c8da833be4889156a0192408ce6288015a32451e730804522517da8d1180463a134d6eb1180463af14ceab310024298f952d1038c245a855c64c138c025a096526bb115490190408ce95102059ec22a27,
  0xb4544051e61224d40804552477d9b001194b88d17a912a308015e28549e7a308015e6853e2723233a81577184801194b88cf92910ade0814da0339658a58405a6233aab9a58405a2612a8f9c5840592233aab9c5840552233aebbbd4404aa61220dbc544051e61224dbd144049e61220dbc944051e23322923233b01557184822a9790190408ce9204025dec55227bbd440522233269019d5b90538b1489a5c405ea2341abbbe48155a03416522ad19b009ab8c2bc54404aa6121af00910b10d59298e89e76551e0121a58bef454ce02312301193b88cfa291040804552477ddb01008aa20cdbca0e22ad1a0192408ce20048a29878da6e99eac55a20121e5bbd42056702312723133b01d4508d001195b88d17a912019d599051b314800954b90c99b1d0bd14204e2e23127bb5020522e22a6722a37a0192408cea288015df0449a7a288015e32435e7bc902051ec22a2700912b90d1a298e04d2c25e22551e7a8048810d79298e159c405668341abb808ca08cf929101100683997aad3349196a01d2508d00308eaa67758cf13100242994b3e333100242992a59f130804629159da2f5d6f033a62011891180474249add6d048c243614795770388c9a6b138d775dab033a620118989193a8157718487308015a68552273100242992a3ed10308e4da833c64a11804742495d6ed3080462911b524f9229650a0c200ce308045220fb524d1180463a099daab]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 6, 9, 8, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 9, 8, 6, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (85, 0xdce481995b2184aa70dce4b132dc7132dc80dce450dce4417e84b16e6a80c9d430dce920dce910dce890dce690dce68132dca1563711466c2132dcc12b4e311a3e111a3e412b4e411a3e611a3e910a35d0f9f500f9f530e2bc40e2bf108b5ee08b5f008b5ef08b5f108b5dd08b5de001ce2001ce1001ce8001ce70dcbd00dcbcc0dcbfb0dcbe60c9d3e0b13a108b60d08b60f0917e60a261e0917de08b60e08b5ec08b6100732f206abe706abe905a0590115ed01166e049619049661011660011613031e6501165d01161e011601029f95001cbd011632001cba001cb8001cb9001cbc001cc1001cc0001cc901161f001cce001cc6001ccd001cc8001cd1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2c6e1f243edc41d5fb281e000a2921281df7243ed627eb50406ce83f2b163eab443eab463d1fb81f1bd93caecd1f1bd13b31b31f1c0121632d3a9b733a9b7238a2ec1f1bf61eb7b321632b39e8133625dc37afcb37afcc38a2ee1f1be237a9931eb7ad37a9953625de3620431a2d261a0ef935148434ccc51eb9b61eb9b51eb8ec3354e832eefe3001572f04cb31a74d1eb9b41a273c1eb9b330014f2f04892e9ebb1a0e130e35ff0e36072de0de2de0dd2b65412c6e212b652b2a6ac72063f42063f52063f62063f7243ede29e192281e020a2623281df8243ed727eb532671fd25c2b8243ed32342d122c1dd1ca4301f1bf81eb7b52163302063f31cbb8d1d2c1e1d2c211ca4321f1be31eb7b01eb7b11d3cad1cbb8e1cc1f41b9f761a0e14),
      (39, 0x2b65902167ec2b65d32b65981567f22c73982b65ce2b65952b658d1563342c716147ebad4656c74656d54656c94656d64525e54525e844d26f44d26e2b654e2c73972b65492b65402c715e2c6e1d2a56582a56592a56ad2a56ae43546b435ec72b65302167eb42dc6442dc622b65332b652d2c715f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x91d3b091d19522a9e091d2a091d01522aa0091d442b6485516a2d2b6482516a5e184b142b645715691f50e3d12b645415640d0c9d334fadc64fadec091cf44eb431091ce34eb432091cc24c1fa22b647f4d6582091cc44c247f08b5e208b5e3001cfb001cfa091a2f08b5ea184bfb2b63cc2b63d02b63c90c9d2d4b1be3091d3d091d3e091d1b091d1c4a672f49e921091d2c091d2d091d03091d04156414156413091d45091d4648161f481620)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x91d3f091d1d5b22a0091d2e091d055b22b2091d475a1b8c59a6c75a1b7f59a7215815b0581569571ea858159d581525571eac561dfd55276d561de655276e091d3a549aff531edc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x19959f6a9bda5c9f6f689cd969202a689e5065e6d6689cd863ad18689e4f60a57a281de7216329281dfe676747611179281de9243ee82163266667e73f3540243edb6667a2281dff65e691281de664276e281dfd64276d6221ea281de863ad1c63ad1a63ad1b6224b73eab423eab431f1c0060a29a1f1bdc60a29961115d1f1bf560a29860a29560a29760a29660a29460a2931f1bff5f9eb35e9f7f5d96155c9f6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x638eec638eed638ee7638eef638eea1ca42e1f1bfa7b25b37b26007b25fe7b25fd7b25b17b25fa0e2bc10e2bee770da7770da67445987445977ace5773e2c67ace56794f5f6e08216e08206c927e6c927d6d9a316d9a3078bb956d97c1770dfd7606497124340917c8713b9274453975458a0737af713b8b75456c0917e874452d7124320917c20917e0713b87713b8e73e2b272e4800737b10732c67124390917c1713b9570284706abc106abc305a0526e08106e08156e080c6e08146e080b6e080f6e08076e08066fc3206b1d296b1d276b1d2e6b1d2c6b1d316b1d3f6b1d3d6e0b1e6e0b1d6c94dc6c94d56c94dd6c94d46c94db6c94da6c94d16c94d06d9cc90116216d9cc76d9cc86d9cc56d9cc66d9cc36c95e36c95e26b1d476b1d45),
      (47, 0x78bb8778bb86770dd8770dd7091cc74c247c7f4e57794f606e08286e08276d97e06d97df760606760605091a31794f5e6e081a6e081978bb8e6d97c2770e1476064a091cc87d96217e299d7d96207c8e027c8e0167536d67536e638eee638ee960bbd060bbcf25b4d0281dea243ee96752b866533e25bee2243ee066531b281e04675295638ee1638ef1638ef2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4c1fa12b6480936b9f091cc54c247e9262c62c6e799262b2916e02091a302c6e880c9d2c90b7b10c9d45091cc68fa99d2b65442167ea89d26a89d269243edd406d2e281e018567521f1c0221632e1f1bdd89e7323622751f1bf71eb7c121632c8de70636256737ab9737ab982b65452167ed89d36589d364243edf8e7403281e0385673f1ca42f1f1bf91eb7c42163318de8181cbb8c1eb7c38cc2458b432045205245205b0e2bc30e2bf088cf5121684888cf6087ee7988cf5f8aeaf888cf5089d35d88cf5e87ee880c9d3d86a847713b8a84ea510917e785673e0917df713b8627ee0284eb9f0732e006abee06abf005a05b812fd101163382a99f2163658367d181299c80a15380a15582afd201162080a47c82a99d80a47e81299d809fa1),
      (4, 0xc9d3190b2c690b2e0091cc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 5 18 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xc9d2e78a43219959d5c9f760c9d47091cc97e2fd20c9d3f78a4391995b05c9f79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 9, 8, 6, 2, 0, 2, 0, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x5a1b8b97cc265a1b7d94632a969227561dfe956747561de7946329)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 9, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 9, 9, 8, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0xabd839abd838a2655da17207aa546caa5ec89892c7a04b11a2658aa969089898b29fe400a26589a96400a04b0fa26565a969059fe379a26562a963ff9898609895e7a61d3ca61d1aa82dc4a71948a61d2ba61d02a59d2ba4e1fea4e1fda2655ea371fca2655ba16f48a04bf99e63ee9e63ef9fe3789e63f09e63f198985f9d3f679d3f669d3f6c9d3f6b9abf629abf639918bd9918bc9918c39918c29c188b9b98c79c18829b98c89c18789b98a99919329919309919399919379ab5139ab5159ab5149ab5169ab5099ab50a99186699186a99186999186c991871991870989863)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 8, 9, 9, 8, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc2e3239c1879c2e3619c1b8ac2e2bd9c1b7cc2e328c0cf56c1ed65c0cf6dc1ee1bc0cf59c1eeb7a04bcfc0cf57bf6843c0cf70c0cf6ebf6361989864b1517db0531cb0531daf8ef3af8ef0af8eebadbabaadbabcadbabbbe8d89bd457ebd457da26479bce478bb4e67ba4f6db20864b20863b991cfb991ceb89884b898839c188dbd45779c1884bce47c9c187aba4f6eb20873b20872b99369b993689c1b7eb89b7cbb4e90b20ac79c187bba4f70b20accb20acbbd458ebd4576bd4575b5ce90b5ce67bce476bb4bd4b5ce51ba4f59b207a3b207a1b207a0b991c5b991c9b991c8b8987bb8987ab89879b791ddb605abb5cbd4b20aaeb411ddb31864b20ab8b20ab7b15128ae9d9bb067a3afad1dae9c78afad19ada112ae9dacada113ac91af),
      (23, 0xa2655fa173cca04b10a26566a96906a26560a173cda04bfaa26567a96907a2647bc1f092a26478c1f15aa26476c36e1ba2647dbf67e9a2647cbf63239c188cc2e2bb9c1883)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 8, 9, 9, 8, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 9, 9, 8, 6, 2, 0, 2, 0, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 9, 9, 8, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 9, 8, 6, 2, 0, 2, 0, 1] 9 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xc2e329c59de7c439b49b993c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 6, 2, 0, 2, 0, 1] 10 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 2, 0, 2, 0, 1] 10 142 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 1] 9 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1190
