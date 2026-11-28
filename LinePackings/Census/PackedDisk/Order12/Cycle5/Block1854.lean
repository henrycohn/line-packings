module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1854

private def images : List Nat := [
  0x1180eaa20b2b6f2b3853a00cb4c58474055b00cb4cd84b4055700cb4cd8470086832c244aab118168110e6d64a0308e32856ac112118109110e6de8a2598a04dd4408d0008ca24a08b31d5848d6708154b08ab2054518128b08e232ce0515381848b090054a867119151016a184c7c910040ce220569b154ba5cb912036d0c05100cb184e8d11271016808cc5d64850082b398692291bb93090d6401a8d01a02259c8a299381a40756c251189100909290675a8d83ac0356445090d100ca4424465a8f100c893a04552ed01182359ca922150100e808cc5d64850082a32c68224f0185022152ab99630812811c85d6cc3004e8224465aab11812411507d2cc859d2310156a04a100c883ac454aad1100891a0a6d2ce010465228e8b2d201048619d49aad0041d2310156a04a00046221509b9940088e33156ac11220154620579b8d0301d0130969215410110328969b99401048519928d2ce0118a159d4920d03008c72856ac112100ce43096ac1523004872892ac196011c615990921541008a430d2ac1d60008c328549b9102398a05616408d2232ca04dd4408d020194518577c9100184a22216ab1d240a54518178b08e50914618179b89050804619109bad4019d4220578b15201a0e220569b15450804b190e8b29201046621509bad4010ce620568d1520104a620d49d9d01014833092ac1d6000ce220548b152010c2641c8a2ad320046621509bad401054538c895991010ce620509d9540104e6510685953041c0356445090d301c225e8892991102062490eb3154612ca04dd4408d00114265e88819d31008a359cc922153005025948939950118255e868224f008c4459cc92a150090435a0aa31d30118a04dd4408d0000c2251c8929917119005955918481224055e8671191018447490ab321510208238d2a2996612ce0515381848010466514883ad3019c415a0ca2912009443490cb3a150118e051538184812808b3886951910004a240c8a31d32014265e88819d32018e1515681912010c2659c892a910088a359cc92215018827598a922155080864086a59d35090065e86811d301850259489399540a4055e86711912018255e868224f011cc140d6a2912300447490ab3215100c4459cc92a15200466514883ad30104c5490675a9130202259c8a2993101443490cb3a151010435a0aa31d3008864494cb3a15000823518a821d32004c5490675a910104a640c8a59d32004a640c8a59d30184c259d492910008864518eb4152100c8259d0929941008834950b39943080e24116a31521180e2519682152100c872892ac1960104c438d492a160104a34112a31d6,
  0x1850711954ceca008c8a11507cacc63ad0310159204a122125008fbd18665a8e310138204a0118a9090fbd206740d5600899d942100c444a8c7aad000906259509b994038d3600898d1420090671192ac2ca2328e059538184812a5041015b38cc732d0310159204a0328e310138204a339958004bbc904359937004bac104341d54004dbc94414115700cb9d984341d24004dbd1443080883acd2ae74359d58004b6c904159d3a00cb4c584341179004d7d14434a174004d7d14415a15700cb4cd8414917800cd5d5c434a144004d7d9449918a059d4408d002052a114f3c6cc1100aa224f3b6f014156410159b8cc638d3b00898d1424080aa1a4f2b6f034116708159b08a1221251817a308e0114c708d3ada08838d79004b6d104b38d58004b6c904920d0a004d7d944440d79004d7d144038d58004b6c904940d74004d7d144040d54004d7c944040d24004d7d14401a0e22056a31522326a059d4408d075990310159204a8399231017a204a03990310159204a0080891a0d2aeae02052a308f3c5561100c549113be9614956410156c0ce14916810155b8cc45a159004d3bd4470082352ca6a21303896328556c112118124314f2c6963004474a0a4b2d5aa1a293ee022a27921a2a3ee022a278008233aca6a255bc9a682ea02392301850728954cd96008c8538928d196019d013096921540094833092ac1d60118e32856ac1127118a05616408d234256708154b08a12914618179b89012254518178b08e9918a055d6408d035a14708134b08a02894918576c10e1100e621533c6d47008235a0a6a25503096708d35d608118109290d2be963080893a0d2aeb6300448224c5bad47100ca9a091aef2008c8259d28a9940090625a4e8b15420046649504ba9700086151907a15210086551907a257100864514e6c257300448510c5ba5704e89711835c0c000082351ca6a213008c8241d49a9960090624a8e8b1562399005955918480090a240d49b1d6040d4708134b08a10086539928a2960118e151568191200906251509b996100c45490e8b297021a293ea022a270008233a0a6a25530044742ca4b293100c445a0c7aa55100c44424c7aa971008642a8e6c2561180e8224b2b6f4100868224c5bad4]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 0, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x41250038635020dfa0118df009251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x806350798df069250051251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x111c8535c5eb0d9209111ca80ab2ad10cb4c34199e334d93334dc30ab2c30acf2f3219893169153069802f99632e13072d934b2c03c72b836b0c036126cd782add6229402526cdb726cd8728c72827999d26cdc4254727244af223bbe92283ca110d0821dfe60df5bd2083361f199716996c1f198f1f199b1ee4ef1dc6bd1c64021b45f61ae2931972451853ea17402e16996f1699751564ee14c60613123812472b111d9e10d3e10fe4030a9db00e98e10d92390c05590b0d580b1da40a8d5e099dbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x3739a33997a3384dc736040637114a360407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x3f46bd3ec727334dc434199d3ec72b2c03ca26cdc326cd9327999e3d3be93c036b3bcdc73a4f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (50, 0x56e91556e40255998955999755999b55998f4032ad54caf253134b5318e1401db03d64034032c3401dbd529c85529d9e529ca8529da45164ef50c5f64e4728494d87494db74f93074f92384e46064de4ee424b4c4c12094c12392283c74b85594c75bd4b836146c0254a5d62494d7848196347e98048196c48197548196f47d3ea46c02e45f2454462934345eb4253e1415fe6400d5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x5a17a359914a59b9a3528d08528d58588407588406570336)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0x69d5d162a937603c257b6b175edb7b69d5d562a938603c297a8db979cfcb788feb5edbf2712a44714be97555d1774d777555d27555d076c4a37555d57555d47555d37555d771293774be9471293869d5d273cd77723e94675457714b327054e46ff8226e5b8c665b7b6deb176cdb8c6b78226ad4e469d5d769d5d369d5d4688d49675eb06643c4675eaf665bf2650feb644fcb63850362cbe962aa445fbc2562cb325dd4576144a36041f85fbc295ddeaf5ec3c45ddeb05c0db95b0d49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x7e13307d1b297e132c7e132d7e132b7d1b277d1b257c1b19)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb1aad7b3e385ac3e14b2f38cac3e16b1bc35b1c1fd8edd3db076caaf76ccae70fcadf7108859ddac4f23ac4f279beced885afaabbdb273cd1aaacaf1a963b39aeb1da8e8a1a8e396a75614a75608a4c026a6581ca5f1bfa4c02fa34853a11263a25355a11264a06fe99ec97f9ddb1e9f6dd69ec9829ddb209c3c3e9bf3cc9ae55f99ace7998ea89814776acd2b8edd6073cd8873cdb88854e59775d72c03879684bc95e7bb8ae4dc94a75493e9398427171564e792856091047b90b99790913c8f179a6acd2c8edd7f73cd8973cdb9885f258df6f12c03858c03e98bf3898ae4e3893dbc886f5b8337251564e987056e86053e6acd29424b4b859f89840e058331448310885dd3d65dd3d582a972818fdd818fe258840f588468808d4d7f8dbd),
      (16, 0xb99c5db99c5eb8371ab83741b7637fb462f4b61abfb61ac0b1aad3b5f5e5b2f379b462f3b2f3adb1bc31ac32a1ac32a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x8edd3ccd75bccc75f7ae70fbcc75f98859dcac4e03ac4e069beca8885af9abbdb173cd1caacaf3a963b7c4f66da8e887a8e38373cd08cb6cb4a8d390ca539ec9bbe6ca53a0c9bbeb9bf3b4c8c9c0c78d31c78d30c689acc5c707c4cfc6c4c97e73cdbcc4cfc5c4c97dc3808cc3808bc2ce83c2ce84893dbb886f5a8337221564ebc183aec083bdbe4d28bf4958be4d2e73cd33833141831085bdc5ffbdc5fd82a915bcd3e4bcd3e3bcd50ebb836fbb83db808c61ba026a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 8 190 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0xdd8a75dd8a73dc85f9dc85f7da145fdbcab0da145ed9cbe59c2ae281ae7181ae75d81f91d789b7d789b6d61241d5c5e1d61240d5c5e0d3197ed264e9d4ce85d3197dd264e8d1cf6bd04806cfce0fcfcd89cfcd8bcfafa8cfafa9ce0960)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0xeac727ec4d94eb9789dd8df9dd8df8c8bc03c8bc07c8a7a1e239a1eac72be99998ead040e99975e8c5e3e71915cc4a60cc4a6dcc4a6ecc4a62e65a86e65a82e1cf46c9f6eea8d38fc9bbe7c9bbecc8caebe53a84e5117dbdc601bdc600e43e98bcd3ebbcd3eabcd541bb8370e303ace21146bb8404e1cf45e075bba8d38ddfc606dfc605dfc728de8363)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1854
