module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0727

private def images : List Nat := [
  0x740804cea66ac74710098cccd58c46012ae62a33488803490a6468f30048a3090929e23009043993aac460126e62a91488c02468c549e9a19d32004d82140408d4941656bcc01228c23e2a98e697468c3008a638804cea682c6030914741a55ccc01228c249ea888c02560e6266b63aa9012035c8c60090e6129154d40231023526e800d27a8482c68c1224d01a0bab89030092a39235b40eaac46815b241994988048bd484b0808ce8253cf012a8e302692318674c8015608530d099002abd0aa89107181251191710099d4cd58c4a450c02466c70912a98047c54c3004a838934b2a254aa60122963a02012b2428ef6c0ceaa0409b08a100cc820947aa420119041a6b7544033a4a2452ca4d8402634129e7009126114f3c6901224e3028a2310254a06051847004a940c8795b500910718125118033a681022c22800229c6149a8809127808a8d1861228f011519b0c244266012af5322a201f49090d38048710069c58a5008c408d3aba120114811a346398022a06151e89190204254229ed9890e200d1a315333aa4009b04281030a756a1e55c04871006acd8a320406ca84545f3342a4009af4284401a8a63a698c848810065d5cc6008a71854922006184fa4d055c40811a5072cada188014d8a43e918008a408d2a31ca1220401ab3732024388034e8c508803410a63e557808c9205559a0620051a311253c4e30173a119149840255d05490d65269011c35c0c2300924419572c0022a081498670880356086494f008cc9289472202200d1929d4624460123472a4c4a80464902ab8d011804aca0c4b96a1224e202ad340cc7544024e2a41994888047c94833a932004d82142442a4019737304aa44c02266c709d4990064c58a0526b119c56c102442a6011f2530d0754801364850a08910065d5cc322152004f9298011a0c22aaf4494023a48155a680a12a90065a5cc008ce928956a2060095483a6923004549c6155a880004641029acce121d3300958298d8204fac80451e2a201f59090d3c80464102aacce5091261015819ce8204dac80451c04549861560870048828809b8cc8caaf011476a042200d5929914bde2449440560663c0454902a30d0310029b988a2a22200d2429d16504401aae4324a81880155cc4455364a91011477a04071851655055ce4244184055667190203a1222a8d5008c9205471a121220a202ae3324022a08151867540454102930ce,
  0x2802310234d6e84c04538c2a3510a890e200d38b14620053629147c40e30973aa20d298801458a44a8fa3269011c35c0c201992512914bc46012b07326959802551847c5333004a730948a666009546124f4c62c20133a99cb1d1840263333963a008a61852821c3a45899b88032e20229861524871993888047d148332b3100917a90e342a4009b2428403390a24e2ca40cdaa0409b88a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29080 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 5, 4, 2, 0, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29081 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 5, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29082 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 4, 2, 0, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29083 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29084 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 2, 0, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29085 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 6, 4, 2, 0, 0, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x4126c089a11038f62c062472031114038e7d810473c1846e20742340186f1828608c0e388e0826f201891d00c44540e3ab8030fc30187bb01043c0081e2a040ee90207b78103ea008244404120401892b80c49540624ac010f81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29086 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 6, 4, 2, 0, 0, 5, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x5cb604287450120a80)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29087 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x1a14c70d0ae781cdbd03229081913ef038c8986455ec3428be19152f0f14ef8644dcc0e31ae1914860c89f886455f4322b521a13e60d0a930685530342b481a15700d0a3d86456a0322a9e1a15b00d0a5606856580e315a1c1f840c8a5e06452e43229761915b60d0aa48685684322b841915c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29088 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x50287527943713164bc4cc4aa4b598624090f8a45cdc8e3512292635148b9881038f070c3ea29263614931c09989704c867a450fb01321948a498dc8680744040cc1fc3b20f5746044165a3b69951c215a8990c6c400122370cad1aab4e8c835046204a431010c0207418907c98483e4a2f0a7b1611758ac818c522e60261ca60207428907c84441662200094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29089 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29090 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29091 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (55, 0x1d89d00e86d80310e0038e7a8104754146a9807422f0186e402860940e38800743c201887081c755c0821e8030f0c0209038990ed04c3a900410f30209128104818b2c5662662a61321d889875084c876e261d4b0208ea01044c04cc52e26439f130e9701044bc0ec4da26628f03a1ac01c7314ae8296546bc103a109948d11c586946261d2002087901048900623f00311f701883d00c41d80620f003107701883c8103ebc021e72010ebf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29092 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] 4 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x3b0e101d09e4d07d0c0761be33b8e919501840ec3580761a632b01501d09700e849e030dc6038e3281c715cc600dc600f442f858117165000ec2ba5b0cc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29093 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x736ef0c89ef81c64383428c6191520039b5d0644d6c0e31a41a14ae0d0acb81c62a43840942636dc130c7a0684fec4c6da82618ea0d0a3081cdaa40e317a2c34a5130c770684f9c3428f81a14ad0c8a52864507832283219141d0d0ab88645630342a6c1a1527038c4781c62080e6d20073688)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29094 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29095 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 2, 0, 0, 5, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x1a14fa3793781bc5e1c342a140718950c89b89b496380820366b19a4050c2d05cc15c2e8188030de0038e358285f80da51206b1a8e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29096 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 6, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29097 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 6, 4, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29098 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 6, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29099 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 6, 4, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29100 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 6, 4, 2, 0, 0, 5, 2, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29101 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 6, 4, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29102 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29103 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 6, 4, 2, 0, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29104 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 4, 2, 0, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29105 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (16, 0x3e0f9e1ec5ae50036627e2c3d3e0fa21ec5ab4f258f60c23693905c90209ae8104c80770b813b85709d069fce41678700b84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29106 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x86252f43129b25c6c912a16567e29db3f1cfda14f6092482e2720b8d47053da40dc0cee16fe770ade3a0d3b1dc2a18e4166e8e0a5f469d14214f60d1495a0880be543129f214f6050473b8770b8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29107 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29108 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x6b38bd32caacc98b3b6c482ce6cbe7092d660989057cb83fc364972d140a199ace398c92e55262d52355f88c96b2c448121d698ec734c76448e3514d02f636817b42e8da555a7844cf818667c0c4335579196555ac92e595c1bfcb1ce48d8905a2c482d06241692e8da7d5a783ec482cf6241603120b05746d3cad3c2162415fae10f39707f82c363e4569ef5aae1d75707f88450f1860884dafe11c17abb6abd5e125d1b532b4f7d9570e74ad3c2058c0b32e0ff09707f80ad399a5b077b2d5669564b152b1815957b2dfab4f7d5570d4ca86fb25381d5a900e3d44052c2c1f97160fcca8456593e2cea241f2c120f950907cac483e5a2f0a5f4e855c8b08bd85640d62b20b91590588b08bec5845ea9b20784d9040a6c83193641842c22f04d904026c83145845ee980042),
      (2, 0x196556a502868)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29109 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29110 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0xef2a95768c389f8b0a1da6af4ed18504918caab4d5d8fc5856743a0639058a9f8aff9965564b83a0c4b8d4e9c82c51d662727e2bf77342f71f8afed7087a4b83fc7749b582b4e865c85bfcdd33543f160739a1b41707f8cad3a187195619f8b015570d58e43cd0591cab38cab29246310e13e876fbe6eb74cd48fc581e2c34ab6595548b0d2b1b63518770ac2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29111 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0xfb167e7c0924ad82c25ee503292318d4918c13d565dde62458f10b78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29112 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x893300449952224ca870543448024b24496aba24b559004963882cd2c41669220b3471059a61594a626ca5913652c67e20ad3f10549f882acfc415e7e20b0870fba1f88828fc41267e23ab860c7b9f88820fc41227e220b3f104a1f88eb2143f02cb2a1584143f311a4859654284c59d96234f6311a7ac96b302c469d78024b634c763e0c5faaad247e62349132ca8498e473ec469ef6234f72b491ed88d3dac469d956923eb11a7620a868b00496b812c38ab492e1fcf4f7004968228789bf9e9f57abb66ad24bc7f3d3e2b491f188d1bb0049678024b52b48ef96c1338fc68c4592becbf1a30d5a4976fe7a7e7e346129c08314403c4a11597120f9a8907ccc483e68241f3617852e0b08cac5643ce2c233016119526c87d13643fa2c23254d90fe0b08cb16c1256a201b5),
      (32, 0x3f110db2ca84d5a47691954f93f110bb99b638fc44330543468024b33a463115a47651755083f1110b99c0a60092caad23b18aaa249f88879cce3bd054343591bce4555130a4686e7e2222161a3532ca83d5a4767062fd3892f64b2ca84224cc09126603)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29113 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29114 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (40, 0x469687a14ba48fc53a87e39f6429edaa4905a4e416248e0a5c429748214f6cd047cf9053215469687214ba44fc5387054cc63f1cf61f8a6fe0a85647e39e9429eda38cd4692482c51f71d43f14e232ca5d4586962741a67390588c6d0ac2383ed4770ac0429744a14ba210a7b4a853da48db0f8a4905b12482caf72579)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29115 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29116 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29117 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x234e8c90a7b30924c184405edcace8510a7b33282c4d9305b5a1894690a7b2f254063358ccc1ac6684d6334a880bdd910d241ac6a124251fc6b1a8f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29118 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 2, 0, 0, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29119 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0727
