module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1478

private def images : List Nat := [
  0x11d28184b6d116032b02184bbc90f01a8a112169b1c90522a908056a0ce90906042acb39653004c256ef8cd2b0184e85ead2ad33100ca252f34c5ed90906042ecab96501850955c55dd2c100ca252498d9edb3a6021a145090d4094604aeeac1a50114e656071a6f201153655c71a6f091a02022eca29e53008814a167d1ab4094604a8ebc1a510090349155ddaf7004c256f13cd2b91a020228cb29e512a802225671a0d819c204aeaa21a501a02411d7a299310090322975c9af30088142f47c9ab01182519d792215a1817935e91acb1100c8242f47c9ab00906042ac9b9651008e356f14cd6d0004c24eaf3c52b03093b55c71a5707009035ea89356365a60209558190f8009235ea87b56363aa0209579191133a62042eaa21a5121e032a9681193aac70b49a40190fbac70ac9a40190f03aa231197921510090402a8e9b2275008814aeeac1a7018577566d2ad3150088152f06c9e75522020a567190d5326020a968190f009523408dad9c981a4403aaab312370090356686dd6383aa021a565090daba6021a165090d342a013ad25118950904052ee9b22775a6021a145090d01a4a11214b31c912a860224eb41a550904032d0aba67142a0322566114f008c453ad48b26901146132d0aba69a5e2a908056a0ce00950356cf2b6690008814aae5c1a720151b3e8919db20104e356776ad311aeb0b39260119301151b4d871a6aeb4e2aa08056a0ce011d7ac0c35b648008d7855c55a66cb4d80209558190f58d30bc9a401a8fb009153e8919db2655c0209579191150093646c919df401a13b388b1a594055c231197921510094e24ed13a6ad0009153e8919db201050355cd5dd3358eb0b39260119348eeeab266011512014cb4dc71a6b00104e3566d5dd310104e34d975d5313480813db4bc4ab6588603aa89416301196740c35d648011969b8c35d60865a6aa08057a0d0100d575e092adb2a5980209538190f011d0b184b6c914b0093655c71a5701224032ad57119153274b88057a0d0a9e6cb39220120b059c23119592151b326aa08057a0d001146142cf6caa90184453ab19b13748d70bbaa6011937009565e071a57200944642474baf400093655c71a570531c020a96919115518020a568190f659c02095591911009123408d5ddd57005035ead2ad3301a558388b1a59610094549113bdb71224032a9671191a180813db69c4ab55232b88056a0ce855c021a565090d00912311975c1d585572b98057a04c4081433e375b4b30118251a177a25503a0231197a2153a5a2a908056a0ce0114613ad26c2a9100c884a8b2b5f61009045eaf3b5730004e3566d2ad31,
  0x200d58398b1a676200d574d8b1a636200d3732cb1a6347100baa67768cf13009575e091adb212ac60224eac1a512246042acb396591815b35e91acb112286042ec9b96520056531d13cd352005654d8f3c53533ac2042aa921a5200565326f3c5352004c53ab13cd372004c54eaf3c53701188152f05c9e70114814aeeac1a72005664eaf3c52ba0091bcd871a56e02891b3e8919db23004c24eb67c52b1a570bbaa601193008d245e8b2b5f130088152568bdab100ca25a899c5ed009103388bbd59310092351175b5f18004e256f33a56d10092322975b5f110090356f34adafb3260209558190f7100b826b768cf301a8a130919d9c9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0x2e437e2860c12df2e72cc3152ba3ad2a2ac12926292860c027762926d84a25c9970c61f802c9062470cc238a9b0c615722e6c013d20a13e6c80a715412f31721def220b16020b1611f59541e70e40a71521d73f11d73f01c8e5f1b70d31a564119d5c818f49f17c16f16f4811582d213d20914e0d10c615513e6c70a715307f51b12f3161174830c615a0a6e171038e21038e30e492310409407f5250f55c30e25d40d58650d5edc0c62060b62d00a715109751508f53e07f531065ed9066e4d0591170462c5034cf502a5b901095a000264)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x3e0d1c3d2a693ce0b23b8b7f34f48837ed633a649839d9b3385bb233413537ed64367044351cdd351cdc34f48933666f32521631905630d32e2f014b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x5f909b534c035dee895bf4f94eebb84163274163265e4d9e51cfa250def34eebbb586e11576e15586e10576e144eebba5c56de5c56df5dee8a5c56e05bf4fa4eebb95a3be15961134948f3586e0f47e0df46d367576e134558935690ba4208a341632f4052b855021e549396532a7c52bcd651c66750d4924c69b648634f4c717748680f4f72df4eebb34d47944d47964867f84d47994c739d4b681e494a064abbc90d53b94949c348634e47e0e246d36608f53c4559b9440f0d43daa94208f14162c04052aa3f80dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb634884c35d576e16654fae5960c60b63507de18f08f543065ec45690b8838eec7c048a26d8552471b182ee9550deef50eea181756880f4017ff4e950dee77ef1fe5bf4f65bf4f40f58195960c40b634c7de18e08f547065ec25690b77c048873eaed7bac8a7ab40379342d7820a675490d77b6d273eda47655c67525c074680b6eed172470cb73ed8d26d86164e1f94b681b4b67fc6b6d3373eaf172d76c4b681d71cf34692b9250d4914c69b5706c60692b936f6cc56dab934c6e3d6eecc550d48f64e15e64e16564e16764e1646cc39a6cc39b6dcc6e4c739b6cc0834b681a4b67fb6b6d386acfde0b62df6926a50d54240b62cc68d41767a6ba6668d3654fd30d548064e15c64e16064e161065ecd440f046309d962828b61895260825e),
      (36, 0x8d1bcd8caa8b8be24d8a956382ee9a71b410896d1e82ee9983ad1a8835ea26ec232471b026d86d2471b582ee9c82ee9782ee8871cf5e50def2576e17576e19874302576e1850def050eea25bf57080f4027ff4eb50dee87ef1ff86dc705bf4f785f0f282ee9b82ee965960b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0x51cf9c585ec6585ec55a2613585ec2585ec19aa1fb51cf9b5df54d5dee8f5a26155df5479be7f598a30951cf9aa073ac9f69755a262e9e682a9be82b98aee651cf9918e1fc18e2245a261418e18e18e16a98a30851cf989d75495dee8e9cca755a262d08f5469be82a98aee50114c151c66148634d48680d9524c548634c46e7f49aa1f951c66099e0c899e0c99524c699e0c499e0c598a30597c35197c35496a6a29524f994a62d93c38092aac291ae5191ae3290899b8faa248e8ac68e8ac7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1478
