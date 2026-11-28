module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2530

private def images : List Nat := [
  0x2019030914bc94f01896409528399591a8b742e0121a55305371016a20d040a4f55a80341a540a4f552e0341a5bb6491ae057d0c0010d3b284c741144284fbd24c200d0010d7a284c74112201d3b2982342a9530558100eb20d220191a2ac233a69230099d9d4508d01214f91814b30901014f919102329722811bd192408ce010d1a28566391222813b31d4408d053051bd10e200d200895819d242996018979205073154230119d95571848010d7928546391023813ab157818481010d81a4e22a9700893b38d04299440a9162ac0349e5838d5610179204a01053b314e81914010d3bd1cc50910010d5b3a0c50912201899bac612a91010d3b31d45091001051a31567191233a6b85aa02312312acf92280232271228d84ae0229e7a285161017920ce0091771a045524d01195819c255a6933aab942e02312302ad3711824522703ac811a0464eab04aec22a82441e734a8a2004e8590d14aef52280341a59d52023af138d6d3398810096acd515091165a80349e535e04009155b64f04a0e3090aa5da515ea4019d06ae6905aa8119cc8cd651ae154ddc56c8c0332c2011554ce2f332c2011534c68f8a85361016a20ce12ac6011947c66905a2c22a68a3ce3356c20114c4ce2f34ec20114c4c68f152c60118a7c66934a84009105b6cf359881008eacd5190089bc1c6129956285371016a20d0b285161014920ce03aaa2326685d2303a76511868552380089ad9c6129931214e30092a59911410c30096ac94f1514e300889599133a0a20056ac90d1220c200d495dcb3410c20056ac94f14115718179288c3424a2004ebd10d35a0a2004eac90d3490c20050bd14f14a0c200c8a5dcb740d5610179204a8a85661014920ce0285161014920ce0522455a686bce3b8089ac1c61299301853b308e821541215781812a308e1491771810a288c71009ada0c508d200089ac1c6129933004dbc24e22914011578184e65112aa660232cb19e2f100cda224a23a17610099d9d4508d010091a215233996142e4019d26aea903ae811a0c9d5651de154adc56c8c0336e01228b2be33336a01224b2bef19a8557100cb20d0052e61224a8bda5046a233aec4cd65728558100cb20d205a6a2322675523136e0342af2ad3304d2465a3558cef05e24552686bce312ea033acd2a671136a0342cf2ae699a8567100ca20d0028537100ca20d0008d1a2892439961008fbc910331540309371856a2910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 5 29 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x2ba800588000783)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (35, 0x656b48c1888184e6b2ed9545b00f4aa66394402b26a28a4a723085f5c0e5f911cbf24397f908dcaf10c2101f757c39556c72aae0d30bf193e9e2d851450ba5895beb12877a213f1022f8e845f1e08bf341f42e4307ee0552d308a99a0c104410939011b2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x7a4b9cf11ccde239a3baf18193e94e4d9b885f629fdcec1cbf2a7f797c72fcb1fddde1cbfceeae9d5d5d5739301f218436e099dc7dd611fdcd41caabc7f791c72aafb7acc61a6348327d3064fa5b6b9f66a5cb2d382ac5b0a33354f966a9fac478e588f223246c16267868fa6e18242023e9b95fb904bb3cb575960ad8ac947d37cb2a6015d3322ba0bf545132a7a4651f289288da04f605e9a82e92f678a4306f47d376893ee44a1e5a24fbb449f74893ef112829a250540c202e891a1912343a1036c12b7f2256fe04a1e60943ca109f8c213f14feec0045f243fbafe117c94fee89045f9d41a196834330308218610140aa5b4154b60feeb00454e536b9147b2c38eed629c8f8736b91a60f57cd4232830412),
      (19, 0x114b9499aa7e3246c089b2551365489a6cd92afbb872ca9087be60a4c59351478128d64a7245f1ab53c504878a092f142cdfdd153e2b33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (33, 0x36b9f4997db34aeb568ad0db354f547d374cd53da8080c4f46a747d37ecd53e27a35327b02a2ed9708fa6f2725b6954c9f2ed966553298bb65acdca569985672ef7ad9aa6c4ac7aa933e0f22e8b91f4dec7b6af66a9d45532f0aa66146f04c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0xc0a155a19397769f267e144e6da03d173f728cba65196edda7c7b700b39b679745cfebf9c737f3837669cd1dd4bde6da0fc952f55d32771b346e15ce0ae992f8d9a2f0ae6f574cbfc6cd3785743e04a7fc0a081a19387774c0e864e6dda7d79f8a435aeb0eff7b6d6bac7a98a434a6bf65196cca32eb94658f774c065196fdda7d5b700bb6e012e2f245d6bac5a98a4f4a6bc604a1bbf9c757f37a3674645fce0ed9a76b7773f4eecd4976d01d6bac9a985134a6c060472bd0c9dd93181b3f149e67245b8805d94666328cc664c605c680518bc90f0e0146046febf9c257b176eeee7f176cf2b880596e5a9edcb42db96a9b5d987594f82cf49655ce93b1e4135d17aeb29f0d5ccbe2edffb4f900ea22f953e4ac),
      (3, 0x1c2c4cb85898f0b148)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 0, 5, 7, 6, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 5, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 3, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 0, 5, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 3, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 0, 5, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x750bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 0, 5, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 3, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 3, 0, 0, 5, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 3, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2530
