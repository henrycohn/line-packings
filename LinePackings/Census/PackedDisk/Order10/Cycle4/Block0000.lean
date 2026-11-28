module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x8232a4f4c59035004309527b60801aa8100909b4ef5430e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 2 1 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x449d4203089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (8, 0x3004474d6d8224e788c07224d8a8914a840311d35a62c01aa0208ca93db0409d00104864a2b71a5fb00443220d7c95274002311106ae6e139e20110672e3260bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x1188c8a573740d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (6, 0xce1020b2a66c0a5402184c8a5f2509cf1208053ced9c05fb2882049e74c59bc4c480121369dea97ec0208ca93d31649cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (6, 0xc4009914ae6e93a0271810595b244543100ce449a55c02a1984023a6b4c58274046011d35b60881a82200c883573700d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 4 6 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x823220d7c95035404309914be4a01a824100a79db38030e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x82331527a630350043090a93db001aa81008a84da77c30e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (8, 0x1008642a4f6c04e81002329106be5274002311cc8a57381aa01188874d6d849cf10088332515ba5fb00c2239106ae6273cc203904545b20a5422010c3397190bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x3088c74d69880d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (2, 0x1da92004ae11c000069610065b08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (12, 0x8865220d7ca4e40082519914cdd2be004128cc8a66e960e01188e441ab989cc00904819cb6ce5f6900e6184892e075948c5024e48cf136f603088874d6d85a2e01046532297c8d17118e04d5138d3759404128cc8a66e857c0008866452b77115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (9, 0xf4c47361006587c31180c222137aa04a8806231d35a620349402099279d31b580220146441b371ac8008c4732295ce122080643a0d2ae6142c02311927a571811622010674d7160234)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackHints 4 14 65 [
      (5, 0x208c8549ed80a8b8bd239b08032c3ea8082321527b6009100048dec200cb613802090664a2b7422d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (13, 0x110ca449f1654a5010cc12a2f920d4d8086609517c906a7c02312089356e187a0120903396d94c3c201cc309125c0eb3118a049c919e26ddc8c5024e48cf136f04029823426f45b84231c09aa271a6e9b81c061a0b2a05cbfc04130ce9ae08b5740008867456d4730e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackHints 4 14 65 [
      (58, 0x1c66400254d24ad704029823426f44fbe2014c11a137a27e10044329127c59a874805304684de896884029823426f44b490104c54a277a05f0080a311d34c58a87c02219109b5ea97e402098a944ef40be60104c54a277a05ee1810111934addaeb402219109b5ea94de02098a944ef40be22020a119d36a24a389005424f2b4c4db04802a12795a626e84029823426f442f00104a64a2971a5eb8082532514b8d2f6804129928a5c697a002094c9452e34bd3231c09aa271a6e990806411527c59bc1004609c682d3354a06011c2449b155a9e3008e1224d8aad1db8cc8004a9a495a348c7026a89c69ba6a6009c464d3151a48011c262a274cf5288806411527c5926e840220ce9ae2c13800010c2441af57472008c44426d5b84d00804419d35c5829e8045018e48cf166660008c46452f533140198e0095149394f004a400cd8b88c9400e0199058d2465fa813a002326b343a5231c09aa271a6e86100c5090f9c0c0b614244804745a6c0e8a121802426f365d72018a121f381817291d00315338d391d54203112895e65a1c40314243e7030b330184483a6b6a31e2100c5090f9c0c2cf0068104a9bda847da813a002326b347d0409d00119359a3e000c223a515b516821027400464d668f8401288684daf46b6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (44, 0x1046532717a0a6ba04a800cd9b884a6df248e2c200cb0f664029823426f44fbb2014c11a137a259f808232a517b5028662f48e6c200cb0f9a402a0233a6d441112014c11a137a2174c5e91cd8401961f3d3158e6e200cd526ef8a47361006587d17cda78a48012ab343e291cd8401961f48066380254524e53207a471610065b17a03da78a48012b9450004508ce8b51c3d0c01208c9c5ea344402284c74d2789e3a7c5239b08032c3e5be291cd8401961f4c02019506bd24e5f807a471610065b17b0004622a2f6a1884a8488008e9b4d81b5f148e6c200cb0f98f934f1490025566a7c5239b08032c3e70082329938bd00de5027400464d668f9498ac73710066a9395080444a2f69914f3e291cd8401961ed1f148e6c200cb0f94f8a47361006587d00104654a2f6a00ccb986800899a845aea2f48e6c200cb0fae4039861224b81d677c5a79a48012ab3980024008c7acdc25404128ce8cda8b40000246f610065b09d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackHints 4 14 65 [
      (35, 0x1a4c7004a8a4959e052520066c5c440d60511823426f442df3004e84d656a2a40380434a0b1a58a70846021527c584c784030984545f24027811810449af51229198027426b2b515204c013a13595a8a906a0105283ce9659fb11808549f16131d208c08224d7a891488c013a13595a8a90822014893db031e4750082941e74b2d0031c6980898a845a1d402099289d2ed6eaa0104c944e97639b03a043090d5c92470046239934ae117284032912795b047cca2024243db031b870100a121ed81991b00805090f6c0cccd5402099289d2ed6d401188c9452b74222100ca449e56c11ee9152031c919e26de5402099289d2ec70b27c5aa100893aec10094623a698b11ee800412a0f3a59cc3840322126956e0a9e01188c9452b74502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackHints 4 14 65 [
      (25, 0xa202024366e301127a6239b08032c3df3d311cd8401961ec0c2021d05cd84292c03098453e70400967a6239b08032c3e080c26114f9c100251e988e6c200cb0f78f4c47361006587ae5100c121f38187d9bd311cd8401961eed44030487ce061f74a2018243e7031b7c7a6239b08032c3dfbd311cd8401961ef5ed91e292004aacd8f4c47361006587b17a6239b08032c3d780805090d8b8cc3cc04028486c5c661ea20188e84d6960199100865426f4b2d043d311cd8401961f09e988e6c200cb0f802010c884daf54222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (13, 0x2020ca2322f91488010cc12a2f920e3e0086609517c90720002312087b57317c20120903396d9cbd4201cc309125c0e9b900a608d09bd16ddc8c5024e48cf137084029823426f45b78231c09aa271a6eb30180711233c54cbfc04130ce4ae70b8ae02280c724678b337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackHints 4 14 65 [
      (34, 0x1869b80254524acd88141c032e6c207af40a0e019736103d8918054a271a5d6df102838065cd840f7a8141c032e6c207bf10106232717a860380443220b6be52b8902838065cd840f9c463813544e34dd64619d301131509751008c138d05a66a92c8e8018a99c69c91c20114643db38239b1008a321ed9c15bab8cc8004a9a4959cc8c7026a89c69bace600a0472d3362bae011c262a274cf52a88064114f8cd9437c40220d06ae6e21d202014c89c697733400046239698b1a1a0080532271a5dccd402311127b57015c4201106835737119910088341ab9b82e9808a031c919e2ccd8003088c8a56ee8a202014c89c69773376004a238e99c3687020e218486ae491d4001288c3a62ee848c0094471d3386d0d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (10, 0x4041944645f2293ac23813544e34dd34010cc12a2f920f018048240ce5b6530d080730c2449703a704628127246789b7f231c09aa271a6e9c008e0315138d3cca0043304a8be48540202280c724678b335)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0000
