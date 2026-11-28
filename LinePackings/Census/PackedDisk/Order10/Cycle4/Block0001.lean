module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0001

private def images : List Nat := [
  0x308e34172408d2730044c54260086741634cc4032912795b0610137246b819c4032091ae46610127246b818d2638025452414948019b1711c021a5058d2c141c801193598402215279e2c038cc0113150a00219d258d2c039860095149000219d058d2c1410e01973610c2041cb2a66c0184e23131928081408a3be6c1100a43ced9c0402215069df200086639634c5c02199058d3322a40639233c4025188e9a62c0104664d317a8041214f3c66c50910011d369800228486c5c67008c3417240a0a2024c48cef4b5639c08033c04309928a56e20150119d36a00f48e2c200cb025638b880335922020e48cea7c9a78a480129f148e6c200cb730d001133508805098e9a4f1001237b08032c4801a4d2be2a010465452f6c902838065cd8453080939233c53158e6e200cd100ce221b38a93358e2e200cd7cda78a48012802438065c58403da78a480128045098e9a4f11008a341b34b840220ce5ce2c00046231317a9502024c48cef8b5e79a480128001208a3be2c50048230f19b98a2024e48cf102880831233bc04309cc8a5738bd239b08032c80730c2449707c5a79a4801280069de92004a0104a339336c0002014c48cef2300a944e34b80221a135b5e820150121b371880638d05c90212a48019b1710045304684de83326e00951490046184893e2a6100e9a4678a8937018a89c6971a0c011335080242804745a60100e624678aa00238d25b502619d301131509c40418919e6a031c022a271a440321527c58410088849ab71840222136adc61220e01973610cc201d058d33041c43090d5c806730044c54203142242693b8405188e9a62c0104e64d278a8c08088c9a56e10106232717a880608d09ad2e2020a119d36a142620067ce042014c11a137a004131d34ae06201861224f8a804609c682d3330090121af9a9c66400254d24100ca232299b8047098a89d3310088341ab9b8403208a7c66c0090433a6b6c0045018e48cf1000c2232295b806638025452400948019b1710005088e8a4ec231c09aa271a54244804745a623a0062a671a4803304a8be485090c0121379880628487ce0601a0412a6f6a08c5024e48cf1409d00119359802510d09b5e8,
  0x620a086ae6e201823220b9b8023114c8be4801882721ab8c8022190e5b6701008a321ed9c0c01408e5a66c008c4429ed9c002410cc8ae6e0100a644e34b8003088a7a62c00082321ab8b80e3018448d70300447326b820061308a7ce080100a121b17180a2304684de811808549f1610061308a8be4811810449af5114020a4879e2c008c462a299b944048487b6060100a121ed81840322126956e010465322f92000010486adc6018827220b9b0c07088a8a66c101062322f928041315289de81200a849e569804129928a5c601142619c98c8c0238489362a3004e232698a8046094879e32100c822a4f8b040220ce9ae2c000c4129ed8204850206695f212980419e58c806111cc9ae08019c412a2d92080509867263220182521e78c8023118a7a6320104a332299b800008065a584010466452f928041214f3c64c01142441a77c8c0111914ae6e100c4441ab9b9402091069df201882441ab9b804309527a62c0088674d6d82004508ce9a62c008c4549ed82000208ce5a62c000076a8402240000d2b3008c0000201189598c013a13595a800082441a77a802311527a62c2014233a698b040221865c5f222a00931233bc80128cc4c66e01186741634cd8404d513bd0201182549e74c480130ce4ae7030808834ab9b84603a0b2b6480184e64d31512045024c48cef6c5e79a480128ce6400254d2400906232717aa4f69e292004a0118a121f3818487400464d66638d3011315080241944645f24ada39c08033c40312126ad2e10086549f14b040219126be2a13913019716122958e6e200cd300448392b6c8c0111d34adb0008c8229f19b0402198a7c53310086521af8c8c0209d06ad338bda79a480128045020c48cef00808334ab8b840311d06ad3310086549af4c5845024e48cf1100864416d7c80a240486cdc6]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0x52b5b8ccfb7199f7234b31c6659c0ccb3e1f54a640a894746218bea011f54aa3daeb87486f8e1c571b928c295b58692e90cc2e718d49c2f780c635258bdc8009ba660cbcd0595270ae40315c7dc295a3026e9b09ea2512d4a621310c44a5705b47e10980e1f43a43999a06f4340ce53816c94429a1200c3a309ba1a080b682303602e5d20405ce0f91d819820020b3805d98e082cf80d1f700c7ce018f7a046df0063df806b75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g41 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x1283a32460804691d88994e10ad0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x19d67e33acfa627434d50361a42da313a6665bcd0c4e9a189d6433dd446571f0c4e9b189d38313ace627598acb3f15967d2f2dac5991d81f240185b66246066599200a923b1796b70348065dc944b59941664752b2cd8549238031cd94f2ff28a93a5152209c61a130bd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g45 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0xbcb46020fb7041f72736dfcbcb3980c7af018f62736e1010dbb821b783897c26e2518dae9c1b5d37)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0x2a5496520f60a41ef94c4efa882e9460222a41f35441742820644205b69b59e536b3ba7c1664e40d6840b7d36b3c06728a4161e898c5e92f94ca3b1e44a3c909271810816e240292476484840bb11808b21056545ad9c8b5b5d0e9ba2102f043a6d889c6750e9b7a102ed4161ec8171a8fc1d61f1d353dad1a79c2d0eee2f1d3094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0xa56a6199f68332cc17ae330dc9453f0744bb0440661709f83a45040ccb00e9d36b3a2c03a84be522b8c47928f222c03a94be52419ca682d927adb37f5040ca030e85601d0ad00eb59acec080b5c101722c03a3041674a081b4063e62c03a5018f78ae5b28fc1d71f1d363dad1879c2cd58f23aab095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (55, 0x30e79180869b8115040ac8083ee0063d7328c3d371282c930d118089324c3c33ad1c840b5166b3e30010c3485a8b35a3966b47a720734205a6b35a18acb3b2102d759acfeb359ed601cf31d29a4e40d8c374350816d2cd67d59acfcc4c6ccacb3527207461ba18840b6166b43a0b0f34205c2c00440941d12102e04205c88c0455082b222d6cd2b2d34be974908173a2d6d6226536be975d08172a0b0f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x6f0fa4da40adb8291b694816e0a4cda51f5b2448b58bda6b17c6d068eda0d4f356f06696624d068e99cdc33323e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x6f0750da7009f0a583e14aa7bb97af593a1eee5f339b857aca68f370fde2b4b3b92a2763462eb0eb9d63ebb923ee724806e9be25cd9503923ed67370ecc8f99c795138331b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g57 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2004a1bfdd347d3536fc5a51f4f01be9a9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g58 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x9c127f0025227ca1bcf949d821f751952967a29ece853c9c1291375b9608598410fb487ad4d172bfa08597c5cabd9aad93042cba1eb5b410fb234965d0f5b2664669c8eb8882165b21463e1eb654c569d9716630f5aea087d9cb47bb821675043ee254b4ec10b3194286f26b31e0859f410b3887ad6f043ee6087dbc331b34be536b6c9452f94e25f2a09206f3238f120859e410b33908b941cc8d96d927a5f29a4be53e97ca883991aa5f2a182167f043eee3c3d9c7129b8da9aeda2849b4509b68eb78b8a9f192bcdb475b45c5376c918ed9231a085a2c10fbf8ad75f042d0226819c42a1d821693042d121eb5c410fc2821f7d0cc6d12f94eadb2504be53d0ac99210156c1da4582168d042d060614e873238),
      (2, 0x23894d4c569a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0xa512834a251a944a1a6d694a5128b4a250936b4aa712a24dad2c90277520566d3088ea5128f4a2512924c6832b9ca35403436aea88e60511cbea1b56d41422a825f3504be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g61 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x55547fa9e22b51031a9c157d38af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x55f08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2b584756708c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g67 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0xb3345c736deecad1758c9cc36bacb602be0c4eb2d789c82617db4e0afa9c583d73115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x5bc2beb7854b6f0abeda4e44f4542ae63a16a031ad257c5a4b07b0054b53c741b4a3fda4af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2e44e65c4bed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0xbc814d772bd6ee157dd308c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x19e6914665a08ccb46cc17bd9d691f344ca660be4cb26de330bb72a5eee54be3c917bb9168eb1cd23e34bdec593298826570da3861536f0405db83b434105a0e05a4504168d7e68eaf85f1decbe4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x3764efee0097db61edad71836a16e55547cd6b8bbb38f7f6013debc526aaa8fbad717b5614ebe23e1d4370da6c8e34d99be90537d115e6330ba344156e83094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x739a08520f80a41f0b9a4d02907d0c917a1caadab915d6e34bdce314dfc529eb87999f07314df661dbdcbf6f85e9decbe2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1d48f10665998ccb3c1f54a39d6923344dd749aba1a4bae330b94635280bda9fc917ae2b8fb44f50fe34be0e317e5c527030da396153740405e183b438105a2742a1d0416937e68eef85ed5ecbe6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0001
