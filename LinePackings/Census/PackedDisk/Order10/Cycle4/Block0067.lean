module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0067

private def images : List Nat := [
  0x71a00131444cc80908ca721b00104c9992e5c002400ca71190000447292c3c502800ca71192011ca131113cc80609469220e1010461a6e5c004131ca4ccf11020451a4c4b84051a049b92c000c460a2a7a000539a22a0c073200219424480470946921b020186139105cc80131ca4ccf10018021942438005b9a62a0400104672a2c920046285243cf16100a909e88184021a0c9b92a5008234a087b006131c48aa483081043973610023110c92a2e100ca221927c144049827a2060100a609e88184032090549ae0184c911ea82008119c49b22a73266040482ac06131c49aa280184c9122a7a046041c86c9441180e9a1b0510c203a0c5cd2412200239865cc50400ca71192740cc98124508023114e9313051010909e869804508d0721b2009046424a3be706b8cb011237101261970409c0240cc92c69610128996e4080812a00611c60100a809e869800238cc82c690100e6197040840241c89b4ea1008882a6f3b0c0141c89b4aa100c85424f2b58403a665c1020100c8996e40980238d382c6974d8680102510460220a7c9843004e6426b2a04033913834ab11010439b3598062094e9220c2014c909c6820c07090492a2c008866226e828045090c819d23008e60a08928c0139048326a0118232a087c840321c482a4c1008851a0e9b000119047322a40a0a9018471942432407120612200329c4648061114e9b2082018a909e881806711828aa480104c329d28a0041290c8c9c60000240166610803094e821b3200466224e5c0023110c829f202882432067484402986921f08204e98166610402220c928ef0004672a082b40813a20599840308232a087c8c2041049396c008c453a4c4c408111469322e0008a1310f3c40600904829ec008067122c4a8403410e934ab3080e8126c4a80400946821ae018446224a7c004129069322e2014243206749028008e619738324e32c0448c024008e619717181060a482a80603982820aa120107124a3b080608ca821f20104a81a4c4b8067004c5113100082329c86c002021c4828ec128124120c3b9d3830cb011230004451a0c4b800730cb011230104a622513bc0413146939302004a622513bc0001982720aa,
  0x80829829a1e6201ca60a2891804149cc4c4ea201ca90a2869804149904bcea0088e341736a08092a026a1c620150989a871804149ea3c52c2018e9997040804141523bd2c64a202194243804619c28224a8090a9018471940242427a1a6600928996e4080242a00611c6341c022182549c604d701b4a8822467016460804708ca9222c74d66040482b58023a665c102008c472a6c8a0c013a0c5cd24100c8829f2610402410e6cd6602a02401a671142049903bca8201cc9a8f14084882a40611c6011c6809a892a66732204914260812728f12a222549e82b4c03381044cad1ae06722405098401202329e89b00a1120c4b8f3041c251a482b40411a4e5c12c018446412e5c80c880865090e73206901025120a90900699c454240209c66a004129924c4ef0104c548f14b80c899c040944008086c0af3aa4c899c040944732668010251002219904b97200808540ef2b400619c040944120106c8af3a84a041122bcec101067126c8a88070946921b012012540ef2b40412a6e3b13050a48801a67110283a605998430202411ea9b040819c44b24a101068116e9b00412a2c3cd2e40950981a671002311888a9f28090e981666100252200699c40090e8816661006811829a9e80090451a2c9b800309047aa2c008ca221927c0c0142445b92c2004e619305c840329048b26e100909196e4b04032a448b12e10088919b05b880132664b970008106a0af3a802021ea2c4ec100c8911ea8b00021a026a1ea12140241c66cc045090e69a1293d42040c82b4504008e6197312a40221c66c0c0741a22a24a34dc0131444c40a208d06a1f250052890ec4b802511864ba701300a448b13b9c68326049142030861490e5c40a111d24b0f1019cc881245080012a243b12e63a6021942440061308e4cd70801c6688a89280c2184e441739b970698a810004708ca6a232128087c8b13b140132643b93050812620f12bc0411a0c5b93300886721706c802311ca4b23200810520ef2b402029883c4af7c950688a8300ce8004c511332014e90a066a00413a0a4b0f350a40221c66c00670950920ad00940221c66c080508d0721b3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2680 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 1, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2681 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 1, 3, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2682 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2683 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 3, 1, 0, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2684 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2685 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2686 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 1, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2687 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2688 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 1, 3, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2689 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2690 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 1, 3, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2691 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 3, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2692 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2693 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2694 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2695 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 3, 1, 0, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2696 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 3, 1, 0, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2697 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2698 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2699 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2700 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 3, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2701 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2702 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2703 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2704 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2705 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2706 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x363e7898bd412911c23ba9c438cd07d6ce0d87481dca74363e0814565029f7e192f842e08b0572fc09e37c11c5ec1f039836ea40305a60bc6d01386a0142ec03165e052d14041700070b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2707 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0xa0d0491888323110a4622109e4cd1340a52517a22e278c915b58ec9662311684622cc8a42610f2dc20632e2e3f647e5ed8f2ba81514e03b3a787253c8df3431ae62632c6ec602978b946c16661e2a140c5257a0a42ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2708 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x14b08d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2709 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x78691cee5ef1dcbe42b1682756914e64ca158b462a9682552d18e05ef1bda473634746b2f74d24ca9989943268e0634dbcc368697936f2d17ba5d68e8b45f1961a452b05da262f90325f19542ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2710 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2711 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (71, 0xd24205a4844340feb6ab878d27155a05c1b2946567b8b4818f819814e2d45316528ccc90a718d1f0311c5a616490c2cd2980298af80a540c17e845ef579783a060d4580dc8babb4903048ae037a5b0378b50fa903066a117bf598774b01b955e460a6d6f95532a2ac4dc154ca92a9953549f04a638594a4c52888e850df6c9f608938c5ba6d6f746d23e9b5be133932a5b2121807d0895ec515050a257c14a659e93cb812202422575b479cb28da4a114959a2576843e55c7f1b8508bb320d95440a58e7f1d18f81dc1e8047)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2712 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x1ac57a3582ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2713 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2714 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x948c41291502521f44a446c3aece10e3310dbb9a174b9c1e96684484907a58a09026c0f42380930cff64fde89a73f49840ca10afb72c42b97dbe32627b684ef4bd91e6f6dbc2f123ac7bcefa91dd8f6bbacba47428e615d1b82ba34b9b3427261aee26689c0edcb79c280cb8a6dc7b65b585f3670db)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2715 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2716 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xbb548f7547beeaf6cabc8a7a7baeeaf2232874afd0e95cb952d172a59ee0ebbdb88b9b7116f6e22e2d9a115b3423b563310d66761ac9f17935386b2e66b41feb35a0436edda7a2f556721ad0e8f59cad3a8e8a52ed1aecb9a14a99669532d3624d86c16b957efa0aeca786b7142b418fd6635bab3c1555bc96a792cd47454a78b654dd11a974b3d2e9685790f748a5ce6977351eecea2917143a55e83026c3596d86b2dc5e4d6a6976ec52b408c39633f648e7a9a14ee96e9da71c58725e72a39cd2ed39bd8f334bb5264c684c138e8bb90d10d14a5da34cbb46e96e84f2a65b652c9eca6ed493c0131db49a477e048efc19232192465aa477df4861408fac9d1db4a234b27462f258bbc15148d6e2592a443454),
      (29, 0x62d2dfbf52af7ea572f843ddf088cbe111b899ca2697669d5e193ab56aec47b4eae4be18ad3c246f2f06ad5d88f7e092dfbf52bf7ea58b032125fa966be114f7c21f6f84545f08c4baa3db7b747af05d25d5ed7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2717 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x3385cce6cd7acce5d999cbbb2f92a6558d0c9b219910c7f1d92ce370be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2718 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x31a69dea261bd25ccf9dc28f290f458bc4a1b769c36ecdf0de25e263439176a785ab5a2916f3465be1ac9ecd19722f26c33465ba68cb6cd1973efa687df4d13b89a1436ed4edb1a0586ad7b39314a99679532d52a65cbad833f35967eadf7dd2c1a39acb974653c953219cebefb9acb573afc1e75f81cd64339529e6932eec9b2df9365bb26cb964d973e4327b9365b78e9b0e81343cfa685a04d138845bf0b262e04e51be7b6f7b7b26ee379ddbb734522e668c9ec3596f2f26b93464fa68ccecd193fdc3248ac4d0f70c91edac792c3c32588f7a5d97dca996e9532dfb4c12f657df491967d8e0cfaf9943596936aa009d45f41a7b5cb4997664d96ac9b2cf9365a326cb4e4d966d1b345a04d0b3e9a1e7d345),
      (18, 0xc69ae18d36131a6b45a41fcb4842ca99689532e7f89943ed29e7d0d7af942805a7140b4e29fc087ad0268bef22dcc69a9fb0984)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2719 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0067
