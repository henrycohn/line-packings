module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0083

private def images : List Nat := [
  0x11804639335c002541e049186028402412f3b4081009053ced100cc891ea92040332648a9e800910781446184022a069312e0466c23d471a4cd508132262f80804520ed9b8ca20052435f1045c614d0d2ae4022a026a1c60410234dcb2b44a200d26452f14984044cb4bc4f6101332d319808a809a8719b040812228ef8a8801490d3bc0243a00511869b9020408a3b44c200d15a5f231002429af8c8c40090a93e2c138c0245895cc0811a0d595f211006731698c840332448a5ea43d420488c3c5a244240511c6328402492f6c22022a426a1c680048790ea931a254a20491c6320402414f6ccc40094c7c533320402494f6c1d040812228ed3080462a2f922081008f51db330048811ea9310253e4061206118046392b9c0c2011487b67000804520ed8b80a1008f49db00204023d476c0040090a69df01100662a2f920c0121c482a4c1180463a6b820460114c8a66e11804531e98c806121b02ae6e3004a911e98b040232264ae6e6c942044893bc00121e43aa2c0094d881247180d50811224ef1100662a717a0c012204929ec6008a909e881a125080f224ed1180463a695c00022a026a1c61180463a295cc4c300924c56e1100673131928440198a4be7011006731338a8440198a4c5f230048911ea8b04033a244b24a9890e80144619c2442405118632040241526ba02549e04918630804521f26c0c81008e541b311006731734c58a2005243cf1028801410d3bc460114c8cd2e11804531f14cc440198a7ca081100662a327a040332447aa0811804532514b84c3009253d31118045324f4c4ca20052441af14d660448c7a45261811229e913080349714bc08119d09acad8808c98966720c810090549ed1100662a297c9e02326259a08310024322a9b80e309132ae2c110067292c8c98e200d382c6930804541e86cdcc20053544e9118046412e5c8c40090c7aa339008c889667218023a6259a08138c024d914ac0233a646a20a3004a9b9246426c2005153ce90008c88966720c40090c92a2e138c0241935a1402326271a08110066224a8384401988929f0008cc991c8828c20114e821b3310024324a7c60c938cb011231180453a4c4c40e30913834ab,
  0x4708d36452b0122614d0e6ac808091353ced4080453e276c802549e43a62c129b38812471804549e26a206122137814461a081009353ced00912790ea8b102011503b66e01151989a87184a6be604920600910790ea9322a20053434ef20048829a77c804542626a1c60118f989668200464a22599c88288014d0d3bc138288f6246703e4a2458919ccd4081222a2f341020488a7b5e24424051186700488124a3b04b6981323a2904dc612d106944b718132322914d860448a7a5881009151df281002429a77c9e022a426a206130c0245527a640229e26a20604d84545e71a4126115179c69140c024dc95b410309137b4ab1100662a514be40129e43a62c3308014d4f8a41251191724671ce297b144019d28204a01187040c2435e55cc0e2326938d7031002429f19b0c20118a4c5f232840249317b660229e26a20632040249517b4c40090a6be3311006839ab4ce4c200d172c6903080345cb1a62c200d372c699891078144618c40090a6c9f111006732698a846011d04adb2100cc992297a9a244a20511c65099288124718c2011488bdb264dc4024d058e5161009339636008a889e891a715100f121a73008c889ea9213361011129e70004a790e98b01161009339630008a789a881a6e300916246b1008e9992b6c00e300916246b8c94403c4869e0e300936246b100ce9912c8a90254a20611c6809127814461a081009253ced6100242a4f3c6336100933963]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 0, 5, 5, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0xccca708a15c252bb860398845cc608a15a2e6cc45c7be045cc408a1522a3ff022e5d8b2ba313a2042a2e5c4a612045cb808b96829a9004ee7d0950a208a14211426c464010852880f89ae1d04ac36c0d8668f60be314152974263a5045cc808a16011731c1c04503022105815e0826340e4ee81569602ad2a055a500609c00050c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 5, 5, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x89b4e2535486a42c08527410a4e21534886c300844da6089b3611367c6c31c044da3089b201136704a6cc844d97089b26352168429398852701a90ae072030226c7044d8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 5, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 5, 4, 1, 0, 1, 0] 5 19 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x7c3f0044d981a90b22149c8429378d485603906c2532287069f88c80110a50e1f38f00e5668f4e8410a4f83b2040764078e0ae7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 5, 4, 1, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x3b1f2c8a3161146b7229348430ef48204c0ec7ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 4, 1, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x310fe67517d0e42789c00773291286521bcdc2ca9b01b435952a65224cb2800164ffe341d38592e64ca43719486d3290d867217cca43018886030ade2592decb25be978aa52e10be5a6900b25bb964b7924803849008c9201115f14c2be2a457c544aa1b814c2a824813e490278a00681381df2601464b077c9205191c0d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (76, 0x3f17067e3fad564971f8b82575754a740915674023d705341c40ac23bd584772347fb5591b67e2de8fc5bc2a68d453b7f47e3f9cfc7f32909f73c637687cb71458cb9e316c43e548a0cad93d8d1a771974d05504c02789801126485f3f16f27e2ddd2ed202541b43c62a29301dcfc5c29f8fec3592787e2e1114c02a4143a359d148f5c0cd0710a298144530268d1ff0d64721f8b7e3f16f88a602d14c051f8fe93f1fd06b33e8f18de2132a344e34678c5b50f952a132a443e54684cb71041b813009f260046812180fc5be9f8b7b3e2de27b1654f18a91dc4f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (78, 0x1a03fc3407fc680ff67e2e6d646962f09b160a5c8b233e99e4fbb2ce1e659c42cb3881647452d8e8066954acb3a70fc5cd1f8fff5cb014c66fe992a1d3190243f17327e3ff8d64871f8b982ca002593ffcb27fe964fe82c9fd26b34b0b27f3164fe72c9fd8593fad604372c086c5810dab021bd882fa164b9a59121c7e4004b25cc2f09b260a5cab2239172c05964b7c2c96fc592e6d6c46db0a8d42c96f0592de982971af97035f2e0abc26c1784d7ae58145cb026bb23bd76477164b852c9706b224f172c02964b845b125cb5aea8b25c12c089459152a7e400160449a047f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 4 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x1b09719a0e1e6b9360d726bd1a3fc3612e56b9364d84b91ae4d8b5715c2be2da57c5b0af8de15f1bb260038b02181a442f9e314c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0x748c9ee91995d23303bc8aa5e1358ef22a5d8b71ba88765d91bebc1b31d2377ba46ea7493d0e9278d78320b98940731292bb2381c836139894a731296e62589cc4b3390636338d04e91d45d23a6398e9b731d3ce4187dc627638c4ed7189dce31405c6281b8c500228bfe4518148a3010f83b21f07683e0ed5c0048b80093700192e0026dc00693787b26d0d80dc2135b8426368634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 5, 4, 1, 0, 1, 0] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 5, 5, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 5, 5, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x803d85007b0cf6f78c91c3c5cb0ceb961a64d298c91c3b9098df2131d2085dcc891cc9098dc811fc61e502c3ca0647adf868386a3d477c76a27468ff28f5d063b51da3d778803a3ef3c57dfb94bc6f2b47ee52918cd0dec016c3cb7b8796ef16c56614d6f428f188ab3ed1567d626943435de986b5190074861ad46bcf15e7ee52d11cc15fb949c4730f7a02070f2df61e5bcbcf15d83921e6e1604d80d89aca927fa0c8683a621adb0c35b51851f5b042a7e0854f410aa27fb84709a5c2085dbc1c90a8392130723a8c2ba018573f7fbbc7043004bc548c01d1b8197f05a6a9e00f60bfda8879e342fdcadd138d43cf1a07d654efacaa0aa1a294c2877c635cf8c6c9ec071bd025525837ef3c691e208911c0a8),
      (43, 0x122472972c37b19bf764a872c640866482b9ac90b84ce8322471572c36cc6c47359a55007b2600f651ed2063ba1028121b2426364b85fb86b8530d70765a9bfc35c2e8797332131ca5c316c10aa082143f042a8e08552c2673b84ce75042ee2448e74891c896a700b961c572c39caee1b941927007472065fdc9a2f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xa457047b4838ee84420486d3da29d2e17f21339e52d1d091239f224726886084b537ea126fcb961c972c3a0a6a3994193b4130416b5108a6a3ca453bf2d4dee8cc1cd1983ca21816b96215764789edef93bb8ab424fb572c342e586aa0a12b3eaeac5351e9edd5666a07f224736448e3a047f247adfa68386e70d224e1a43468ff48f5d0a70d20a3d7799e3426f3c581fb94c46f2b57ee52b3acc4dec01723d6f19c348116c568603969c84ef3800ed072440dc2c11b01b2359526ff41a8d074cbfdc2983921d0724320e485cdc8db8391c8384b94c2ba11857417fbbd25e2a826a4d9169a4114d476ff6a303e26a87c4d60f89b0f3c689fb95c2271a92a86d6530ad00028480050e7b01c84b074c0028411c0cb),
      (24, 0xa5a21b44303e5a9be52d4b4a095d32d4de69ca29d39452a12bd0c63ad19a761c891cb5cb0e0c66fe192a1db190229920b06b2432133a14891c65cb0dc2cae28d6695d36a75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x9b8d18e32919c652438ca6b7194e16419a47c3ef8f87e11f0fc5423bbe886074b537da11db541314a5a9bd5197a9a32f5f44302ac68552ec8f0a20e252d1e66c6619ae56e1b097a55fac868479ad08f43b19864b95b76c25e8d7eb6b669f1b4419f25a3cbc1c68eae16a55c2d4c0053b800a79838d0d0724366e46d41c8e31c19ef3527fe0e47107ce3b0f9c7a3839f0707439685388392115a0256b2b9b550bd5abd751542f6e8cb8f2ec8f2a911243824d0704bdd407c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0] 6 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2ce064d9c0d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 5, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (51, 0x1682dbefc5d93a8877b40e1b7e2f3b004c8df8bcfb591676819def2346ba478f748f0ee93f8dd27ecda066abc8d157c1ea9d23d3df146f74a8d9791a108a31911463e228c737a1af08a3659146c62292fe4525dc8a4bdde48e6bb8f86430f22ea2f35c84f4b88a937114bede06b10c3c4ba8bc97213cee22a65c4532b88a716f03648204ada0b70b40e1d6c3b96d645a5a0678)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 4, 1, 0, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 5, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0x1851f270a3e3614800c28f91851f170a3e3e147c4c28fff851ffb0a3fee1c84cc3909b831b030a3d960c634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 5, 5, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x650884c91354ac234d584692b08d1c9135d9226af244d4e458c7c791a5831b07064b56349a9c791a7881b071a4d5e349aac6935d8b22131031ae0c635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 5, 5, 5, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x3385ba670b72cfb1078f23573838867d6dfd0ae77a230c716442e7067acd91b39c2dcf385b8e7d882c791a99c1c3f3eb6f68573cd118538b220f3833ce70b76ce16eb9f62132e470e70711cfadc1a15ceb3eb6e455a09ce0cf79b1a2f304b9660973cc133398266b38335e6c8d8cd91af9b235b3049665c906)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 5, 5, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 5, 4, 1, 0, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 5, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 5, 4, 1, 0, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 4, 1, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0] 6 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x1a9034f4c069e9030b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0083
