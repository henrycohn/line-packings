module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0161

private def images : List Nat := [
  0x104ab38d2652290105533a6d5a63600243835674b8800000f22a2d38d3301055442eb69df20000f1224769570300971224b6be345101165a6f38d3510097342af6ad33200d312ac98bdb40119250917a3cf1300951220bbb5f21009533acd9ad31200573328f8a57330815722176957311813732b149577110135323549df7100d5511899c5f6008d72224b6be340009511a095b5f25009511a09bb5f23081742a51795b500093119c9aadb0008d52220bbb5f21181165a6f49575100d122a897b6f2a3ee3935674c080a3ee7546634b0809d2e271008341ab6009271a14bac693101165a6f48d754ac72bb6143008e3005583af34acad61011b2a6f38d356ac74bbe483009000915232cb9c4ef02c72ab6083008e008d722a8d7c5335100fb522d38d330101162a6f38d350100f5522d38d33308178224f6957511815442eb695f230817742ad5953302891122877b6f230817442af695731181583ae9595b21181375aa9595b031013732b148d7711013532c989df411011552e979db2008d522a4dbbd31100955224dbbcf110093442cbab4ef0094f01a456d5300526661008129f11181343ab1595b73081563a77595311101742a5179db512015819d3595b71281541a13695f70189112a897b6f201053619d55a637008913326f4aeb6010555221369df73004f921b12aeb6008d32322b4bef404aa753e234b0808381430913695770185722a4d7a634010553220f6ae76010575224d79e340008f122476aeb0b4aa3835674b88000013119c9595b050995012074ddf2bd1e3935674c0800189312ac98bdb41290f01a456deb0010d71224b6be3422813b323548cef0105571a176ad333024d121eb2c6b6010d7742ad58d33010d563a7758d310114f122476deb04ac6ebd60c200d200953011c74d5b03004f951b12ad3751013b323548cef0119511a095ddf2b51e7546634b080008d52326b4c5f602c6eaa60c200d201151122877b6f27401422acd99c69b55c281008349ab756c281008349ab0285523acd9a4f1008d523a6d5a6362015165a6f38d35018572328f8a57301057342af6ad330389430911935770089333ab14adb72014f122476deb020151122877b6f20105554aed79d31756e66100812a33100cf522c58ceac01153119c9addb0100cf552e58cd2c61015b3a6b48cf1008d322ac98bdb400091122877b5720101563a6b48cf1b55c66100812a332281563a7748cf1008d3232cb8a5f40289511a09bb5f2900cd852e558d2e2381462ad289c690089333ac9aadb0010135323548cef008973328f8a573001e3935674c080000132322b48cef00003835674b880,
  0x80a57200cd72d350088e920d68556d01a122004b435f42280ea59909a46790a90200cd72d375005471192b44e91011271a14bb4ab000d0611d2aac690089471992b452b010ce40957656714d4736aef1710069dc715a6af61006010cc40955b4e2f04ce97c68b61002919105080e232f5aa4736aef171006201ca8185444aedacce97c6cb610022018a71852442f501a049204c552ef0090a8180c23a75001c48184a44aad2014e408d3856ed9d4715a6ef61006001c66100812a51000715a66f610060104cb40d474d2b008c861152a5df10088871a1495dab00886b3152451f10104ea2990b4d275098881014349f750ac871012341b52018ea2050349770104c819d4b4d2b10106a288e65a7120186a285044aef0004aa3892644e900046a309074d690100a9b988a44e330090b2852451af100cab389265229100c8b3092551f110088b38d2855ab000c49204c5522f71010b2992aa46795db41ae083008e01844bca0c7552b008c4a214e65a712015471852441b70094c9180e241350008a81854449ed2300ea2ad09a4672300a9bac8a44e30100ea29909a4672018e408d3855777100a81854449b7b100a71852441b5300449220c75aab0184c82094549f70100a71852441b5059d511a09595b2a900a81856449ed05e8f22a2d38d3305e8f12247695708100a91856451ed05a932322b48cef1594871012341b50288c9204e342b7700869b2c8855631180861152a5df10184c920965522f118105111595daf3004e9220cb55651100a8191495ded100caac10c95de55101681854449ed0100a81854449ed100c8aba0a95da5011d511a09badb2bd4048184a449ed85c049184a451edb54048184a449ed48ef0aadd23008c202ef5522d38d3385c487180a23275b54487180a232330128f122476aef0054048184a449ed054487180a23233ad8048184a449edbc0049184a451ed202d35323548cefbc0487180a23275adc487180a23233858049184a451ed040049184a451ed050048184a449ed01046a214e65a71000048184a449edb01d511a09595b2b0eb25b6083008eb828f22a2d38d33b828f1224769570b1eae9a5902004ab82932322b48cef00886a315044aef10146a309075a69008869290e85aad0104c9214ea5e271200a81a4ca5de52014c9204e342b70104a71992a5e29011829d9c8342ab3008ea285044aed3004ea289065a69011c29d98855227100c8a309054aef10088a30d075a6b000469288e652295090c9180e242b75080c9190ea5e25018449220c75aab2018a81854449f701a04a204c55a6f010cc920565522f0104c820d475a6b100c89d9ca855a5,
  0x2280c952ce8a46771ad02004b436b240a50200cd72eb612a886101033ad3122505100e332979ac696d6d171006100d05111595daf1224a8180c23ad59a4715d6cf61006819d22004b436f441a122004d53ef480917200cd72eb39a4715deaf61006019d02004b436b2024715d66f6100600910200cd72eb3100ca71192a5e29100c861152a5df16100ea2ad09a4671008871a1495dab0100c92a8e8a46710090619d2b5569122505100e332b71011261157a3cf1008cea289664d312019640953a44ef800d2611d4bac69142487180a232d51490a8180c23ab7322505080e232b7bd66c1a5ca200d0101548191693cad41a542004d53e36]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x788b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x2c19ec160d560a9d5b055479c298d0013f3a0078ecc04b88e423178610e10e078ecb8382f041a017a0c02df05f9cc8293d10128b6c076122045f4f81d84840d9c3c05c73202009300e1db404007c01000c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0xbc60bc69c5120a3eae19ba798c94fa414686c0a3ea818b14787dd3c461a07e0a342618653d8bc60d05cc9540a3e9f16f09105ef05c2f54562c53c916281f8b11ca8568bcc2a1d9d1305c70a589001e2188234c0614b147822faa052c52428846a06005d89d88e44c1786259d981279d008c69ec4654fe22046f02004a085068c37cd1a20d5e60fba790293dbc35c6ce1e74f3045f5707592c80d9c440a4f710de8f28718dcc37a3ce0a4f580d74250652aa8309c3c17cbd1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x8932e643e4b22123020c58a486cdd0030c72a208c6e8b7848481256638bbea16253d8fe4920543b5c2884691f3087096765c7a255c3c84cd10a0ac0ed57986cdd021bd1d81d62d98e51a002c1ab638a7071c65550dc026c6cdb4235800c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (51, 0x1893830cae9e4636e8132ba7898dba00c49c2264f39931b6d098938e09fa7d261c60427e39d183820ca682da5fdbbd2f48a29663500b533105de28908cc1797065ccb708d45b84692d657516a9e80b31aac598cf62cc6ad96202f4af0136564aea299d4194d4794abc6e6540aaa29a8ec14916cca334f65092ae27e5e1138f05c9a25664c924425f25504660d09531ba49046f24426691e48308c0c5845133d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (49, 0x118b8e3ae71c1d73830f3a792773bea3c60b69e3068cf182b0599d9d2cced71d92f08f1750678bab63b93839d91ce8eb9c2274c5e63989241ca4cf4ac33106bcf6f3531b39473018d7684c71124435e7a211f16d8e117826bcf7135da1b1bd1cc8dcb77a2a0d4036405d9b62aa8d905be5627a035e7ac1a9a128a354fe4e4bd12715159a60250d10c5845076d29090519e1994af02cc660665)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x1f84d78f726bc7e07943e801e9f20044f70f287a0011)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0xff2d4e7f8ad6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x800d94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x257900d213b60909dbd490cc7a5190092731c292199b48a01724235791f32de8f99754732772371819188bec8be4ef45491ca2448e1100ab287e2934206ac219c915083b3c85d3e1420ed220d4fa9048e5681c6bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x1373aea9aee814ccd8ca6075952fe732961694)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x15c2316ae117b5846bbabc43815c231aad10b65648a62ae33a955229aa98efe5208c529045e9501af49f00bc53805da9c02e54d015ea4118c52885aa9045f14616e8a2914c50c787a8044d13e017a9e00a64e8eb524235493a1aa29c0002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x18e1aaac60ae86386ab3182ba58b7822c4061a618047b0a75f1853afcc1343660a7b8b026c61813634bf1d665f8eafaf8ead97ca3cebd169c5e8b4eaf17e41771a8cb6bc065d31d8ae74f75701558b78df85b5e03ad54171621eaeb4538f59a7a32c80b856407a8b10e1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (62, 0x1bd7348cace93484e44a4272adb83224e2f209484ecfa427695c2c9e29464056e0cb8b6f8fad969afce062906fafca37a452d211a16908d5965a6c7b779399b8ec76cb4d946de82036a12711cc9c2d7e9816b748da2f93b1ab4ed8d427446c41e93641235b107a88e64e66be9f5b5b901517c9e2d599716a1df8b4c15c1a4bac287e2904206acb49758da3ef6c843246686d6db3dc825083b3e843252420ed2a0d550506a7d6cb4dbf65674e3385e959b0aa2cc033e65a6e2b2b3b85920796c8cdc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x10494fee5cb134128202098fadc97834e31a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0xf56cc3484d9d2426cfdc2c88a9464086e0cc9b6f8eedecb9fa908c5a7ab7e9bd0da69e69c1cf34e3a473272b5f4f91adc8088be4f06accb8350efbde50a1a87e1447685753b42be1ddda02ef3db578b9e73c1c131de63daed16b87777febb45b25d8a76aeb84127500563a738cdd074628250aa4132373773309cf0068e60027)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x4805976402c031f9f95900b0f47e7e4a3c5ced182e708ea821c702f2a1f965d182e778db41843f411e3518271a8a7387e5f2c60b9d6305cf119d3fa8c173b45e993a28668d17aade8bd56e45eab822dd0e915286c8a19a444e07e22703f513818d890158448094e2204a710e920870e3f43ea90a1c39470d2a7486007e42c2c3a1418c509d00083baf54213fd5f89c0d0853a083bafcbeba7be0cde68fae9eb7d6a7941370120b21090154328261f140dced602a982fad4c1813bd7beb53be02a9deff304e80765abfcc13201d162ff2a157f6a1fbf609b1f89c66fb3a317d6a6abe43d51f009bef78787)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0161
