module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0284

private def images : List Nat := [
  0x8d18404d2e58cea12255010d07324022a82419d06a804650483424f0008a90906741a001192120cb83c4401988829f5980466508a4424f008cea11486ca22200ce549898d654610114b963388c0229d462633010024324a3be2242880a3d9389cce2004a64ab14a4749c58e200cb12080332935c5e02204674e915b655011423220e64aa244006231cb01248155f05b4f280048231477d4ef9c68a6080448d348cdcc3008a0128c546671a5cda89120188e82e1512a403112e6a050302ad74d65ac5934900b7184e040c2aae4d2a680718535c1a54d04e3026b645257188012992ac52c31002546557a602718155b26928946011d04cead338024118a952228100662933a3c4e019845263490a803308a4be5071880129948cd28909540188e835b212280311d05b4ca102af4ce25a824a245e919da09008a11910731e2918156c12b28a003388a652489028a245e919da25180463a75820cc10088742b3589003388a64e34128c0239149c1af3d233628801204e200ca44ab0689c03308855250150066110a941d0909140188c72dc0ab0934c4e35c850302ad72565854ce980446291232040a355179615122403118e5820244806231cb01902049aa8bca24008a339919d44a0118683933a8a003388a62674a45934900b7184c3100254e8f8a4062004a8c9af480861220eab573010c243a756ae33038c2aae0d2a6a2718135b2292800e30a6b834a9009c604d6c8a4aca008a1191283804a399199c695b6824480623a0b340024118a7d2625180474269ab614122403118e599820111093eab509840522e9a4e251804756299b404818559bdab4808e30a9383569120c0231d48cd624180464e8f8ac04618548ba6b490061220eab573200c243a756ae224100662ab38be4d12280311d058904019549c5ed94048a00c4639624100662a938bc04408d09556d7890401952a45ed01102342b35b5e680048231549b995011423225072473aae0e3008c010467220b6d642400ce22991a48ce0090462a9198086121ccaae71010466220e5cea251006732b34c4483008e84eab69014549f138d2c2028c546671a5c251006646b34bd634d5b28180470906011d58cd6d2018aa46671a5c251006732934c6b033a601118a40906011d0a4d6d5080461a0e4cea670804442556ac4a200cc8d2697c68c9a4805b8c2120c023a748ada28180463a934ac4e3008c9d22958a860119193d2b,
  0x23846a4e295b404918548b9ab49010122b379dab0114fa0906849a023293120ce8280454a82419d06808a9d446441cc820402566f3b5750115211910732a2442403118e5c0024488c51df5155c604d6c8a4a6200485328f8cc08119d092cada0880331528a5f53204024a147b566200485524d7c44c300948c9e9588803398a4c69268912a00c474162019942292f94291610134b9633808ca45427c9068cdc40552d58ce2200cc5222fa48460118e82575908c0231d44ae703004a911898d1d5718048cd235b402442403118e598024488c5468e1180463a155c902019d1229949204033a64532344000454846441cc11006629147ca0201994221528384033284429f2818024408c53e93100cea114c4c64c20048551e78cd8022a82322507404895006231cb11804639155c2519b080aa5cb19e081009493ced588c02298e8a6750204024a0f3b56201152339898d4460114ca3d319cc0455046441cca008a908c883980820469d5656bc4a200d49452f6d4045484833a0d151c604d6c8a4a651002a4daf8a4ca200548c9af4c8046504832e0f1288034ab14bda261006a4a297a9e0232a241a12518801218e54675a008c9890674146200486514f8ccc810090ac9ed5bc04550483424d1100662a497d6023008e8496da20c01224e811955c6ae202696ac67118047410b6ca9212215010ce628460119093974428047504833651838c024ea91ada6009557408c9200233aa4522126000464c4833a0a30804541c86d6623008c821cb9500454aa23220e641020125579dab]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 8 158 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0x441dc00fa11910c94c880233838123b1c088b0fcdcf47839d83b11c71d89338e03f106e1e30370fb01a98888c8cf5062a1a8174ce41094c9030d4d85656543233d118a89885d0be05e72342c1a9a161d050acad785056bc270abd12388186def6046cd7c171c9f0f8e2288437683e28f41c595e0dbe0e8656a802e39381470f4093ee804597bc14b2ac0f5cf403ac7e830a28014b2a40981c203acce014521006247203123b01891c0145214062478010b79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 4 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x902b48460f6f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0xacca2c64413e318c8c18494b0be4d545b23202eb1cb96cd5b0acca385665232c15a61599474aab4f652133028090d9404878a0243e4f15a92687bb1282de49416f44a0b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3a982dad1051146f7d6ab505f51bdf4225d4916441429e298b4f14c5278a6313c531eb01f6557a9e39d4fc655afeac8b63d444bb50ab5fd49089dce844c793220a019104d556a0bcab505c2f935617c984d12ed3e7781793a982e1d5032550af6e900c634080ffa98a5b51c1250a401b2502dfe234d9a546f7d8a37bea501e50a68952d3c52b49e295b4e90312747e4cea7e36754b813a982f2689ff930b2d8753058321899990c4a11a6cc097593a4abf332113b7524199c90116947057d9d50334be5622785f443aa0642112f54c8623e8d365e45b1dd225da890898e64f10e52eb213975148d12ed40867dd2422768a0cd5510206ac7e04cd3e89281d4c188f67b2c4d0af02c15a597ce84cf07de07781783a982e9cc0a2ce02a986e0ee9360dab1ac6a6cd002b467015e),
      (53, 0xd27eab64b89aafd2cf4c8827eab505d688c0bb3c4f959a4a545f26a864b89a2f4a26d06462a5d638c64b8aaafd2cf9066a9c8d35d465bec31759b497a5142582b4a64b8a9af4a2798f02ee555a70620e9931074c5763b0cc41d02620e76b1073b9883a66bb1d8e610d2cb086a34d635346b1a99358d49b046a217e967ebb1b785e94512ec6d957a513ebb1b665cadeda55fb81089dcc64414a32209caad415d6e4aa8957ed4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 7 94 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0xe017ec41918c20c8c31c6530c3c1ab8701a8d940b2cca0596c503a2f1c05d00e02d58a0596ede3a086f0d3f3742b89ba1704da20656c9177b5ccb19ae65ecd526f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xe4134b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 2, 1, 0, 1, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (72, 0x7c8c6a4844d79f26d78f918ab8f1023be462fdf26d56f918917c8c423e4da49f26d151869c47c9c5e4752415f2b0b6f938be8d9283be5616630d1971748d47b800dbc830bde2147ef942317d86e63e4710a28304d14354d7f32783e508562688d90f5bf888a8b343d6fde0058d70d56e48106a1424042616195509024f7cb0e23e509ee0c7cc2fe5a287f2d13c150169fcb454fe5a2c7f2d15bf968a6041a70f961ae7f2d0e3f9688a00626afe5a1b7ca12f3e50945f8a2d4fb0dcb7c8e33be47165ee00e0f5011679079fbc42c11de1a60ec59f2752cc63a96641d2190ee70234)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x2562f092b26ee9089bb49c5ba2584a98fb0d69958bc14ac9bb5f2312f21137792930ec50616e286b372933b67ca130bec3795f238db1417e2929594450d442286b352716e6938b72c9c97964e4bc91417e17d86b43ec359e4a5e63222bc1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x7d84b74e4259a4e2dc933205d7d86de4e43699f61acd31179899945acc45e466e35152b17839a9065c844ece4227732113757d84b6c9c5b9e663f20fb0de47d86ddbec3596622f2f2e0b29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x4d483426a44714020d09f10624f887e67c40fb3d1a6a998fc9ce82d1a74172f2e0b87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (81, 0x152416ac01f3dd3199c2a482c769351cb9a14adf07da61ebc197f503987af06de968baf840434a2d2880156ede968d6f4b4774a3010a920b6d49059ab24af0ea598eaa978ada49d22a4610d7669de8ea9fd5a4e4bedea8b96437cfbc3279dd9a7d6a4823b693494ba0b375702bd2b81263731c80b000dc5c46906dea89b6437ce7f3277580078eb812596001b6b12dab588ed1edab15d5a0c54b580fd548c65aa26af7692acda918c4d319662ce7e3764397987ae45d44d8121eb9150f5c89b11ebac00ab72c0052f5e1246ae05855684116005e31592818ab2c99554bc5ea4631d523183a89b01d3d65a298b6234a300fa4887fd180b068a19a9430ad4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x28058a3402237a01067cf887de7c40f72c254ba9260cd00b14280446d7f2534a920ba500833afe4a5d51233fa89192544d2771a586751357ac58d93e202cb6a2467d5123239f10fb4f887d67c40f53e2079a89a4e4f8a56e7c52b5862c22c3147d614a0d70616ff830b81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 6 46 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x13e20c3ca10594f887e27c40f99323049990314cca3d26651fb9126bbc78d4c63c6a731e353d371a89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x3305883022910811113c0882de04522f02222b811060c0887c20440e9962717)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x67c4e933612f39b096bcd84b0e6c3623361a0d9d16e0ce92f066c36b3361b2d9b0d1a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 2, 1, 0, 1, 1, 0, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 1, 1, 0, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 1, 0, 0, 1] 6 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x6942e434416eda01348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 1, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0284
