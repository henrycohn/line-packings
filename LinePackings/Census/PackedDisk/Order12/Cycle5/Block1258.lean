module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1258

private def images : List Nat := [
  0x92a8020916619d054ae020914619d0942e2400957198a2018eb412aa4ce3ac2e69008f4094c4c6eca100f9284653eb2b100d8204693eeaa205161006a466cb284971006b3d402091561a12545802091771a54bc96eac0c961002942e6a008f4094ca222cb2853710068a9f4b900d920467d22ab2053610068d26cb2849710062314013ad241a1543cc202a90232d34d40c24e22559e74cc0c25a22551e78d80c24d2675563b4c0c24522551e7a440a25de2449a7b440a251e2449a77540c24d2255a2764c0a25a22451e762634b900f928467266ca9011b28467d242400978198a8a9802091771a54626369900fa28464b80c2566255a278398021a56509149b00e2552685d63856e69008f4094c01242519d7821b52020eb3132aac67b380c24d22552277592c99011a284664d2ea900bbc0c2645369900bab8c2934d68556023923bbc52552202312775aa6800924094c011c232a8d822568b1369900bab8c27418021a56509149b12ea900bbc0c2abae6800924094c742e6900944094c01a4241191a2ace659348900f92846012acb090b71a1200a66711498b2d4031348900f92846646eaa100f9204675572bc0c56a040922eca28517100695d4020914619d053292b100f82046942eaa204f61006a32ea9100f8204683974bc8c56a040a494020916619d07266cb1011a28466881035aa474d2b8080e35aa464d2bbbd402091461a125468240097919cca3d402091661a12a3e42400978198a545802091671a54434c204aae22a377249685560349a37558021a1650912ab972bc0c56a040756e6800924094c2012c8da833be4a9540815de4544ed012c6809557a24c7412ca9013b2846102e86d24f2ae06b3972ac0c56a040012c6709556a212b02756c0cb2bd0253e34b90099b0c2545f4ba0456c8c05466cb1009ab8c2a3e2ab10099b0c293db6aa0455c0c0a3db2ba0455c0c0bbdb2aa0455c0c0b392c99011a2846929f4b90098b0c2a29f2ba0456c0c07aa34b90099b0c28a9f4ba0456c8c08aa6cb1009ab8c27d22ab10099b0c20126cb38cbac1021016674a856c2c8122b0b00937198a03aa6800924094c012eaa08cd9220e549f4b90098b0c200a28a11879aace029f2a90098b0c202a2ca10099b8c220192a284fbc106201cca2851bc90683ae6900944094c551802091671a12010ca152d0449ecab92c99011b28460088674a8cb41680128a608d79220e0126e61855b410a00a4e330958594801a846091792a0e02a4240095819cc6393699011a284601a024119792a8e01282519d79220c101882524f55a060392c99011a2846202ea908d5821cc40ab0b00937198a,
  0x53ee02091561a1253ee02091461a1270906052ea2323364534b900b9b8c2a804e25a6a644e98901664d26755638901455de2449a7555f2b90098b0c28090603aca23275a804c25a2853cf3819c20224c22a97532802091671a1274d2cb1011a28469081445de4544ed7aa802091661a1254ae240095819cc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 2, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 2, 0, 4, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0xfbbfc224a0421924a203bfc1f995d1e400d1dc0191c9a201bc6b81a915e173c05064a7f19196c064a701883a917279d174ae71692751692561692651692ad1591441480d013832d1152a81245471152b610da5910da580fbc0f0ec9710d4bbf0cc0970b3be70acae70911440875bb07032d064a6105c6ae0446b803115e0203a90112500018df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x3676e1344a963577fe10da99064a95344a982e5a990d4bbb33ca9533ca9733ca9633ca98064a692e5a5932cbbf314971169266203c0f3076212fd2b6064a672e5a582d40972cca8c2bc5472ad2a82ad2a929995e28400027c01a269a1e2518ea2518ed2419c42419c52419c72318f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x3a4019381a2037c00d1c9a6f3999c53b98f03999c43a401a3999c7381a1e37c000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x29938224282c24282d26965e3e4cc62996f127bd3e3a402b3e4cc737e61e37c0243dbd942996ee27bd3a3c9d733c9d77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0x399a1a3999df470aff3999de3a401c3999e0470b0746a69a46a6a33999ff45d2a8344a6845d2b6344a6a45d29c3f92b9344a6c449267430902428f78428f3741077933a67c33a67e33a67d40b67433a67f3f92b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0x37c00c381a673999bb37bffe55f0c4344a9955f0c510da9d314ac34b45d65853b054534a2bc54656e4de344a9f57f25832cb8e56e2ee545351344aa055f08c54535232cb8f0fbbfa53ca0952a7b752cafc51e4dd505a914ff2574eca784dda821a917d173c070650401919754ccd941883ac1727a1174aeb4b45e34a991549178915b9a1159146480363020404)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0x6e76e4344b886d78005cd8e964476e344b893e56a432cb516447666ccc6a6bc7766a64f76a64f65cd8ea69c5d469c5d26888bf678936344b7f344b7d5cd8c266d03232cb45658cfb3e512964494c3e599532ca18604a6c635a5b621a6a61c04b604c455e5a955fdc1f32ca165d72515e5a945d72505cd87c59d3a85b45495a70f759cff9344bb55a70fa59cff8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x37c01075c084769a8b3999d675c07e37c00274709a344a5b74709b73e1f672d652344a5c72d68a72d62e710ceb70914d6fdeea6fdef4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x7bd8be7a49577908ac788efe77d48977d493)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x7cf371344bb67cf374)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x81999c7e9238803bf17f92777e92027d1277)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x819991879b1c889245879b2186b6a129998b86b6a0854caf84bbef7f926e53ca0253c9ff834a197d1276821d5e821d64819962)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x879d868d9693879d8a32ca7a8ce3688beecb803bea32ca7b32ca19604a6b8a4caf899b21899b1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x8e99588f9a728e99558e99658e99028e9957)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 5, 2, 0, 4, 2, 0, 1] 10 222 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 4, 2, 0, 1] 8 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 4, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 5, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 4, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 5, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 4, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1258
