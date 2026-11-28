module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2284

private def images : List Nat := [
  0x71200ab146122d350988200d6a464f2018e408d68564b50ac8200d493e0d1010651190756d30104c33acaa4669bc9f46a05151006201865090e85657b4eae1a5903008a1008a8190ca5e4f00046611c88566b0100a7328244a27008c48224c552ef0008271a0a44aad01182b38ca44a15300905090e95e8d100ca7118895e91011c2b314644a911008871a0a95ead000c44094e64e91100c86115095e8f00904819ca652d3000c27118854a915091630094645d35090c3009674e1523a00ab146122d3259c09b14612291041c49184c55914656764b8915080695db45c0cf4080401844941ca65aa9008c442990756d3201543091693e0d0094c3009474e090008a3090ca464f0100e5326685523201cc3091654e91031427120834ad58008e11a4caa6eb0184483aca6526971010532a695d2301a044094e656d30094441a0c74ed5018827424a452ed2300e55a66855232300a75a8244a270008e11a0c9a6ab2018e11a169a6ab2018a30916a464f008c4b410c5524f00904b40ca651d3001c48184c551120104c819caa5e6900044819ca6526910106a289075993611c09d9461229100904940ca659d523140a59c234269231c09d94612291011c09b14612291010cc4094eb4e9101140a31c234269008c822a90936ef008883424aa3eed00888342ca93ead00886442cc74eab510143091693e0d30044441ca64ed53004443a8a646f30184c41156a464f100c47410c552575100c30916a464f100866290e856579228255a00339a50100a3091493e0d100c463a0a44ad51008662a4e442d561140a59c234269100865220c74ed515948200d493e0d0288c408d674e157008665a0244aab0184c4114eb4e911180822a90936ef118102224eaaeed3004e442c464eab1100a3224ca46ef5008265246442ef03a049184c55914510163090ca464f0100a3090ca464f8008663a42452eb100ca82244652ef22ac0a31c234269500827328644af1b4eb15b8c96100200946611c8856d30008262a46442af100c874244552ed008c47328854af11200434a8c546ef20154408d6645d32014c408d674e15010483329253ef10214265240341e500806229109368f0008a408d4645d33004851190756d301142a31c8342d3100ce6115044a971008a619d2442d50080622a50436af03080551c234269000464114e64e9140a543009653d914514265a40341e5508043228e64ef165880551c2342699510255a00339a57308055a0234aa90104642a8e64ef1010c283988552d3a490255a00339a5201cc81856551120104642990756d3000043090c5464f0104a419d4646d300080531c234269,
  0xb566e8180c22848801d534aec48d650088e342cc9a6ab01a0e0119558d330089433acc8a66b71ad410092625502014c119d68a6752280ca5a2674d2371ad000913595b540a50019d76957512250200d672d940090651190756d39ac69ad9c78b080100d02224eaaeed1328a200d243e1612a88200d2835d69c4e9bd1835b8801224a30094645d6b100c5522674d23322501009672d941008a3224ca46ef9a471ad9877a880819d500913595b7b2471acd877a8809ac69bd5c78b080819d200915595b7019d000913595b571a16100946255223140b3a0234aa980917019d2695759a471bd5877a88041a1200955695f780912019d46957701a0e100946255202471acd877a8800094801a12795b500910019d269575100ca2328893ef1100c822a90936ef100883424aa3eed6100e55a668552310088342ca93ead0100c5522674d230004623a888366b1009033ac8936ab12250200d672d951011222a90bb5e7008ce51190b56692019612a8e9a627800d223ae8a3563040c271188552d30388281a4a452ed1328a200d243e1712a88200d2835d705142611c8342d31490a30096645d5bd66c4b89150806322501009672d95142483009453d9675a006114612293101543224cb45e50088e41a0cb4eab01a1200915595af80a57019d46956941a5400957695f12280eb32668552390a90019d669569a005222ac8835e725140b31c23426950054232c893e2710112342eaa3da5000d023aa89356300894332ca93e29001c62005043552000695cdc78b080000714cd877a88050994200d243e1750988200d493e172024a408d4645d640952200d4835d7010ce12990ba6b34d4735ddc78b0809dc695d5c78b0803020271188552d3010cc12aceaa671102064114e64e9704ce98d1835b88000a0471988552d34d8735d5c78b0809d8714d5877a88050284408cc74e1750282611c8342d39dc714d5877a88003844342ca64ea90098a200d243e1500948200d2835d500244408ca645d503ac48184c55112b4c714d5877a880919101009472d97aa4735ddc78b080201ca3090ca4657acce98d9835b8800090a30094645d3201cc30914546572018a3091493e17bcc714d5877a88001a044094e64e970114063a0234aa9001c43090c5465500a083009253d94019101009272d952014e11a0c9a6b79d4714dd877a880950d700910595af0004a71188956276004a811c8a5e670098a200d44464f00144408cc74e1500142611c83429301882b3a0a44aad40a92200d6835cb008869220c75aab008866291095e8f0104e532c68566910146611c8856d32018271a0a44ad52028a408d6645d3,
  0x184c811cab4ea950acc011d489e69030865091095e8f71a150119758d3350a960119279e29b01541224c89de51214c3009674e152281063aa695d230289011a4eaa6edb466a7a055610062594063a0234aa97560061146122d3a3e366a05351006059c48184c55112a01561224c89de583ac620052435542380a65a8244a27]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x19e9f066f4fc352de40330ec018eb501c5bc4366ea61a8b110cc6a90626bc019ddf20839a0067660820e6842f0a5a0f01430b422c8560238288bc413507c0949588444ab42108000f014207004682d7e7c1073440b5f9c041cd200c35441b6ed60cefaf05afcc0286bb0136ed60839a303858781b33180b7508044dc101a7278080008038df400002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0xa31aac60bf202f8d46155e030b98ec459a7ba2d0aac15c6fc0aaf01c55780828c6e11669ce0ae37dc55780a29505c14637d087534448d30221d4e913aeb38743d5c46a71e264f461281708940f5048d3001c878211a9c5889385043a9782075910fa9c587a0dac3a1c381c8da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0x3d0b121e4d000f2a4187978223a061a1dc92a8e817d46439423927f41c18f30c871f06f4e0c384e93190e558c872246f955236afad1917d60d401e86a011e340b0f19e2f58c872a064390a318782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x41bc1a20de0110069e47e32da3e9996)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x92783448cd9421a82011e69e4089b8a464ee122e6e29120f2c86c7d64203d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0x493c0221a53810d29fc9c332c4d996d0226e2067364c8c9e5e19cdc322e6e39300f289796264a83ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (56, 0x2d88a591736188b9afc68db85346fca13c342caebac267e2902786ac98dded8b3bac666dd65336eb199734b4c8bac659dd6531bbd195d758cc5ef6c4f324630ed6d981c8249e3b3e4f3252278ed29595504aca7d6534dbf29674e17c5e94bd0aa25d033e29a6e294b3b84b8079650cdc52d9cd2169c914b3bac44f2fac2c65549193a4c9e39120dafad278e5595d759cacd30255d4e929a6e0951393ca69b8e4f4d932967979460f28a19b884f4dc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0x45cd923bfaea1c59384cdbace7654e93874c0987393c8b9b826fe91b3772761ae9db0da4e887483d23a82469d20f50e6290c6d2d4236878f9080f38d309a87203ad22e6c79afd8ece2c9cc70d5413869f59193a708b9b7e6fe4053772789ae65c4da77e26c057035cc891aa9d108407a469848d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (43, 0x1f6e6910e955219afac4317d694b3a4c333912199cab3d8c892165218a8b5b619b2460cd929213c824333b3e199da541b278a099014f632e278e3eb41b276209a46cf64ed8814b13404bd294d3618ffbac27c5b8529a6bf1f98a40fb22967c5f940cc6858663564a69b1e7ae4e63dbb1d94d3650f1a080534d923d72709e7d750f194e078ca7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 8 94 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x22fc914c8bac48c849c45f921a28154513067c88049c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x11b71d048cd9521a85511e69e0089b8c464ced22e6e31120f3086c8dc4203c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x531827a98c14166a666b259a9592d62a98c145601f0eb189c058c48cac03d715eb9fa198c5a5737e9a8cda69569c1cab4e3a51982228cc10d5ad1387fe677519b4dab39061466d3aab4de83da5872a826e4f1943645cd904cf7c81c593953c9a5c70d50e3869f211933208b9b806fe4043772781ae65c0da77dea9850d35cc879ab2accd54e864203c234c2462a22c914edd98a636a2516e46a96f6cd4c6d48a5bd5f523290a8cda7945b914a104c850011f220126d3f0206970ee522e6c025823612c123c68d55d33f0a22582ba92c15f09e4d2f4e9b5199b759133da029a3db54e39e726dc1313463da9616b84cf7fea585b2528a76a98841249005623f38cd1c7462972d154b0a1911932f92c29249463b04a9b4e251a3212608ca92029848c11d24013891f9c5e8e3a32),
      (15, 0x1516b4d605b54b02d6e5736618666ce833367e8364454132041ec664cf1c77683644041348e9ec9f35029624b19489)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xf599847accbc5b401a2d400e968004eb40028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x1a418c4d1d00067baf53413fd57c9c0cd053a067bafcaf93825a0a73acf75f85d74f7b39bcd175d3d6bb4e7f66f7693316b7196cf96ca291664b25d2eb53c991b808c5908461aa193230f898ce76ac354c15d6a60b1ddebd75a9dec354ef5d6a78b19b2a58b6280c354bf5d6a60313575975a9dcc354ed5ff680b00da8ccb9a5e645d646018272ffb2d5806098bfe8b160150ab0b50fd8304d8be4e335e9d18affb3c9806092c0369f5da74aaed39ad806090bfecaa5f271b2f4e8c1798e0ebb4e995d6a6aaeb5351721ea8b90f565c026fae013856f0f0eb78786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (92, 0x75173d3a8a191e097a6f04b1e7a83cdbd41e75d45ce0f050437a85e53672cb9d45ceef368306ce823bca304de514e6d9cbe575173ab6726e1d45cfcea28667a28013cda22db39fdcf28a726ce5733a8b9f1da28b6f167d3768a293c0a8b1da28b4efe91875173c3bb4fe9d45cecea2e7f768a5d3a8a19d8b54b8ec684d75aa16ba8b9f5d348c4e9a46473532737ccd19c26692e82e8273b455b7ccd25c2668ce6aade73556e39aab81c1d0e8e2286c7099a439607e1cb03f4e5818d6e8158374094db604a6df334572108138d7279c450d4e1334a2aea16383a139be555ade019a6f00ce36c0abdba04aadc04c96d812936ba481ae38fcd9aa426d748e35c7201b34f36d71ca36c153a35c7295ac4e84d500fc6a807fb50122da6161cd30b0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x1f02cbaf816017bcfcabe05879f02cc0f816137d0f32be059b9f32c32f996617c0af6bde7e49ec5cecf62e72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (72, 0x6906a74332fb219966b0d65605f26bec43c96e1fb712be4d8582eb02c3f6e1e19548f0d6b1e86b58e43bc7ed769cfb0d6b1b662d6d432a4ee1952790b3e96865489432a44e167d2acb67d06514b9b2592edfdac22c8dbaa7f6b05b2370198b210f0af3c56462683230f918ce79b095d827f6b09c23778e0ff048fed60f83fc12c1fe08dfdac1afed610832f0e3fb58298cd9dcc5b14382eb06417584a0bac1d05d6097f6b07413dc2209ee0efed60c7f6b04c0d349d769d2f023d34811edbc033b5203e1fb00cf237fbb663fb5821fba9c2fdd4e07e02813f01401f78cfefbc67e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2284
