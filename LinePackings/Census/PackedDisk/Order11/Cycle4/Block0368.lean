module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0368

private def images : List Nat := [
  0x9c5c4055266ac6033ab320a2c522b1510127890d38048954868a98e22a71a0188119c81008aa48ef6c28810091928ef6a880121f469e3335142046444bda6928408d4897b6a0122043494c75402548868a58e910024298f3c682a30c09448a7a453598148918f4d40674c828b14814080355cd5a66271006acdab4c44e200d5641699898401ab372d311308034e2baa5e2718049d5914ae149204a7808c3998400a9353e299004aa10d14b1d1226740314233a20232823494871942012924c5ed330801522a93d2c9a480a444a79cc81009282a8f6b26e202a93416311006731534c684652697017030a3471013499ab1c66e202a93356311006629148be423008c742695d5c0232823494884c898d00c508ce61133a01ca11a02011943226b74044019cc52671a4c8a8d00c408ce8cd840552672c661008a441f26d4460118e826ab90806750888b15200910a9893731538b080aa4ce58d8454e80720468008a8c80c408ce04524049e2534e2200cc522927c04e200d562d338898401a745a62f130803554e4ce22510069d1898bcc40090a63e349c48ca4c0a718483204024a0a7d5a2718049c189aad820114835250718801214c93e91138c0246ac4cd6261804a39519a44c300949a9f14c48aa480c408ce130c0251c98cd6261804a4d2f8ac4c300948aa4f498024488e8a9940388c4d6035c8d423233029c612133610148894f398025488e8a594018486ca055d5d2408048d1477b5840090aa3cf199840229107b65589193a814e3090c23a7502a061220033aa414d8a408c0231d04aeb2a91938a80f408cfa49025440461c44019cc54e344088033148a3e50100cea111262a159288083c4869c403328474948818024408e9299411804639155c2423008a63a299d412510107890d3d04022906941cc3288014a886be22a38c08cc8c4ae245526c025c611a0810255229ed349020520453da651002951106be00122443514c7194400a12436af1388034d8b4c682610068d1697c8d0408127115468a8c301f32262b1308034d4e4c682510068c9897d63571013499ab1b28e20269341637008ca1a0a122519a480a3c4a69e3461013499cb180468548c7a152110067291464649a30809444a79e34510127890d3b28a20251121e7110067291464a149288083c4869c440198874950a8046650927215092a8813220238f4928808304879c0233a846410a919020120e54aad]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14720 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 4, 1, 0, 1, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14721 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 6, 7, 4, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14722 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 6, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14723 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 4, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14724 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 7, 7, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14725 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 7, 7, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (16, 0x1581aa15816d11485a1320e41148621148630e384f0d1fda0d1fd90a09b7090a32030e78065426054815030e75002622)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14726 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 7, 7, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (21, 0x1581e2226940132251163b680d21590d2158030e62206a851583431a5fac1d552a1e82581d54da1d54d91a58431912ec132e2916431e0d27b50d27b4030f4b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14727 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 7, 7, 4, 1, 0, 1, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14728 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14729 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 7, 4, 1, 0, 1, 0, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14730 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 4, 7, 7, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14731 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 4, 7, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14732 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 7, 7, 4, 1, 0, 1, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14733 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 7, 7, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14734 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 7, 7, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14735 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (12, 0x2a2136311f59311f5b2e1ef82c16b02c16b1291f272a2581291f45261aa5240a93240a94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14736 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (27, 0x3623233f20793f207a36233e3f21f53f21f63328fa402835332c2236349c3f295a3f295b3327553d37cd3b31233d37cc3623a638239d38239e3639373b3122383922362374351f76351f77332900332c3b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14737 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (77, 0x6d624c6d62401581a95a60826d62321581a6713c146d61ea6d61ce5d787515816c6b8183603eea5941a55941a66d585f1581ac6d585e6f78d16955766d585c5d6faa1581726b81846956715d6fa966744c63368d643af9643afa63369a60309c332dd55f684b5f683e5d6f475a63e959611f5961205663bf158169332eb41148545448555448541148535243055243121320de1320dd1320ef1320ee0d1f9c4d1f975010b950120b0d1fcd4e1a770d20044e198c4d1ffa132094332ec311487c13208e11487e1320921320934a0b714927e6471b194301964301a2450ded450df143019f43019e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14738 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14739 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14740 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (41, 0x92490890264b90264c921efe90173f901740822f4c332c2c8e1d9b8c0ffa8c0ffb822f428961ab8b315e8961c1332c2d863525863527853b427f37c07f37c3822f44113c98812aea113c947f396c7f396f7b0a037b0a047d14937b11eb7b11ec782a35782a3400257a00257b77200f751f4f751f50730935730936)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14741 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0xb869c1b8699cb869c013224513224413226c13226bb613cfb6146b0d214b4e1a700d21974e198a4d218e13220b13220513220913220a4301c6b51c3bb51c3c4301d04301cfb054fdb281f5b054fe6f78cf69555eb054fcae5744a66084a66085695650ae5743a663eeae5616ae573ca660861a5fa7a65fe3a65fe4a038c7a01a109e2a2eae561cae562a1a58461a5848970523970522132d9c132d9b0d270a4e1989ad2575132921430267430266a8321faa6208a83226a83221aa42daa83225a83220158341a83227a832221582e3a43cbea83224a8321e9a4e13a66087a66088a43e1ca341e4a341e5a043bea01d529e2bb59c58629a45849a45831a58411a58449802e99802e8970519132e10132e0f940e19940e5f0d278d4e1a7243027d),
      (61, 0x5a63c73329d7c06bcac06c6d114a1cbe3e9ebe3eb0713a7ea65e1ba65fe5a65fe6a65ca2a662aca663f0a662aba663ef1329c41329b71329c21329c31329c11329c0332e1d1581e01581de1581dd5a607c1581d31581d2713bceb868fcb86951b86952b86985b869867149e266537966537b1581f11581f06f78d36f78d269556bb86955b86956b86987b86988695663b8699fb869c3bd67a0b86957b86989ba693f713a53332da8b868fdb86953b869545a63c6b8699d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14742 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14743 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14744 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (78, 0xe0601ad1818bd1818ce05853dc6983dc6984332c21cf54a8d86089d8608ade5429dc4996dc4997da53d5d840ffd84100782dafd625b6d625b7332c3ac555d4c85564c85565c555b4c555e7c555e6c555dec5560ac55604c55609c55603113c96332c20113bc0113c9c113c9b113bbc113bbf113bbb113bbed538b9d538ba113bf6113bf5782db4782db2d5386f782e7e782e7dd23834cc5536c55541112db1112db0cc5541c55536cc5546cc5547d18266c55546cf549f112db3cc553b112daeca814c112dad782db3c8549f782db0782db1782dad782daec7814cc5553b332c38332c37c22c37c22c38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14745 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14746 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (31, 0x332754ee5480ec547dec547eeb272de954a6e73688e736903621bc3821b03821b1362758382734382735362188352032352033362bcbe50901e50912e5090fe5090ee3169ce316abe316aae50aaae50aa5e50aa4e31697e316a0e3169f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14747 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 4, 1, 0, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14748 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14749 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 6, 7, 7, 7, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (27, 0xfc6019fe699efe69c24d218ff9292d9c584d9c58649c58739c5fe29c62a99c63ecfc58529c62aa9c63ed4d2700fb291dfb291cfb291bf92af3f63088f63087f436f8f23a65f1309af130984d1f984d1ffb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14750 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 7, 7, 7, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14751 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 7, 4, 1, 0, 1, 0, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14752 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 7, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14753 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 7, 4, 1, 0, 1, 0, 1] 7 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14754 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 4, 1, 0, 1, 0, 1] 8 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14755 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 1, 0, 1, 0, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14756 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14757 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14758 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14759 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0368
