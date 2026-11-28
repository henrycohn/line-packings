module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0997

private def images : List Nat := [
  0x2022ab4df548ced348801218fb4555901f4309b6444ab5098401a77755310390234255595b7059845466f38d357198400a7455a29059c4626071aeb204dc4654c35de081208033955b4d917ca37a28e023123120803418bacdd6502ac23a7748cf1ac1f7928e0231231ae09bc9d43008cbc975838602312758e174ba4c200d4b026a2323548cef64c047544bbc0c804184726cb19e74b8dd54b20a200d2009845523779d3341942012566468f5440464c55b38c804c467548dbc10a120c0229d7a45933408012197a3d5314080339559a596ac173b3860231270098455a7479e29019020121453e4d1214401a93646cf0120811ab672e6d121c6012f164eab011c6122d56ae71338801219795151340801218fa5953339020125155a8d1208033957acd91011023428bbb64f120c023213addcb2022ab3e6d38d353384022a16a490d2026ab458f38d356554400a32459e72018ab466f38d3510248a5e076956e95e88101ec22a27ab80464cd1b284833902012165524d8188012197a3d5301a88129ecb4e251298401a7075ea985573b386023127121c6012b66466b012ce626071aeb2128c023a554de0d00a06436cf2aeb380246122f4795ab6580474c4bac0c87a2ca10270232a7b300474c4bac0c81028a232f349e2f6dd759406023927102ca2328999e2f5010234a97695f101ab095dc558d2c34002449d7a288c5088033a969a5910194245091bcd8e128c023913b560da22ca1022e232675088034197aa5d3010c244197aadd30094444a9769df10010234255595af128c0232134d5d700a06436cf2ae743026e232b148d771024a232f149df540a060125572eed40a06012f372ead70206122b769573102ca2328989df2809c6012b66266b4194201293646cf1388033117a49500504664493b390a0584674c8dac10a5500464453b38c85300474c55b40c8919020129153ecd1540674d11b308a1200685553b388c61880122cfa45531388033111b51527540464cd1b284832080129d1b4d9514080339499d99400984559c79a6b0120c0229d1b4d95019020125153e8d33040229d7a4910618801229693d511208033953b4594128c023113b55d07d637928e023123819020125653e8d1400675513b308a010c2441959add61020822ab779db3001c61227569571139860127455a296d2c81022e22a67101c664eb1495770304674c95bc10a0314400a32451e7a36c81022e22a67b314400a32451e76394400a7445a277018454eb138d37ab14400a32459e7001845466f38d350304674c95b410a038468548dbc90a04a88101ec22a27a4ac8101ec22a27bca88101ec22a27,
  0x5480465051b38c848dd5bc1923008a64eae20122342ebb466c2012233aab202ae64ef138d2b2026cb46af38d2b936d4409e60115181880129d4b4d89a010234257595afa0880339569a591a2acc2022233a69bcab0409a0339651020675e49595b4012cc9a5c71aeb01020675d15595b21010675613595b700a46a36055a6ee4c6cc2026233aab638048544bbc8c883804658d3a28488a6cc2026233aab8a68c202e612a4f12006859559b88c9a6cc2022612a8f0268c2022612a4f9c6cc2012233aab9c6ac2012233aeba3eca2022233269bbe8a20222332690304675893ac10a8beca20262332a9a3e4a202e61220dbb65040a860114fbbe4a202a61220dbb692409e601151bc68a201e61224dbca8a201e2332295300475853ac0c814806855574b88c5440465853ab8c8b028a12232695e734802451d78a88c058c24360f2ae559b2ce20122342ab8d2cc2012233a6b7d2ca20222332694b2ce20262342ab4d2cc2022233a6b74c04658d1a28484bacc2026612a914cecc2022612a8f029c464eb138d379b2ae20122342eb8da6c2012233aab7c68a202e61224d7b69240ac6011517b6d440a260115314c0675911a308a120c023214b4dcbb468a201e61224d0110233a56aae0d9b2ca202261228f8ceca201e61228d03692409e6011510468a201e61224da4aca201e2332291388033116a49503388012190951568369240ac60114f55004658519b8c855112bbc456c0c03304022a167d11245212bb4455b8c061880122d093d548aacc2026233aa9819020124c53e97809c6012ca6267525592bc4095b8c29010233a15595b7a89c6012ca626338b28a202e61224f33040229d6a49109c6b671960121a522996a44099b8c29ae9671a22011899aed571a2201189a324a202e61220f0304675093b410a1214401a566468f50acc2027033aa932080129d7a459341a8a102ee23271331020125153e97129c6012d4626336194400ad2451f1331020121453e5733102012565468f80ace302aa2326964c047584bac0c86194400ad044a8f81a48102ec22a8f0110233a179adb52026cb562b48cef]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 5, 4, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 4, 1, 0, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 5, 4, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 5, 4, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xf8b5a0f8b580f8b7d0e40e806b7bc0e40dd06b7bf0d884106b7bd0a3ed509b53d0a3ed70a3eda09b53e0a3ed20a3ed308c50f07bf100a3ee709b5480a3ee50a3ee609b5440c87340a3ee20a3eeb09b5400a3ee9038ef209b5490b82f50a3ee009b5460a3ede0a3edf09b542038eef08c51007bf2306b6830581dc011df3001ba1011df8011dfc001ba9001bc9011de5001b7b011de3011de4001b7a04872f011ddd011ddc001b89011dea038ef1001b83020152011e04001b92011e02011e03001b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (73, 0x142e1426c6bb26c6a825d4dc142e171f63d11f63ca2fe9ca1f68ec1f68e82ee98f142e192d22622d22632c4b972ba5222a68db142e1b2439b22439b419129a22536f219bb81746f926c6e025d4bb16c5c62a6fb22437b72907440487802885a1278771038c5426c6bc26c68226c6a926c67c25d4d025d4e82439b619129d230d92130f2c225371219bc01ee3d01746bc1d4bfb200af61f63c91f63c71f63cc1ee8eb1d2a701cd15d16c5f01b8a0d1a02a2038c5019129315465318938817464a154f8a154f8b16c5fb154f8d14284f130f291206af110690100177)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x1f68e32a6717142dfb33cc4e15534414282a1553433251e82d22652d226431e31f2ba5302a6826142dfd30455f2ba52e155348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0x44e7e343725d48d7cf47dc5a40f0ca37566444e7dc465245456aba456abb44e7e13ed74343726042e7e441525b3ed63440f0c226c59225d3393865501f63f638654138652f38654338655225d32b38652b3f59283ed70438654c3d55c53cbbd022536d3b47cb1f63f43ae0de39d36538654537563b038eee36082835880a3481cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x6009ed5f86935c959a5b9d275c95a45b9d2c5a2fc75ea0565b9d255b9d2a5a2fc55c95a05d1ef05c959b5b9d285c95a75b9d2d5a2fdd1720965933db59301458af0d5525b253b7b453b7c253b7af5525b353b7b553b7b153b7b957b2db53b7c453b7ae53b7b05697ca5525b154ac1e53b7c352a426501bed501beb501bec501be0501bfa501bf8501be3511b56501bfe501bf94f693049c5834e150b4da8384ae2bf4c612a4b47374ae2be49c64f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 6 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x33cc626962c41419c11f69596962a62bc7a12bc7a21f695b33ab851f69412bc8d01f69461f693f2bc8ce69630568c7311d4e921d31e52bc7952bc79668c72d1f64221f694a1f69442bc8c8678796200af4038e88230d976688be49a07f65ae076425f763e2c162cc1c6100e8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (50, 0x6defeb7553611eed576defd77245a07245a16f5fff75535c6e34f733ab396defec6defea75535e75535f7467b06defdd6b34fe6b34e41d31e26e34b56b34ad1eee0a7360016defd86defd4678b22200ad4678e2772459f6425ff6ac5946dedce71e1bd3865d070e49b6f60546f60436e3f346e3f356dedcf6dedcd6dedcc6c6ac938658f6b36216b35ff386597386568678e026ac589)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 6 55 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x5a2fdb819ee87622da8010fe7f0cad501bd44e16187eb8061eed707c4a9b65a81f72459972459a7d61d07ba2927c26987aa43f7c269f71e1c565a82063e32e65ade763e32c63e32d63e32b1eeaa81eea8b7ba29a7ba29579e93e6def6e7aa4407aa43e79e9586def6b6def6878eb5133ab516def6f6def676c6aca1d4d321d4e911d31e368d04477e4231eebf46def6c678afa200ad5678e1f76202965ade864260063e33163e330)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x8713b88ce732889b728b6a567ba2998a2de1899ed188ab0c7aa44188ae0e8713bf63e6e083960985b17e7ba28e83a03a83a0328220a0861bdd85aa3484e7328396108220b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 5, 4, 1, 0, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x8e05ea8d2824899ef18d2a25)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 5, 4, 1, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 5, 4, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0x9b2deea1c60ba053f99b2df09c28249f19dd9e2a259d93c59c2dd19c2df09c2dcf9c2dee9c2df59b28249aa2d69aa2ef9aa2f09aa2f1999303979ef2989efd989efe979ef196a2f196a2b396a2d696a2f096a2c0909ef29512a6941ef19393c8929edb929eda919efe929ed9919efd909ef18f8747)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xa3966aa3966da21637)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x6e34eb9f268b9c2e999c2e9896a276a4073f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc41922038eb4c41923a70136ab9648c39546ab9646ab9647c39544b90663a50622c205e1a50620a50621c205e047dc67b25e24b14ea4b14eb4b25e28b14ecdb25e20b25e22b14ea2b14eb1c1d208b74551b5f118b4e314b5f05ab4e2b3c057acba4abeb25bfdb14c09b25bfeb14c0ab25e2bb14eb09c105bb90b5f9c105db90b619c105ab90b5ebfc664b66353bee572bdbc6ab25bfbb25bfcbc42ec9c104a9c104c9c1049bb5af6ba4abfb25bffb14c0b9c1063b90b849c1062b90b83b853f9b7460bb667fab5f098b4e2c7b25e21b25e1fb3d7b1b25e25b14ea5b14eb5b14eb8af25e6b094edae3601a89cdcaf25e5ae35ffae3fcaae3fcca89a39038e62038e61ad0d8cac8e64ab95f8aa951da9bcb5a897cfa70214a6810c8f86fea5064f),
      (96, 0xb9097eb90a03b90980b9097db90a07b90a02b4e4bfd54ab9d54893d54960cfe57fd66253cfe57b07c2d507c2cfd54f9f07bf0cd54fbe07b4ebd3711607bf08d4f37707bf12d36de5d2459cd1e329d245a4d245a8d245a6d245a3d245a7c98719c1d2b8c1d2aad1e326d0533b038eb7cfe499ce8478cd4e58cd4e5dcc4f64cc4f65cc4f68038eafcd517607bf31cd517707b4f4cc51b407bf03cc51b507bf1dcc51b6cc51b807b4edcc51dc07bf25cc51dd0581dec80b48cb0837ca07cfcb0835cb0836ca07cec98723c80c83c80c7dc80c99c80c91c80c85c80c7fc80c82c80c7cc80c9bc80c98c80c90b09565b094f7b09557a89cf1a89ceea89d16a89a5ec59215b0993cc61233c59213c79233c61234c592128f870eb09922b09920b0993b),
      (96, 0x48de68bdbf8fbb5ae33b4771b25bd5b25bd7b25bd6b25bd8b25bd937569e47dc59b25de8375661b25de64652599c0f8f9c0f9c9c0fa59c0f919c0f9e9c0f8e9c0f9b9c0fa79c0fa4b852ca3eead1456ad0c057abb25bdab25bdbb25deb9c0fad9c0faf9c0fac3b224cdea3d49c0fb59c0fb4dd22d644e75a3ed742b5f08b42e75e4152473ed633b25de9af25e4af25e1af25e3ae35fdae35f8ae35fbae35f6ae35faaf25e0ae35f4ae3fc9ae3fc5ae3fc7ae3fc8c42552c42549c4254ac42555c4254ec42556c4254fc42550038eab3608253588093481ccdc0daddc0db5db8db6dc0dabdb8db3dc0dacdb8db4db8db58f870cd54664d54692b4e353dacf62b4e391d9d071ba4aadba4aaed8c936b14befb14bf0b14bf2d7c56db14e750d8843),
      (45, 0x5933d5593011e01a245525d8e6c561d245c4e6c5395525d9b6631357b2cecfe4d854bca854bcaf5697d45525d754ac22e5c27e52a42acb0a16cb0a14cb0a15c7922ac79228c79229b09917c41928c4192bc41925c4192ce45e2ee45e39e34ebce2c4b0e1b176e02990e02991ab95c3a1c551b85208b8523eb66314d3711844e75cb5f06edfea61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0997
