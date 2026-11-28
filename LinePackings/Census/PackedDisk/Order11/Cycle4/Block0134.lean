module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0134

private def images : List Nat := [
  0x1194889477c91034aad009e85123371009a99ab188803310a9c5f411804651d14ae62200cc42a917c8460119074d2ba9802551848a66e3004a9308f4c68812a5430184740c01326e2257580004548c2821cc819b59880e22915718049c5891adc022a861490d8080665104929f0a99d38880c22902200ce531338d0c01228c245537266c20234129e7100ce8a8896524600912611ea8d04601190726ab940ceacc4061148100ce9a88964686009537112cac04a956202258e30048848c05118e019d38880c2290001152309a8838460114e64669a88803310a8d1f2100cca208f54a02019944122a7c8c01220c2494fa0806751449b131610024515279e2c01154309e89420244a860288c708c02310e9d5708cd84026a672c70408049514f3b40810090929e768804549c6a313111804551927a626009126128a8b844019885524f808066510492a0e008ce991158354c0115430a48838460114e652299824a201f0121a732880152486be3301154309a883aa022a423458e44404550c2921cca89109180a231d401152309a883a8022a461410e6020811ab372cada8910980cb7308651002a49106be4022a823458e4094401a546452fa808a9204c33a02a38c05cc8c8a454618119114f4898401a545c52f31002439945466620048a324a7c4c81009582a4f6d44884c807198a11006649514beb320048a320a3be4243ea4040cc528488d480919cc1180474a095b68600912839446563571009999ab188c023910aadb290910a900b3399212215201c66284601192825cba41c6012b36246b5008ea2050336407526b118ad820ce856620308a401c4654465c2488cd2403e82534e284aab0192e6100233aaa23510918025560e491920008c9a04b33a061008a742486d44601188855cb9008a954c26a20e820402564a79db1a30804ccce58d4244aa4034d0700046490271970110066411253ea011994511c88480233a8a2410d9088033a4aa3131951840262672c623008aa3a4c4c40400912641477c68a201f2121a71225578091530c022a5530a0873194510119090f3820e64c46aaca8a494403e02434ea01194409c68494244aa4040ce6000454902619d0009109900e33146510029d10d7c5e0232a812cd093c48954808198a7808aa204c34253121f520206628ca20051a224d7d00464d02599d09008ca204e32e0251006ac9914be4022a88130ce84c48850807198a,
  0x268142a023d4c3540484902619ca011c234e8c8a560248c28d10e6ac8080913aa9e768910202b23316f01153a984d441c684ead009e851048856460288c7204022a543bdb001194988cb74110408049d54f3b4045522234d8e4008a7d10261a12121f5990103314023293409667404885664038cc5008a95102619d0a808a9184d441d50115230a0873260232a232dd04400244984a28ef8808aa08d36390682040ac88a7b4137184baa20d28aae3017323229130c02468a93d20a308a9c5e71a4c810092a2a2f6d004544469b1c8138c024e8c8a5662004862a547c408119d285565688803324aa452f5008c988d574110a49027a80461c44019ca652698cccea444061148051446466e48ce620048a2a126bcc81009092a8f681023424d595f411006729934c68d342b3101c4521a244a860288e80806651448a5f2aa0402424a79db3342ad009e85129161009999cb1c8d06d44071148018486c2455d5ceaa46b849a6012467b6a20408a4468e2013333563]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 6, 4, 2, 0, 1, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 6, 4, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 2, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 6, 6, 4, 2, 0, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x4053f42029d21520cb098bc183c4ecc1e27720f1375078ad303c5538202b560f15b3080aa804056a8202b0a0f14b4078a4003c4fac1e2aec0f15bd078a9600c25b41825ce0309ad0184c2800394c001c1a0b1f90048b7380c3790061b76030d65038bcb8102ca4061ee6000ede0007ae8003cc40624a403123301888580c3ef4001d70000d0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 6, 4, 2, 0, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xe8e6416d11b078c9e01d42152cadf0869097cb2b7e4595bf30d21290687168b2b7ee595bf82ba8b30f8b1947c58cc3e2c6b2a8cd013d54ac3486722715870d219014929a0a29b284f54db27aa6e0902ca078b03c4c1c870d218a85802309619544956e42006a111c093c8e02121d61c40ea13d910f98478b4503c5a2721a02d0f168a878b4583c5a2b1e2d1490034e03ac35c3c5a1c1e2d110f8c4d478b4361d425e0ea1288e945a8061b961d1c670e8e2c86401c072022c360f3f1a85820cc34c060b3e42e598c172cc80b4321c560468292e2b1497150a4b8c0525c5e27158211a5798750ee83e4f6e1f27b80f93dc87c9ed83e4f8a1f27c60f93e387c9f1048160a234af50f93de87c9f28424a621f27bc0ea1c707c9eec3e4f920310d90e8e8d0687328320136160071),
      (17, 0x1d62760ea1b780c436c3a39f05c10872f1aa687508c4061b985e18260e8e210698a443487201a1d1c2e08730f1790878bc821d435a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (66, 0x3a6de40f13de0e8c88840508c1e2a3e1d36bc0789af07463503a31566e20470e9b6f83c4f5c3a31f21014220d1b67068638c2028421d36ab0e8c5f8a4a7a83a31ba0f14150d0c429b495903a31221d18840e9b49074da283a6dac2929eb1494f683c4f643a31d80f140f0e8c71040509420284868672c0e9c630746834d4261c1d5861343395074e3083a340a6749053134e2074e2f03ab0b61d38be3292838756164c4d1966148d40c800d8d830bc6a147e29225314912908d22283a71861f215b0f90ae07c85743e42b4190020)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x4053c0264ddc1317840789bb04056401e2aee0f15be078a969c03880f04a980916e80186b49c03d3c061f7e700ece080a7704c9bb4262f041d18970789bb9d4987420294e10158f0e9b6b83c52081e27da1d18f0078abc84050981e2a5c5c10112f1acd978616cee676c1d42610186f287471b4bc2fc4752b282f1a8817047fcee675e233db801891a00c44303a3a465c1088078a5b178d668e01c58700e2b0492f28249790122dcc0916e52f0bf080c35a0061ace752f313915e09704218e01daa700ed4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 6, 4, 2, 0, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 6, 4, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 6, 4, 2, 0, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x3096e06097600c26b806130c7f09660609769fc26a4fe1302000e6200070f02c8174122dc8030dbc3f86d300c35980e2f300b28b50007a580c3ef8fe1efe000ecc00068d81c5e44fa35147b0ac7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 4, 2, 0, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x430d3525c81f52e41881520d04b90fc85488e12841a0830b974985c3a0c2d19203f268c20c441855b2287e351e47368c21f946103ea287de91234d4891a68430d342147de90a3f1a0b1f9340055b2002d1900172e040b874185cc20c2d1d00168e800b98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 5 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (94, 0x138584cde39586e0e50ad0c659666af6db33554e16053660fc5a07d96d03a036a9563270b00d5cc05cd03d2e6b1cbcb54ab35686312d33f1b5732cc16571a9667d16595c69681f662cce78cb2b908b33e8a2cae41b40f4c59c7aea595c8b599b021657224b2b9143e2ad15616952b0b4a47c55a63e2ad25616958f8ab709eaa4e27154066c1fb32d936d7c1df03c58201e2c0e8f1607d92075cc6038462014bb0c59255404e6c012465f05852f041147c5e30bb28185c2c992dcbc5d68631cb43183599b01ac565a15cb622ac300f4d887faa80b055219a8a70ad4529608270b050525c24292e1114970d8a4b864525c34292e18138a9ea883e094014d09f0eb10f93c607c9e483e4f2c1f278b4e160f07c9e403e4f281f27910f93ca87c9e293621fa990280)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4e1cc6354d25168823afa69f57c0b372f82bd17c1262f31c806200dc3dc69045244922922471491240a489185244de9c22331491370a489b44e2a78f4158150052ca80239538524429220c798e3f3a0063de2aa129c221f76c12539924b5664760ef544a4e110e2b980b1cc9246d637ce77aa26b2d92dddb048ee6492c1e2f1f8f178f95cc05a3c64ee4e1103270823c9eaa6827153b75c701b2d93697c133c3c58226b2bf38f1608592041ec401e35f049631006d8525b3e9c22231496cf0a4b6744e2a74a008e24e11063a00638b2c930b3249a2cb24bb9924bd664752ce5b5259924cab980d1cc9248ce3b47672dab39562edcab174e6492e72ac58b9562c1cab15ee558ae71244bb8921f57818a8c901fa1496d32cc9260525b4a292da4138a9bb803078525244c90206),
      (86, 0x13853a49c39f486a5762d105aa3294dd163e7b4e14eb270e7cd38537b1451074e1cf3c352badaa6a38b441635733383cd0a56203ed22929c61494e2b89287e28a2311352932caf06c4d40e4b2bc190a5a2e8810108a4a7585253aaac2d2c1f156eab0b4a21c55dd0d4ade86a56ec2968d614b476ac30105a20b6ad10599764af02e598e5b978aa70a76452539a2929d91494ee8a4a7305253b02929dc4e1cfc0a4a72db65bd69c293a82bd88c214f85387336d527464e149c3e9a5620ca6f8d5392f6a93a42d0c218cea7f4fa69de78aa8ca7088c60af6b302542e4e11dfbbd516938445efa695a7ea9cc358df3ddea8b8cb64b882bdb340950b600d2090069037d34adbf993cd38523efd5392)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (79, 0x250e87a1a959c942c514a11e225088dd28419f310bd4480fc923c8e711843ee8c207b450fbc1e09524f04a9478254b9885ebc4d4a161a95a2b44c194a1d0ecd508692858a09423c389929ea5088da264a69323c415a20ba250833a264a5d271b7d9885e9a70a7753873f8901f9189929cacc8e9d66467eb323245991bacbcdfce406f32b3349d901bcacb4b0cd666af52b1b27940596c9c6dfd38586d243832910d642cc8e9966467cb323235991ba23c8e791e473a8c21f64610faa3081e91840f28a1f77450fbb2cce4de406f9ab3349c479c91478c48a406f991e31234614ada30a56a344eab1a2c228d147d474a0d63458771a2900)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x4dc2dfe6e1703370b8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x230830e7e17488a1f8ca310594fc2e9e883f093c21ad4610fc23081f1143ef28f23044791acd0c6ddd0a406e8520550590312149fd01651e80b28fda0935dcfc2eba7850413c28219c8d4c1ec2a9e743615391a9c9c8d4f1f46a24f615827b0ac4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 4, 2, 0, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 4, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 6, 4, 2, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xa889d2544557a9c25df4909b5a484c8d2425e69212d74e12eea484d652426129212c34e12f0a484d45242602941ea14a0e64a48796d243ac2941c43490d88a486835283996941c454d25e0a68b7052436b2921b2d490d1aa507a8d243e1a921e8d490ec7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 5, 6, 6, 6, 4, 2, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x2ae368f5e3a1baea57cd78b106a6174b530bb3ab8da7900e60aae369040397eaea576900a44080477240222720105bd4c2e98483f07571b46201cc35752b7c80522e4023bd2011159008306a61746241f89ad91cd10087c08040e8241f72a985de55c6d42b06df5571b49aa1388d509c42a84e2f530baa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 6, 6, 4, 2, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 6, 4, 2, 0, 1, 1, 0] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 6, 4, 2, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 6, 4, 2, 0, 1, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 2, 0, 1, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 1, 1, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 1, 0] 7 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0xb589a45a433a2ce1721670b8cb205bb59029eac42691600ce8)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0134
