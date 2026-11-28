module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2110

private def images : List Nat := [
  0x9c6a118b85a69059942184f9291033ad5800456c90a122d2800c55d5cc7188064ec812a9165004359d2509107300435a14509124ceaeb8d60341a5342d5700834cd8a8da8a91de0121a512154600879d9d00128a909077ddb0009c6a918b85d338cc04151567190d9c404359d45090d9c404355d65090d2018a9baa8b44e364d561100fa20d0202ca8b268a3ce350ab6600879a5d0009c4a9a13626ebb31541100f920d064c04151568190f6395611011a20d20304a3120fa2257702a99918b19e36901b779a8359628bc404149547190d756d3600833c548a4404149567190d012f1a09493be4d9b2caa1e20121e59b2cea8d203416512a88900c56de0e122d5800c55cdcc756173100d9204a81ad5700834cd8a201d362ac33c68820191b2a833be480104a33a176a2553020d9090b2be961010d91a0f2aeb6a32f1900833bd482315604dd4408d09a6cea8d60341a540a57800c55d5ccabad3600833c548726d0a8d60349a520193b09493c68f1200654a967119101046532978224fb468a91de0121a574004356565090d40a97518119b08e7580434e145090d34002756d251189a2a571100f6a0d064ecaa1e20121e5008ce9228cbc1650119632853ab9108cecaa1de0121a5bc68a91de0121a5019d6220538b154a46ca91de0121a5008d0221559b9961008c41a517aa970468a91de0121a59b2f1a00833bd4864ecea8d20341659c6cca8d2033965bc68c98d20339652028a909076de0e12006552d37119140a92500878d98e2014ca09077da50342d5708099b08a12257800c55d5cc12a97400c56ca0e01154608c99d9d075a153100d9204a100d042ac57ca8c008d0611499bad4552571100d820ce12257500878d18e50912b00878d18e011d63284dac112032972184f929101225751811a308eb38c08d66a2312383a573100da204a01848241d3b2995532971100f920d002a551100d820ce00912500878d18e71ad5800456c90a3400275a92511892028c708c99da0b50a96400c56ca0e40a54800c55ddcc50a97400c56ca0e20194708c99da0ba2a571100d820ce7400435a545090d0114263ad24522701142a32d0449e7aba173100d9204a100d27118bbc2a912a544100dbc0ce22ad4608099b8d0102069110b75a8d011cc32855b4112032962184f92910142574180fa288c1229251811b308e8180274ad4511898380435a545090d91a0ea00456d90a81ace900456d10a231d30595581848019d022053b315440a8a900c56de0e00a48800c55d5cc01848241d7a29930104a331d792215532961100f920d01014441a5165a8f1010491a0f552ed03a153100d9204a,
  0x120e908c95de8d856573100d7a04a65954110117a0d2231d6051538184875669b00833c58a0120e32855bc90d81802756c851193011cc808c9ada4ba2142646c6011d39d9541100f6a0d04b88064ea612ad14b88064ec612a919b080726a2342eb01193b09493c68f9b080b262612a8fab8806266612ad174080626a612ad3100ce9228cbc165b3080a262612a4fb38806266612a91a3080546e61224f53080a46e61224fa288093ee61220db3080546861224fa490253ec601191202cc9c546755238380435e4c50914202ce64d4685523b4d541100f6a0d09d4041594e8190d8d14264ec6011c9012f3a09493c5edacc0435e0c5090f65556110117a0d2a4942646c6011c99daa7729834c08001206bbaa893563122ed900c55d60eb4c041514e8190d01296518538bd0d65aa9700871ae12012f3708c9aae0d01890609499bad4201899bac71aeb081aed900457d10ab3a69a00833c58ab42a9700833cd8a0104a359d26a21591ad58080b4b88c201d3609493c6d40104a33a146a25740a8d900c55de0ebc2a9700833cd8a0188c8524abb92381ad5708099b08a95e0672ea201189201cc808c9ada4b20193708c9ada0b95142646c6011c912006552d0711930104653992a22d1201cc808c95de5401046532d09228f71215031579184840ad4518119b08e12806652d2811c91200495a8c71a0b858043564c5090f655c4826e201a4b2020e908c95de8d0188c8524ab3923201d5808c95de4d01206732a895d63008d042a8ebc9a5ac2573100d7a04a011c6ab26885d63b3154110117a0d2b5267729834c08023a1503157918481008e519138b29753297110117a0d2011d6131558191202a551100f6a0d00004a3120f6a255611d305955818489b2a9b80871add0b3269a80871add01280665e92811c920194140d69290f8480435e8c5090f2020e32855bc90d201d632853ac10d9400435e8c5090f01848259d2a29910104a35992821d500948240d4b31d3b32a9700871ae1248eb7831c55c8c048ed5831c55c8c0644041515671912b0ea9831c55c8c0b81848d66853ce315d12500878d18e15248800c55ddcca8ee9831c55c8c004d962184fa29108b0041515671912122d4518119b08eb300434dd450910552571100f6a0d08184092eec2228f730043561650912918404368e22ad14bab0b8d60349a5700c2bceaa441a5700c2856ea449a564ef1a00833bd4871802656d241151102069510c75d65708c0a4eea23229808c0756ca232690128c708c99da0b12254800c55ddcc552561100d820ce71840856ca2224d8184045e4c22a8f756163100d9204a408c084acc23aab,
  0xb01942184f929107019621851a2912981962184fa29106580434dd45091064c041594e81914201568b268a3ce365880546861224f4d4806466612acf8d8806266233aab9d4806262612acfbc48053e861224d48eeb93a056d0c09b0041594e819148a14264ec6011d523a160315591848b38043560c5091248d6da42457d8c0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (61, 0x21a6eb10d3788869ba8434dde21a6f410690f071a2c832bd661fa1740f34b3874c0dc38d27a1ba18a0d23460691a38348d1a1a46c90d23640657ac831b3c016e3e20b71ef85b8f842dc7bc17c9720b747e054d4bc28a00209ce03062a2b04fd7dc23a73c128c5d08e7f783b5300200f0a0ed43107c7a903b53b81babac0c5eb10555080314f501560800bba3205582102738bc10a876076cb303013380da7b80ba9c4044fc801aa7800d534c06a9da0354bf0121e10096fc0021fd00084de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0xe025746e7c4636cdbd1a97e10d0f01068780a343c071a1e030cc37dc661bf032539c1929ee8c62ab05a8d562d46e11871d88bf7e405c1a8c290da207c70e0b51be859a0b82bce1415e7a30ab4e2c51a7162907821469c783e3d5c4feb2226e9811374c0097759c48a9d22454d1122a5e08c0dac4507a82282e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (66, 0x9c7a444cc81e271ed3133207099903a4da75d26640d92348d095ac484b5460236bdc12b59f491a47846d77f236bcd9254d3c8daf6e46d7b6236bc011b5df88ea46247523323a91912348e08ea4c246d799236bcd11b5ed08daf6646d77d236bbe05f22d08daf6a45c0a321640310b201c898bc243d0cb21e86610f432885900a4146ed20642b10321547e7a703e37231ec1c28f60e18784de03c26ed1e13770f09bbc784dd83b3d891d9ec08ecf5f4767b143b3d821d09ae0e85b207226523913281c89950e85c28742e16391694)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (32, 0x1234f396da7a048a9c026f1f91379e50b51ab0b4b4665949d410cb768865bc0a494d2524a6a1234f2961b75448a9bc57da112b1e1c9546368aa31b23919691c8cb51512154a6c9565364e329b27214d90eca6c878524c430b747d9450050a0e1924f6d91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (33, 0x4cc933366d471a7c324d3e1825e5c1b2e74bc1a7c318d3e1906bc29e236cbd9a99cd4d3e18e68736833301e99980f0cbc38865e1c112294099dc5a448a4fa66606012294299786fcba8eca64e2bc31a00a98b8b10c2c54860d5c72f9eb8179b3e8ba44885ce96b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (33, 0x6e6f693af62a1b9bf88f0cc205136ce3b649d1ddb2e4dcdb1476c8393af56b9d089a8dcdfda6e6fe3399b1a1cb925ce5c92a60d97e306cb79b9b62ce5c92c64e3253271921b9bda8e28b547045af306bd31835dc8dfbffa6e6fef3737f31b9bf94dba1760c610b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x2f8d8f17c75d8be3b045f1d883ed3611e9176cf2a76a7bca113e156c1ef2840f48bb07953b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (66, 0x12bc5d695e2ec47357526ee65d37732c9aba324d5d18a66c7b4dcdfe06e6fe73ca9e9260abf92f74f2960b244af264a579329221fa890470f4a6bdf2443f4d20a03e9345c847adf3a3d77d924a45e9252304887eaa41404cc1d61660eb1047adf3239ab951cd5be8d2712461b8aa2a3f5916593e8b2ca04547ed226ac04be63205f31a044499421e6c690f36308309ad3ed3669f69b4d06135e79539a3ca7f5a1a85950497f085302c4223442111a25061354794fe640f1d4a078ea10497ee81e8c440f461a0390d4fe42c47e0770)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x139c81e9eb4fa4eda5017cc5e939c9c49ce4ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 2, 0, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (66, 0x18882aabfdd726220d030f828985da0ac1b76360e8c43035d9c95ac4ebfd7465febdb92b5a057ce354bdf7385331432f1845576f0fabaf3e95cfc09ae3aa8c8ea47247523b23a91d11d49908ea4c6a662855bb8942d7c6a56be34eb6f1635af8d32d18c7166e68845c0a504e707acbcdd0898bc0b1dd12582fceac1beb4a89e924146ec57b9afabb92ac7e7a6e3e371f5681f4ab014f1579082abc84553309eaaba59d53d134a8718353b3a52998a1d4be262a4e30151b090a8d8488a89e88a2c73250a2db0273879417d3e9ff399)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x91a7a04dde842454e11378fd355cec05a8d5a30e3b26a717b34ef4f5a77a78cc5a59662d2d091a7999adbb62454df2bed2f158f128a890aed264a968b91cb418be8a890accf735f5979c4b35c3f99cde6acd6ddd662e2005ba40596e4accaf84327b72c324f611927b06c93d87649ec5324f62191e260c552b353313987e848d91e262c7c21962a96431a8754348d3e1a46a10d23500691b4c348da4a662720b71f405b8f982dc7c6c552ea62a963ad18c602dd204153534)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x1b9e944dcf49b6db7351a99cd048a4fe66608a6d2b4f973a5c5b3e13ad9f09e30b181b61a939afe736d6a3c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0x6e6fdf6f3a4d38db5c1bce8f06e6d886f3a4b9b9bf80dcdb18e2f21e6f3a3c9b79518dcdb12e160e33737b3381c411bea70adf538a6f3a4c1bfbfd4dcdfc2dd5323)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (95, 0x433c94e1769a50a8f2d84e5c9421916610c79f07c72983456f41780ca0bc05f05e0054dc89e26e44edeeb1d704f24e81b10240b5899caaaa494d7bd7ced743957e2a02a77900f84d7ff9f424948d524a46e92526272afc43fbc661fde32efef1967eb99ebf5cd151a95628c51797e63db395554df6d3c8f9dae744cd4e3957e2df5e25e343cea1a1e768d0f3bdf3b55ef759b0435088bdd6b2df1841c2d469a16a34d8b51b45eeb35ef759e77bad813dd6b29eeb3d4f75b047b36b8bd76a81e9b0e6f3721279b8f4bc9b959e38e18f0d55178e385bc35539e1aa9492523678e384bc35535dfc274eeb8fa76e3233b350d1db8c8aecd42b74c4c93ae3cf5d31322e88f607447a7baa40ddd31320e88f5f73886bb9c4391caaaa8e4343e730c4b3958479cabf18e43444)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 2, 0, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x482395435179920a79290503f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 6, 2, 0, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x2411c9520a78e905038)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 2, 0, 2, 0, 5, 4, 1] 8 190 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0xe621d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 5, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 2, 0, 2, 0, 5, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 6, 2, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 6, 2, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 2, 0, 2, 0, 5, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (11, 0x4382c7a200eaf0e0b1b87057ac382bda1c163b0e0b1c87861ac381e421e18690e0791)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 2, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 2, 0, 2, 0, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2110
