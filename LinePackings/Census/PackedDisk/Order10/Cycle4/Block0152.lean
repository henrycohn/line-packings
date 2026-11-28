module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0152

private def images : List Nat := [
  0x33a64009a882a0b1ba4c4900604d62338ad82182438808197332244009ea8b004530c2821d3142440196e4b048910066c16e9c520230ef508cc708049aa28332620122a7a14243080819d304d8233a2b2a01072046649655090e202066cde02490261a0b8900f9284869c53580ce4c584900904098672c46036502392b118138388c4acc204e08229ed500904098674e0243080719738c9e0228ed4084a918047a62c14640231e9598d0980486bd4478090409865cde24308081973129060124c8b8cc708049a62a33242012297aa0023d026197393da2544e9200ce9a0406115014244019ab4b8ce91002821aa13a0401a6b4b0c881002929ec6c5e254ce9200ce82840611330090c201c65c4cc908047aa0812a260112c9384e890064b24a14a203312f51242430807197174d666446920048818047aa4c12a460122c4b94243080819d28008e409865ccd0990026a1ea64a20228ef40a337808a3b5020114e30a086cc107808a3b502331c20122a92050400ce5cd84121c60120a930ce980486c144341c0121b251052700cc5c5240114c30a08748061308e44173118104388c9add2689103a8805008f4098684c440490a3322f6c9e2440ea201238ba4c510062014f9458919c8062a5172467338104088a934062204a64e2f48e2b9b984018d00350222a4f01888129928bc0414dc6441ab1200d8188e9ac02240ce64d2b2019154dc919d10138c051193339820122a921238ba6c51006120137188c8acce0490222a2d010516190e9acd00350222a6f0088e331528a573038c22220d2026f6456919d2393a2c510062024f5458919dd202cc22220d6480e3088882c808b24f5a4672024a83d8919e33130c04114f74c4b3010464593310027220a01053820ce5b44803d4433271740ca101844cdd3320406115074c4c3010454448049443322f0104f520d09b4c013608549e50115030a487b4403351074d651008f4299289c4d980d05a5c404262335657a04e980904ada604d24644677a84c9008e8a56632a40131f1491e4049423220d13e60341ab490109914f69c690100f508c88340604102229ed12e60339316104d980ce5c524045e2548ed2a0098808c3bd42,
  0x904019cb8b0402410663973100d2511cc4c4024308a93cf18090d3014474c02540c893cad01984009c88280671002821aa000516110a3bc02045c8228ed0008e309486c40672840611319b9a2440ea20242410067322a409503018474c4034144625f3849a253ce9202136894f3a48001a0a121a57c9a604e0e2246b7980d9c0891ae4d789513a48081813730891adc60424c2246b8356674c692026014584428ef888137208a3b450980ce5a58412a402322971a2014984428ef69a0a101c44cc528008c7a56671a44009a88a9b3789513a4806be2254ce9201b2789513a48071a04009a8929a68204071152332420122a7a050900ce6ad245090401a0e9b0c014dc453131408138288c3bdc204e08228ed41a0a101c4649d3689103a880741a2448ea20048800ce5cd84835e2448ea2004a898044b26e7980d940891ac53880cc4bd4413a603313151220238c2521b3900881198e5c1cc9808a3c502441e2548ec2010f889523b0808094e301844ce62438c05119101146121b09b848918047aa2c700536110a3c5c0240c2521b36cd6674469201ed59a131a480819c8101845484034104629f364e20228ef409b0789123a880019c810184540117808a3b502039a2440ea2000d789103a88012200229f261848500d06cdc4011461220e9b04881804929ec32200129f261048800ce6cd6413a003317349186710028224a61a0400a487aa02438c05119300904019cc8a80614dd0434ab74d20230f15098402632129e7019d250a082b4ce9284061131710099b04a89e0813e4a01187142640196e4b00e920468acad9100f8284869c0c74d44824677009381942434cc888047aa48]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6080 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x248f9844dc38854801247c2226e1842a3e0923e311372e2152143c5f0078bde0f17be1c837c369de066cc40b39241549ac2770c846f070758a20d632017a39023470030814047c6c057690033d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6081 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 5, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6082 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 5, 3, 0, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x343a62664980b488e1691203324be5a446cb488f9810e92fa95c4c8fb899201976a4e2d3a665a74d8a653d14c9c0283476506a78bb528169d322d3a6a543534a86a70b09892fa956648e8cc4d7e150d102a1a505434a4c087417d4ac2647d04c9004bb526969d232cb384562950a86a48b09a32713804c8fb4965eb94c9952834744b2f749c4df9323e72597ac480f748c1ee91042120083442056c840a11004201f02b63e05047c0a10dc3d31f037a2b0728560a30ac1471582e63e07dc781ce0f039d1d00043a0014740000e80031c81643901f05835b8dc3b3181870282708583480d462d18180e30310c5cb460cc9a01413742e5a346061a8b09521818083030f85cb980b09a4158186272fc8504ca09cbf1),
      (32, 0x2a08585410b4e020b15043c2a087a6e05d0b42b516856e330bb6661770dc0a49b04222a084a541098e02081685692d0ada661758cc2eb9b8148360836664998cc9338b06ae3324c26649885835b1814ac324750687428a64df9a9a26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6083 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 3, 0, 3, 2, 1, 0] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6084 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 2, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6085 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 5, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6086 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 5, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6087 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 5, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6088 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 5, 3, 0, 3, 2, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6089 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 5, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6090 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6091 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 6, 3, 0, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xf8a4b1ec9df3c8bd2772cfce85799cc607)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6092 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 6, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x1504cf9e48903c912279223d4ed18a9013b510142a2006d0a446a148694b90e0a01f712a5c8a48b9549172e922e4d2e433261c384b90ce9e633d3083ea742234c38949b6cc93083b25c8683c90d47e02892a7f9248ffa491ff8923fe1247faa48ff3480c7e731e551c09223314b4515c2883a950e04620c851428fd08320c9002f99f80a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6093 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 6, 3, 0, 3, 2, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x260d7a3c90d68a34e9503f11e48926391e4cd18e59a30131c8fe6391fac421258842432c7f46491f8c7240188425b1c8f96391f49836098e47c260d816391ee98360d8e47db1c8ff6210949e63ed3072d301723619c949d04050e0082619d54c33a29839617a474b0175b5f2dee9839657a4741f80785dadec986758fc03b1f80775c0f2ab64a3d5ec0dabd81a57b0329839596a31fac881258d1ec98675130ce8260e5757ad9caf5b351c08aaab17a57dd4eac5b391c08b2ab17b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6094 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 6, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6095 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 6, 3, 0, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x34c8c2699176d3230d30cee9dcb50602eb4772d3d5ebcb9dcb554c33b8772d51b2a6babd6a63b965cd72865a8e331dcb2d4c38c4d329d4e6680b4ca63670c8a731c70e638ea0c84f41905a772d44ee5ab9dcb56680f7c772cc1a03e09dcb2f3991cace19a0e6341a0c7d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6096 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 3, 0, 3, 2, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6097 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 6, 3, 0, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6098 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 6, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0xe2831d1c0933959b171258ce13299be0cc31084f70994ec42145be0cdb7c19a6e099edb2bb9403f42ab185)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6099 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 6, 3, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (69, 0x3a0d9f741b388a348a004063a0d8a741b1ccd18e19a300be12707c24e2c4215dd06ccbe12736210b4e8364dd06cbba0da6741b36e8368dd06c83a0da7751aa4f849d18842c4009dd7f931afc5a51f8b4abf1696520270fb1431b826bba8c24742144f84a2140401254b977939f4f7a901d0e5a3a109b743970e84285d0e643a10b04e8442e8731936d98ba10ad4d9ef8e8731de8057a54ffc792204f0ae8dd0e623a1cbb742152eea3d958c0da3812b5563148a2975103a521c08a76194eea2bb9d085739c731)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6100 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 6, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6101 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 6, 3, 0, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x1d06db3a0db1741b6ee87341d085eba1ccb74216b1885b5c50653892c276194ce842fdd4611254b968b5458e871b9d0e3a26db024a9ff70f8fd5d0e3c455a4b89b26910600a1f1fb38a0bc86099f0a6bd21267e384ca3709938e1327dc264d384c986f832adb2a89b654f36ca9f6d954307047204d823a10db6d959704667a04d853892d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6102 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 6, 3, 0, 3, 2, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6103 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6104 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 3, 0, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x3b96b6772d61a03de9dcb38680f80772ccda65343407eb699486772d10ee5a0b4ca4e3b96be772d75a03df9dcb3e680f84772cf1a6538b407ec699494772d24ee5a334ca52)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6105 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 3, 2, 1, 0] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6106 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 6, 3, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6107 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 6, 3, 0, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6108 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 4, 6, 3, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6109 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 4, 6, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6110 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 6, 3, 0, 3, 2, 1, 0] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6111 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 6, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6112 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 6, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6113 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 6, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6114 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 3, 0, 3, 2, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6115 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 3, 0, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6116 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 6, 6, 3, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x42911685219688594510f8693d2b927a55644c7256094c9095a71f32327c6a1d34e8dab8a76922e5a7460b4e8c154917253a304e74608d10f839ca5bb54542ea8a84d4e72ba8d18d473676887c254e72aa8d18b4f9aa67c7cacf8d599f20a93e35da7c689d34e8c4f319d1d40d53cc66cf9042a503e949098a84f8926db2b4db6714736ae3a81bd09f13a21f13427c46812b95025719f20973e412a7c6b9c74ebe9e03f2923fee7484cbc9098491fee923fd27484b4750369ca5cf394b9a678cacdb1f49a62a733c56e638bc484ae28e9d6d2f08de5e09d228adb441fab2cae324256e4a808494816a8321410a3f3a147e3910c0d1d40c24f49f48865d9251d724a3ba44321c84ad99095b11f32363a75cc6b0ed),
      (28, 0x9095bca82672c8d12484ad5b4911169221ece45629da30a9d2b73e411a3e6472a099bb2346b1f322e74613ce8c25b1a6036168cabf2c14f8d705202735a0a5ab41475700adae00495a042ab4085a1488c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6117 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 6, 6, 3, 0, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x9d1825443d2e7296f55150caa2a15473692887a65aa7f8bd9efb83469ef6a1160d4ebbc2aa3583a5e84f8cd0257ea39b67444fe2887ab509f1aa04afb4095f2f6a0fded41dc1a9d378553a88af5560e96491ff2923fda7484bd1cdb29ca5d5394ba6887aace52e8aa2c43545882f67be5ecf7bc0b013816022fec6351cdbfa227e17d6036887a35f580ca13e454096068e6e05113f1a21e8f427c8ef691c5ed236bda4b17b495af092edd88f3bb11e96c22f2889fed10b23a21eb76aa152d54155d26baac12c92128d242519c7cc668fa1ff213b22b074edc8534b90a9d71a53d7d7575ba94eb6117d444fd2d5392d10f48b54e36be5cf57cb9f5b08bda227eb443d26d538fc84656908cab211b6e4236d484743),
      (96, 0xb55071672332f6a11a798dc4f31b77b5082d243259c875d0addfa35bcd3cc82a79904bda4b32128ed504325aa84390946da1baa33f00e2f96efb54e31211b763e6352a0889cebe571f319e7461358d30acdcae95f960f068d360d4ea66b1b1927d8f06a744e90a3b1a5dd99605d9ac80c7cc695410c797642a3e632e558e25f2de1443d3ece457d10f4aa21ea98c3d6b18d8f58d305afcb1d927d8b187afaa07e0c8901f9120419a3163345f7c49149442c8318d6963887ca216458c3c1eae28e5c851bab8a3b583a66b074c560e9c8fa2051f4403167fd6248a6ac12c38662af12452d60960c33151851f6ab04b28552806491ed442c86887a85aa7fcac12bf2128e23e63447d101ac1d357214e9245ca4e8c14),
      (44, 0x4f31b5444fdd3cc6cded421a22bd369218ace438d9c872d590d1a15bba889f768d6f24f3207444fbd3cc815ed239bda4b578496e4251e484ecab90a8fa803991448b5113fcd3d0b12128de42764dc8544d231a3444fcad5390301753a227e76a9c864232c4846de908e8b2128f5504455aa83c90947369222ace45854e954)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6118 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 6, 6, 3, 0, 3, 2, 1, 0] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x2798fadda56a9e63e67c3bab0172fdda5656aa4a642373a7410043801949042652013d09f1e4db5ae9b6b6a8e6de6ed2b6a13e3f443e0684f8ecf87799f0ef13e1d0180bb42f96f85f2df36c230776959daa928a21f056aa47e42372c846e49f0e8dc2c492780facf01f6c0b0057f63156c942605804c0b0077f63137695a5f5807beb00dc1692d634762c87f6df34e4bebaa77af1aeed2b1b55247b88df26d8b9edf1469b62e1b5c55b678ceebb1b3d66537b0c66b5d8da6b329d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6119 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 6, 6, 3, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0152
