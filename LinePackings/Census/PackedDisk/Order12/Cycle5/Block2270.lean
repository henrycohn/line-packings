module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2270

private def images : List Nat := [
  0x118a408d49d9d012912200d76d60e00986411509bad41411271817a288c5504861012bc0ce50ac8300928d18e1215281817a308e2015261857ac10e20152408d78d18e12216510159b8cc1291261014bc0ce01848a308eb4152102505110675a8d010cea284cb41120308a71854bc9101215481812b308e302505090475a8d12004b4a0aa30ce12804b490ca38d081a562004e6d10a41a56200507d14c80ad2200c85d5cc0188c8204eb515201a142004e6c90a00a12200c85d5cc00912200ca6d60e838d261017a204a010c2b31ca92215101126114685a8f5304871014bc8d00088a819c8a59931024871a04552ed0284861012ac0ce2014c71854bc9109280482057a30ce93e97011434c58654697011834cdc65baf41a660232279b2f41a620229e7a32f21a620229e733a500090dbd14464696011477c90253c0492055b30d053c0492057a30d09aef41a620231e75cec2718158208c8d2c2618137208a8da80618525110e64ec071854511105cec07185461110b4680618525110eb40ce5ce82011899204a7d2c60119133ac08205461152610144c6e233a6b12240b38d451191100887de4c5522764e36011477d102710164cea2341ab920566bea0341651228a300919d98e836e6408159b88a610144cee6129f1436a2818179288e820566d660339659204a7de8601191510128dea6121af510128d2e6121af33a8c10091bc948b38cc8d24201149646e620053a390a33a6c10091bd1486466620055b390a55236011834cdc6342ae100899d98a436e281813a288e74ea62004dbc10a1224a30091bd18e7d1563c66023123836a640813b388a9d9941a620229e7ad9931a620229e7ab9961a66022a27bb9951a66022a2730044bd592429f16c2a640813b388a800c440953732d43080aa22ce232714c676011835d5c67deb2011476c102300449d590429f7addf20090d3c5445d676341c34b080118106caaa239375da74341c34b080308086ca8e22a379bae6200556c10a9090a30091a598e9bac62004dac10a80900b38d2511947d256121478b0808b2d4011477c9027caf4121478b08090900838d451196a99c08205661152800c44095673292a0948200d7941cc251964c660339638090a300979518e6a24281817a288e9b98620055b410a819cc10093b51481180e942aa231378b28620053b390a30044bc58e42a557d2f2011476c102118126bd0a24297300448cd8e42a97951f60090d3c544600829b8d45221640940ac0d2611d680900ab8d251196819c09205661154300449b99042a97809009289671994118106a24a23ad58224271817a288c308086c24e22a97,
  0x12a91011899d9c6332571008fac14812a91300899d98e1299330089ad9d013ad3200c98d18a141d5200c99d98a13ad3019898d14415a91019897c94433ad3011898d14260912200d75d60e03a69232c33c68a341d5100899d98a33ad3100898d18a600d2b284f2c514122573008f8d14c12996300934d5d012a97300914cd8e02a973090f2b65033a152004dbc90a142d5200cb4cdcca5a4f011476c10265a91011477c9020524f011476c102342572004d7d10a12257200cd5d60e12154300919d98e740d261017a204a011543090f6de5012914710176c8d001196920555b8d003a93100893c58a000d26284f2c514051d3129874c08001a152004d7c90a00912200cd5d60e122570114f8d18612a97011914cdc612215019cb9d9841391030095bc94c12216300957c94c3399410091bc94833a150090dbc94433297100917c948322570094f8d184342570090d7d144142d5019cb4cd846284871014bc8d061a16200557c90a71912200578d14cb284861012ac0ce331d620053ac10a121d6200d38d18a01994100917c948009126114f3c69633a16200556c90a01196408d35d5d0008d0511954cdd612216200d55cdcc12152300978d18e341d6100954cd8a01152309176d60e008cea28934c59612154818179b08e01154718576c91003255100913bd4800954818134b08e022550094f3c584019d4200536c10a00910200d55cdcc00954300914cd8e9b2d1011477d10240956818149b08e74004a48ccb2848011429b986a22d19d9d5129874c080011428b2c69228f100c87120a6d2572014c9184e8d914201568184c7d112ac2d3019cb1a584100d2611c85de15b3291011477c902b5191121479b88003291011477c902b51d3129874c080101449190e8b29702848710146c8d0b4293019cb1a58484ad5019cb1a58404293019cb1a584b468f011476c9020468f011476c902120049da0aa30ce12804ac90cb38d001046ac94cb39100088a9b8c8a599103293300891add00004a7c8c465111942970090d3bd4401046b494ca3910ac2570090d3bd440088ab38c895191042550090d3bd4440a56300907d14c202543090a6de0e40954300928d98e201543090c7de50a284861012bc0ce341d6408159b08a12212200d75d5cc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90800 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90801 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x1c932b2bb69d1ece0612d3a02a3beb1c92401745e0294e0f28666e12d25827c69d0c125206935a06935926123d25aa11249ad323522a23522e22d78112d25217462e21521c21521b17462f03759612d3fd203cee1fa7b01ece0912d39d1dbbe61c92421bbdc01bbde71a27b219bd520e924f1892b11745e216507c15464814758c12d3fe13c6e112d39c11bc04101ad70fd0cd0e92410d92460c135b0c135c0a92b30818dd0be1210a92b20818dc099e5504998e0818e007e4010549b90693560546dc054fef04a7aa03759302d45601d07f01d001003bfd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90802 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90803 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90804 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 9, 7, 4, 0, 6, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x32c7c640d344303bf44ce6dc40d1e94ce7ee40d1ec4559853e24f74b25374a456249493f489463471ca0463e0b456ec9449acf43d0c940d345423c1b3f92f33f92f43f92f241e85b40d1ea3f92fa3f92fb3e224d3ca2643da2113ca22a3ca22b3b12df3a9e8039923a38196134d3cc37925336ca6634d44c3564e034d3cd33a7f5303bf532c7c7314c4e303bf32f93c42e973a2d9bdb2c9e1f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90805 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 9, 7, 4, 0, 6, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90806 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 4, 0, 6, 4, 0, 6, 4, 1] 10 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x4f0a1b4f08384f08394f0a194f0a1d4f0a114f0a044f0a0d4f0a1a4e0dca4e0dc14e0dc24e0dc84e0dcc4e0ddc4e0dda4e0dc94d06184d0612)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90807 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 4, 0, 6, 4, 1] 10 190 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x500619500614500617528d9b5006155006165185ce500611)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90808 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 0, 6, 4, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90809 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90810 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90811 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90812 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90813 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90814 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90815 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90816 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 6, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90817 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90818 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 6, 4, 0, 6, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90819 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 6, 4, 0, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90820 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 1, 6, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90821 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 1, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90822 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 1, 6, 4, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90823 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 6, 4, 0, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90824 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90825 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 1, 6, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90826 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 1, 6, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90827 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 1, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90828 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 6, 4, 0, 6, 4, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90829 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 4, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90830 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90831 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90832 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x5987d05c89c65bad115bace35bad145bacf85d93dd5c88b35c891b5c891c5b8edf5b8ea25b8ee45c89c45b8ebb5a8e305987e45987e95987ea5987e85987e65987e5588686588687579af956182b559afa549aef549aab538dbb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90833 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x86890285095e830f37824b5584ce9a84ccc484b1f3832d52822910813c01813c03800df97f8a8f7e538e7b4be77b4b307d0d3e7c8de57b4b4e7acf4579d38d7109125f03ad5f0235780634778635760bc575507f74f5bc63d12a74f593738c5b63d17472c6dc70d4d471091670d40e6ff3b36e99606de4b16cb0446cb0416cb0436be89c6a264a69463a68822b6702686604d965eccb64498063b70f625abb61be1a5f03ae5f0398600fe75f02375e0ac35e1685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90834 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x9198dc931e5e8f92438e983392016892016b9198dd90e4aa8f92448e98348d84cd8c046f8b935b8b96c789932f8a923c89932e8896eb8780d887811a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90835 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0xa7414ca7414ea7414ba741499f327ba7418ca74197a74199a7418ea74196a7418ba74163a741659d3f6da6dd30a6de0ea6dca8a0449c9f327ca55c11a4e079a3f4a4a05de0a3f4a39f4f07a2d13ca1722e9d3f709e47509e47519e474fa0449d9f327f9e47579e475a9e475b9e47589e47599e47569e47539e47549d3f7a9c3de89bc3bd9a033899f371985f9a97045a96473e9550b9940371)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90836 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xca8ac3ca8ad6ca88aebe9997c9cb13bc4a6dbea7edc9a7efc9a7abc51251c80de9c78634bb9251ba06347c8de9c685bdb10d94c5133ec4a06cc3134bc1a76cc3207ec1a0d8c0279dc2e915c027a1c2e91bc1ad6bc0279ebf5a86be9989bde4ecbc4a60bb924dba05cf7c8de6b900d9b796f1b4494cb89d6cb7a7a9b4207eb693587e6917b51dad813c02b40da27c8de4b3c949b26954b1130b8b9afa8b9af9b0182bafd98fae16e2ad013187813bac8406ab849c970452aa80d0a903635f03a7a88370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90837 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc2e405c19af7c04ae8bf5a82be998fbde4f1bc4a62bea7abe349eebc49e6d69d6ad81dbbd81dbdd81da3d81da5d81d9ad81db0d81d9fd81dadd81d9cd81d6ee16403e27209e16917e0f386bf6ccfdf8912d20f57d4ccc6d22d6bddcaf2dedadbdda7a9dc3d4cd3ecd1dbbbe9b68de5710de45f03a9dba706b6a091b69458d831e6b51c7cd6b0ecda27ecd832c3d8324cd83252d831f6d832add83246d83130cc82359a02e19a02cfd916f2d9182cd9182bd916f6d83d2ad83d3fae16e1d7011cd7011b9a03369a033e9a033bd6bd3ed55995b89d6e813d4cb6a0d8b696c499f386b51d9c813c1ab68e1c7c8de8d4d129d3eccfd21af7d16fa5d09afab0182cafd990ae16e3cf049ace846eac8407cd8551970451cc832dcb04045f03a65f03ac),
      (42, 0xbe9999edc6bdedc6aeec11ffc49239c845f5c845f6c4930bc846b8be998dbde4efbc4a61db9687d81dbcd81da4d81d99d81dafd81d9ed81d6cebc5f2ead3e1eae954e90ac5e80d51e70a8fe70aace70a97e6061be6061abe999be563ebbc4a6ebea7efe46904bc49eec318e1c19971c19358c196c4c04ae7c2e402c04aeb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90838 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90839 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2270
