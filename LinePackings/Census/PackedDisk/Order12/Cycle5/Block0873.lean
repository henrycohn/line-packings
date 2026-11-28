module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0873

private def images : List Nat := [
  0x114e30a286d6f3121c40194c8de92b4da88544f510060118811a0e5ced5121c40194c9c6d401148119cc8ced5122040198e5ced433ac4009486d65133ac81020454aad0114e30a68836f50114e30ac8836b31224a201e6652f11220a20246652ef1224a201e6656f11220a2028664eef20056732aa89e690119440a2692eefbce245500f6a0460119240ae682eaf01152409e6856ed0115040ae674ead3ceaf8d94c2004802892a59f148ced30814429ecb4e25300566126aa3e2911817941aeaa565300546122a95de911812441aeb55650185574172bb4a901853b3970ab4a911813b396ca45256008e30a6885eabb19c4009486d651b19c81020454aad9090e302e4646ab6009030aa893eeb3ce29ad98a1008e30056712ac8cd2b1cd31bd18e3008a3c5f59d9481008c3ceaf8aac40090d6101574132bac6701a0a12292695f7acd24658117a84661013b3930aac673da6f8aa840090d052445598f38d3141a4a101e465eb17009030aa895dab1a6ad5de0e200d28090e302a465a6b41a0a102c46566f1009681aae9a56d3009240aeaa45ed300567126ca452b71013b312aa44e3331c20110a8de92100d4512ec4ce2f7c4f2bd14c2004801a0a1224d2bef4122803488d5de0e22a46009c86d6d1332820110a7de50342e0120927d14c12a46011cc4c6d515aa0338934c58a142e0338954cd8a05a823390b2b61203ac23410b2b65478952302e4826ad05a84545871a66ea809030ae893dab13ac0240c95b654a80567126c89d2bb8950302a47266d74d2465811a284615a80230d34add0b890e302a46466b052c2448cd2ae0e8009230ae8a3dab100d4612ee5a6715118810226956ef22a8600a087b6f3332c20110a8be9264d247540bbc0c2059c464d4919e3461a0400948a3ed3919c810284546ed619c40094895e919d52475c0b6c0c203a0a232c919e7433ac20114c4c692132860120e4ae778ccefbd14c2004812906011cc8ceb741a0a10244652ef122060118a7de93122460118a7c6d540952301e4856ed71a04009486de9391a08101a4552ef33a020114c4ced412a86011cc8a67740950302e474ead819c810244552ed008ca22292bb5f1100d2412eaa45ed0118812a5489df790910301a4756eb41a4a101e4656f11009241af0aadaf322440098a7c6d5142440198e5a6b6100d4512ec9a62fb4d247540b6c0c20090c22ad479e338090e302e464eab41a0a1028464eef00950322f2795b5019c4009486d651019c81020454aad01a04009486be93019c810244546ad0009030aa893dab00952301e4826ad000547126c89d2b0090e302a46466b00950302a47266d,
  0x5098401a8e9a637702f030aa8695739020811aae595b76188012290bbd527188012192bc554819020124aa3db7809c6012ac9a5779010233a15595b7a188012190bbd5203a50b54cb2b502b1880121927c55433040229d4bc91079e978aa440090d79ed19aa840090d1388033114bc9500584674c956c10a3304022a167d11261880122d27c5545580464453ab8c853804854576c8c833840231168d1527026c22ab138d370304ab54d12bd1271880121948cd56919020128a8bdb703846854976c90a45e12ab4455b8c070206122f269575b01c6122b06957312080339559c59612080332568bd5401102341576be5448ed55ba660119148eb75ba6601191009c4658d35d60800984558d34d5d0010c2441955cdd63404023114bbd526280474c55bc0c892216ab4455b8c012880341969a5d4a2912bbc456c0c089ed34b2840094f5300474c55bc0c803a16a4ccb2b50248ed38b2a4019cb48eb38b2e4019cb0104a654d78bd120104aa4cd77b5107018455a7138d3581880129d49a596a0880339534c5961408033114bbd520504664493b390a12080339569c5945500464453b38c801942450978cd8e128c023916ab6120104a64cd77d11050880341954cdd6501023428d2be56120c0232149add63384022a14bb51200880339534c59401942458919d58e99ed17aaa201189301c4656091aef20304674c95bc10a45212bb4455b8c01020675d0b2b6540104aa44d76c90e24994bc4095b8c244a16ab4455b8c010144659113be92908c0232154add600948a5c913cd8e55112bbc456c0c00280464453ab8c82028cb45477c902011ccb4ccbac102229ccb4c09ac0c2009c6854899d98a0104aa44cdbc90e008ceb4c898d18a0120eb54cb6c902011d4bcccb6c10242a54bbc456c0c022994bc4099b8c2202caa45871a66e53004854577c8c82018ab4dc71a6b053114bc4457c8c00104ab4ccf6d1102020eb54cb6c9025580474c556c0c803046854977c90a0020ea4ccb2b50251194bc4099b8c2100ceb54934c58a2004aa44d76c90e0004674c956c10a0104674d576c11492214bb4455b8c01010aa5ccf2b6500088aa5cd14cd8e02212ab4455b8c001192ac4095b8c200142450913cd8e02912abc456c0c00004aa4ccf2b510331020120a7de5555004658519b8c86194400ac893e9180ace302a46266ba8ace302646262b882ee30aa86957305046758936c10a25592bc4095b8c281a48102a453eed99a08102a453eed0114e30a286deb30118811a0e5ceb701148119cc8ceb7342c4009486be9333ac810244546ad00916612aa79e3300914612ea79e3361011a592e9ac67,
  0x60aee202a682d333544022a167b51204c46758956c10a24594bcc095b8c2b0aac2026672d31b8aac2026672d313388012190bc95434080121927d156]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x5d53e82edd8417640a18e83515f4770afa3bc54385e27956413caab0a67454505c861720ae13d05589ba5d01bd17e0de8c012a86202ea9d831cfaa0bb1f70c73c60918bf448c5fe23e75805d53c02ec7e031d06c1721b90b90db85c92a42e494e171fb410e7ab04f0f8c45daca1cbc3610e7ab82ea9e840d0861724910fc36607e1b403d12c41e896e0d32b00672cd43397d819aa4709e1f2049cf342789a01df3c50e5e20872f0ec3683f81a65670ce59b0672fb83354940baa7b05348382ec7e431d14a1724900b924785c7ea42d1826150c1108ea1f843a2c41e542a0e4ff50a3af503340002787c41273b504aa1904750f821d1680f2a220727f5037a2f8199ffe0baa7905342882550c011031a07017203413601406a405093804033e01c2a880a126c03047c0084c8),
      (96, 0x1dcec88ee76547c93100bb76c1ea8a50f24f5c7738623b9c3513d01409e804c4f403e279ffb1cce6189e7e846239a217209c13d04d05c82b453587629ac1a14d6168a6b000733c7c29aafb188e4d0a0b8c4505c60282e421b72618e0f76875e7163464ae1c1eec8d192c06dc966383e251d79c50e6d01c73657a39b4331ccf2b8e676d4733cc436e4b21c1f570dfd3cc623678311dba188ed10db9308654ee635e7bd1a32568ca9dc868c95e33acd41953b40c4c9285831282c18991610ed84f0f9860834613c4d10ef9d7049d30824e8822a1d8f13c96b89e4b4453353c29ab0313cfda09e7ebc5eeaa02ef69616bb68095433c2787be1df39309e267077ce0848c5ee2462f811f3ac84f0f8427899e1df3af0e5578072aba83978a41cbc4c0da1008b06e7c5837502c2e4a),
      (68, 0x238c4604f0f948bc5762792cc13cfd611943c02787bc22f0910d323d84f0f8045e1241caae50e5e2387307f88e37140baa7c22f15e89e55344f414c4650ee05d53a8639d6c34c8fa0baa771033f485c86e02e4950171fb313c96d104474c8bcda82792c911798091347c47f8ad222f3020e5e2209e56b08226e845e6df13caa0837a30489a3e43fc56410336a05c92985335464111d821b9e98a66a6484eb123fc54b14ce9c1044df457d1f0299d0d06f4610ff151477632e0bb2471dd7a70eec6887a9b6a3baf59208f5890259947f3da63c969f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x939e6072f0f83683fa1a656626d3a4829a4182e4924171faa0724e013cf6c424e7680e49b526d3a3829a1403955c417219a0713d08392bac1c4f2a0e4ae3160c48961138c4f259e5368cd0ef9c28918bd83be7601caae80e5e250b06e64af71dc2795522a34ca0639e8048c5f818e83a0b90db05c92943393a85673ca0e5e1c867276031d19817248e29b46d14da348abd32c5469932a34c9029a610974fde5369040a24f712e9fb894d1b41449ef2798f493cc79c9e63d052ab2d26d6a2936b5189e63d44dad4828cfbe1467dec94c8dc49e40424727813cf6d4a0e79c4f31ed273826129912093c80e48e44426d3a4131a4b49b5a8e4c69bd0e556f072ab702e433617219925e5899298fac93d23648e4ec24f20292393c49796244a63bb24f48e923910093c81048e445),
      (24, 0x279ed809e4b504f3f625ae625279ed716dc9e49e7b5e1caaed0e5e27966399c3984004da74a13caaf09e82b0b5cc484da7450c73f11369d182e43741724aa2cc73405c7ed434cabe4f3db2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0xcf32e06016b83577fe99e6648c026984c692c0e557005c8660d22c0269160233d3b619e65c4b83b3e5c3246336d6d9a1c824cf4f9a6799932e0d9d176b6a8cdb5a626ecc332c91c9707678c9a7c265924e2e0d9c9934f80c61eae630f823106ca1863670c02d9260135d2fcfca9787a34b83b4a5c32522e0d9f976b5b8b83b485c1b3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (50, 0xe818327307063906a71c42accd918b46b87933a05e51cc19e4e418c47107b637dcd21b23564d91a166f914b36d68a9ae2be0d7123c6d8ee53906a69c42ac8e418c27107b537dcd09be4518db59f26d8ebd3646af1ae2c80d91a8c6b89cc3a060c1cc1c14e41a98710ab136462a9ae1dbce817927306783906301c41ed0e16ea66c8d543646771be4520dc4c926b8ad935c45a1b63b80d91aa46b8ac4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (58, 0xfc0b5e871f634346c31f81760ee3d3c868d833d831f1e27e68f21c127b06603b8f509e438390b0c5085862a3c86df9e43718f13f24771e8c3b0bd29d45224f60c78789f993c87039ec1978ee3d3e790e0c3c86de9e43710f13f22771e8a42556d20c85a105322a7617894022f1a066418ea284480464d3f02d81fc7ce8f91afe7e05da3ec8c91f235f4f60c7e789f983c87051ec1988ee3d40790e0f3d42f69ea17b8f21b80790dc73c4fc81dc7a2cec2ee675140c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 3, 1, 1, 0, 0, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 1, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 1, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0x8f95eb488c7ea4319311f2c4e8f966547511da307d291b3da88d9ed246cf69a307d3d183e9c8c1f4b460fa62207a01170e94891eb245496f2247abd123d62881e81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (46, 0x16297ceb0c5f25046aeabf00a1513318a89998572014291c90d5a8c0aac168555e9f0aab17ad43bfcca08d5e54a012aa500b95132dea89975544cb1aa265b14f9af0a6e29352eeb1291c91546a7d4a369805174aa2877f95411ab8a090e34fc20027a643932322a9d12564e230026e02413235f49a982b4c8d7ca61663d2f2dc496013b4ac098a521149260938920406)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (31, 0x2af4f81791640a9402c544cb72a265d17fb9fcbe6cf251a9f1af22c4157d2a6bdeccb5ad8222f22c857633e6b719055b8c832eaa4cd66c974b945fd5b8cb3ae263596e32d0b71aef5b18972d93a116b6d3cb4dc8a59b290a5804e96507b893049b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (28, 0x66f58cb37ac699852f6c950b2646858b2c311979164aca86365e4714aec67c57633e4b7190464a841b2341e58fa970c6d3a259b25cb154f6979163eb719665c4c6dacd90e988b5bac3bd626146ddb04ef89791c44c003aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 8 159 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (66, 0x1c49e9adfb13164a747b24c781929a60e108f864a65cb82b58dc11e9ac8d0af609325b7eb9bdbd668adde38b6468573606aad824c98dc9c7a6d8a2d369a461aecf16d9efd16c0cad3606565acc85ad6642c6ba961b59937196158cbc8e266af6e8b57ac4d9bdbacd4efe969e9aab3b214d7633ecbb19f85d8cfaaec67dd6e3210b71907691430325401991a0f4c7df1769173731f66718da76eb364bc6899a22cd92eda0c23ecf53d55e458c2f22c4d6e32d4b719695c4c6cae2636966c878b3643b59b2722cd938d66c956cec855)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (72, 0x7dd0c6bbc65397634eafc91a076e853bb74255a9bf80eb64ad59b2613ee8639f44d00e5195b7cd669be6b3511531aaf89f1a7bcf413cad131d53cacf6e10e745a323d6863de8246abb19f0774c2abce8571e742b6f2b44b79d0ad3cad129e56892f1073b5e458cb2a18c9e11614e68d5b778ca7aec66517632e4bb19735d8ccaaec69dd7131b8b898dd774c2b2e26361dba150eabe9d76e84b3aad021d53cb0ece2926a6fd83537f55d6c95ceab407754f2bacd92c966c966b364c3754f2aba58485d168c6e7367573981238c4d69cd1ab4e5196b7189adb906cedc83678e3135c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x778ca840262dddba152ff49677fa4c43f91e39fb27b0fd93d67ec9ebbf64cbde11610fd96a07ec998bf65a79fb2d3efd9330)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 6 39 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x10191bb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (11, 0x41d0e5a0c5417032a21819511408a8460b1609032a13824cb040ca85206542b022a10)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0873
