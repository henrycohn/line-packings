module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1576

private def images : List Nat := [
  0xa2a57120056c0ceb38c08d26a23123019d61208dac152100cea49056c2ca011963384bac112339961021451112011d61194dac112019d6230498d152122162015371994038d0201924095401154309cd9221654a97010498b0ce00914611c79aad002a55010498b0ce02994010499b8d050a5701111a30ce7580481a545090da4d84b392201a0b730d0202d24095492848202967199120254128cfbc10d01142b5190449e7ab993010d1b2848008cea490cb4165838d220194409565500440a5671a0d1215201217a30ce33a15009979208a638d0202d240954548482029671991bbe4aac0e0121a502848202547199163ad3010d1a284801848611d792a910104a71997922150188c409d792a150114c309d792215011cc11955b411210104950cf55a0d03993010d1a2848009c623115859530284820195819d34095201217a30ce7199610214511122019411953b391022994102567191040a1620153719942015230995821d6610169d62672d2311810955a4726eb5100e65a6685523a99c040a0c22a57040d7ab66879563b2473655c78a880a100c55a2674d237dc40512283329374cc040aac22a178bd4220292419968d9b4120055c8cebbd4410254619106454220292419d6b0048abe6a89da58204071aaa232d361002a2a6643ef115e4a01111a30ce059c4128d165112441c610256611547598430214509127c942202904199683acc010d3a28486a04081aaa23ad384902301d451196b8804929e66522905aad3404b2bd12b308071a6a1221574102302d251194a5e4a611c8100d001194128d1bc90fb45b4120055c8ce7d8049aa266552354404ab26675d23bc069655c79a880a44f3659434b880100d4436d2595f19350230216511d543606102567115474004b312255267940c040aec22a8f9b804b31225522774004ab12255a67012163484bab50fab8049b12255a27b00d0ab668795631010d3520f2ae576128a00a177a0d2742ac010d3b284843c4091aec242ababa6c010d1b2848010d2859c86d563754049b12255a27ac1b7348057a04a8d0f3659434b8800584a71268a3227b02ad3404b2bd12a5d8492a260090f74c04b31225522720292128cfbc10d0104aa498885de70104a651c895e2720194128d1bc90f2380a65a66122916100ea59223426b659c6202904095274ecc010d1a28486100e9d922342ab75a062019240954b38c06126812a91b3e6a01049ab0d0546ac01049bb8d2bc86b756074b080941b7350057a04a8d8406126833aab2328a009d7920d07566c010d1b284843e461015581196b4cc06122812a8f855b7348057a04a754c06126812ad1,
  0x5444820194919d653c482029281996a3c0440a4a61a17bc480a29e61224d548482029071996740d220194409565504820192819d67aad301049ab0d08da8d120055c8ce7d95301049ab0d073297010d19284883996010d3a284885e8d348057a04a4b880ab26612ad14b0809da2612a8fa2880b49e61220da2880bc9e61220da4902b29e601191bc902a29e6011918a99501049bb8d24cc80b322612a8f4d4809b22612acfbb80481a4c50914bd080929e61220db0eb3625c78a88053ed301049ab0d05459501049bb8d2b468d120055c8ceb3d5301049ab0d0b3c48201528199553c48202d281995b440440a8c71a4b5444820194919d775993010d1a2848552d1010499b0ce5599301049ab8d0bca27651434b880321d6102546115191aab858034b88c32216101557119385c0491a8c5090fa3d428d8e023269bc28d348057a04a902ef1208d3c554a2848202d071993b38d0201924095495d42a3226011c9b284820192819d553c48202568199453c0440a5461a165480440a14619d65484820195819d6a81848da6853ce398ea9759855c0c055657010498b0ce808c0b3aaa2326954048202567199474d96010d1a284881840922ec22a8f9404820155719965300440a5671a159280440a16619d593ed5120055c0cca3e57120055c0ccbbe55120055c0cc7d048201578199353e97010499b0d054697120056c8ce5459601049ab8d2a3d56010499b0d0bbc0440a5461a0b53c48202968199393c0440ad461a0ba3c4820157819935444820197919d5a3c0440a5661a0b5440440a9671a4d20191a59433be48ab6089d8a0339639d123759855c0c0010d0509957a2571010d950cf2ae16b3a55340056a04a010ce50a556a217626ce9d0603416574195010d3b284843440acaee22a277540481a565090d726d05d460349a5754d02019240956aba57340056a04aa8ad3440055b8cc0584a81aac921e5758d0201924095492a97010498b0ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x8709a044a5b08709b07e1f60664f7044b7d0664f601d8ea0576e402c5d4044b8803780002c5d201d8be01d8e901d8c200d032)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x9c08409c04b0a9a8b09c07e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x11d78f01d89a00c72010473e0ff5be0bc6e30d48090e49d00d48070cf6f10bc6e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0x1ad8862e40542f404a2f40552e40572dd8aa044a522dd8d72dd88e2dd85b2dd85c044a5e2dd8752dd87601d88b2dd8492cc4e92a76c627c96a044b7c2bf70d044b7b24cb7c01d8d724ca522352d42352d52a76e629d85b28762c27c9c7044b87044b8603780126da9625f2d924cbb32352d22352d301d8c001d8cf01d8d601d8db01d8bf01d8ce01d8cb01d8cd01d8ca1ad8a91ad8a31ad8a21ad8981ad8971ad8db1ad8d61ad8cf1ad8c01ad8ce1ad8bf1bd8491ad88b2244e92177f616c9701d72d8205a961ccb861ff8011ccb871e4bb31d72d91bd8751cca5e1bd8761ad8a01ad89f1ad8a11ad8cb1ad8ca1ad8cd19d4cd18d2d317f5d716c9cf13d2d213e7771252d715454814c54813d2d712677a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x314057301a8a09c05509c04a0a9a8a09c07d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0x1d89801d8974875ce4775864675d24540542a76c54376e244f5ce0e496a39f6c601d8aa4376de4275d536d2d42a76e541f5a40bf5ce0e497040f7f625f2d83ff5c93e54cd01d8a301d8a901d8a201d8a001d8a101d89f39f6e53d75a43c75ce3b75863a585b39f6e60e49c738f62c01d85b01d85c3775c936d2d23575c90ff5c934f5ab34f5d23252d20e49cf3375d7326777)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x4f27d34f27d94f27d44f27db4ed7834c469e1bd89e1bd8891bd8c84d581e4c46a54b52db4a3cd34924984a3cd44924af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 4, 1, 0, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 4, 1, 0, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 5, 3, 0, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 5, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 3, 0, 4, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 3, 0, 4, 1, 0, 3, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x5598df540dfa53925052f5d15118df501250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x70f5c36f4a8c6e76216dca696dca676c12661252a86b45471252b66ac971694bbf68c09767da5967da5866bc0f65996c62125663ca7f621275648df75aa79d5abc056212ad63ca7062126561f58f6000d05f4a615ec6ae5d46b85c75bb5b3be75acae759115e5803a957114456032d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x62124a81ca0466bbfc80924a7f3bfc7ef58f7df5bb63ca617c915e7bc6b87a0df779bbe77846ae5f4a7f77196c5f4a70753c057683a975279d754ae77492757492567492657492ad7391447280d071832d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x5f4a69895a5985cbbf9149717492667f3c0f90f5c38ed2a85f4a67895a588ff6218ed2b68d40978cca8c8bc5478a76e0874a958a76e16dca955f4a95874a98895a998876e1874a968677fe85cbbb67da9984ca9584ca9784ca9684ca988375c38252a818d2a818d2a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x97195d951a2094401992c00d9718ea9898f09399c59399c497195e9698ed951a1e94401a9399c792c000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x9c995e9ac01a999a1ea018ed9f19c79b4000a018ea9f19c49f19c59e18f09d1a6f9c995d9b400d9ac019999a20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0xaab6a19c998baab6a0a61247a99d64a99d5ea79b1ca89245a79b2163ca6ba61237a6120181ca0281c9ffa54a19a44cafa31276a2bbefa1926e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xae18d7ad9902ad9965ad9957a61200a61238a61202ac9202a31277ac9238ab3bf1a19277)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0xc019c5c11a6cbe4061be4052c019dfbfc062be40875f4a6a895a5a85cbc0bd49febc92b9bbbc21bad2a8bad2a95f4a68bad2bebad2b6bad2b78d4098bad29c8bc54cb976e1b65a99b877fe6dca965f4a96895a98895a9bb777feb65a9bb5788085cbbe67da9bb4da99b4da9ab4da9b67da98b3f6218252b618d2b618d2b7b052a8b0529cb052b66dca6a6dca68b212b9b052a96b454cb052b7b1c9fe694bc068c09867da5ab052beaf3c21)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0xc599dfc34062c4c087c599c5c4c052c34061c29a6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0xde400fdd18f0dc9a6cdc9a6bdb8affdb8afe63ca6cda126781ca00a54a18d9da5bd83c10d799c3d6405fd59a69d0ca95d1da9963ca98d4486cd3587ad0ca96d1da9ba54a15d1da98d0cc41d2da92d2da93d0ca67d1da58d0ca6836d2becf8902cc0f37cc0f78ce8904cc0f38cd10dbcc0f79cbc050c9cbbbcaca15c9cbbec84bbcc78779c78778c64097c64098)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 3, 0, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 3, 0, 4, 1, 0, 3, 1] 9 510 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 4, 1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1576
