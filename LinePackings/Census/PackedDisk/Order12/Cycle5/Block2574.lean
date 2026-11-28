module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2574

private def images : List Nat := [
  0xaf25110c33a151b131bd2603396535c0244a8d7c54481a92408177308a88a8c200d242dd603c0454a834c5860440464a834adc615880332898be4a04446652c55cdc815c06652498bd44358024424dabd44648801229779e2a65c04552477c10290a8c200d042dd6150c022acf8a66c00a4c200d042dd4121860115783e549c4ceb51834a88061a8a20056741128548033a7758d2c122ae200ca936173428a2004ebb5127d004546c76c9029c440232c93be8a12a7681808a308e8d00454ec77b502b4e06011cc48d7512a7781808a308ebc40254a8f3a584b54801225069dea95c801229069deaa5d020114c89df295c801228d79e2a332881008e9c556332481008eb455465a881008674d5112ad5818089308e33a8a2004cb4112122cc200ca855d3bbc0244a8d3c544142ac200c892dd7142cc200c892dd513aca200c88559350ab361016440ce12a6e30088a599105a08119c464eab15984019c882eb312ace30088951917c80455a876c10250ad361014440ce659020115389df485c801225569dea332881009074d568c80455a877b502012f57184c54910012b67184c549109bc4022ad13b68885c801229269dea05da811a0e9d56515984019d0aae696444022ad33be88b82758204a230ce6c402452cf3cd44a02ed9204a238d060af57100a448d0b0ab36100a440cea01b79204a238d004eca2323548cef359020114c9c5f414dc60118ab4535649440090685e8f8d00453ec76c90288af56100a448ce88ab66100a448ce782b79204a230d093c02452cd3c5440564811a0e595b7159440198e9a63435c801224d7c68ab480453e876c10298af56100a440ce35c80122506be8a05dc61221269575359020114c8be9214c8033ad55a62ca0a766100a440ce35c4022a8c8be480458455a6f38d3505cc2442b26956e982968204a230ce14c8033acb4c68c3580244a8d7c54414cc0232d14aeae65004546c77c90298ab66100a440ce35c4022a917b64865c801229279e2a0480453e876c10203c0244a8d3c54400ab36100a440ce051020114c89df2054801225069dea15006646c97c9441500664ec98bd443584022a4fab608a82768204a230ce15cc022a8f8a66c002758204a230ce15cc022a927a62c151860114893ed114c04652d14adc698ad46100a440ce00a746100a440ce982d58204a230ce122cc3008e8495401276618545410e50a7661014440ce730699da8022a273414400915bb64f902b78204a230ce50ad461012440ce93c04552c34c5861228c3009683d527c404552c34cd868cc04652c34adc6bc004552477b502332481009674554b4004552477b502,
  0x85080122d269dea80ad5718124288cb8a75718104288c702f58184c22912b02b37184c229109dc04546877b50235080122d26be2a05246121b68bcab04a06121b4bbcab04d4465a3548cef8dc0453e876c902a82ed8184e2291268ab7818124288ea81b78184e22912982f57184c2291080ab7718124288c0428811a4e595b714184019d25a6b61394401990aa676348801228d7c6caa5c0453e476c10295848a3d478b08034880122906beca049c612214695770550233af3595b0a8a76718104288c982d47184c2291014c06756cb4c58465c04546877c90298a96718104288c3584022a917b64865080122d279e2a0540453e476c10203c4022a913b6480504893d478b080048801229069dea15c06646897c94415c0664e898bd44982b67184c22910002b37184c22910150c022ad27a62c052061224453eed98ad5718104288c00a75718104288ca82d37184c229103324810096a454f14184019d2baea9902f0408ca231d5a8ad3718104288c71a8a2005683512332881009674d519b0698da80229e7928efbd2202312394404652c34adc613944019959a63690a8a200d043996b8a4a200d0439940128e309125361600aef5110c34255]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 1, 4, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 1, 4, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 0, 0, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 0, 0, 7, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x685c305872805872c048649038dfd021f790115b0001f7d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x48abf048b16048af0048ad20488020488e6048894038e60038e5c0a8e500893b20893b30993bc048ad0048892038e6e0893b4038e390893c20726c803a6c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 0, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xd87910b4bd00b2a2a0c05c20b4bcc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (76, 0x30173b33ad2e349cae338e7b338f05338f0432087a3208c33207c431a2e73017402f2a9d2c25ca2e95342d15be2d15c32d15c72c203b2b207b1692f62a26e52922ef2899dd212a252713c52693032526e224964c221dfd21276d23a7862020a710271f1026c61027221027201026c82019381027211f9b7f221de621276e2127d82127d22127d720154e1026c71f9b8c1e011d1c02641d81351c02491c02651c025e1b02011a80df19061c18083917120e0e92e10e92e01692ff1693001587cb1480d41385db1289ee1026e210273d10273b11a6c810273c1026e31026e40f02340e9304)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x3818353c38c6349cb03737963738d13738a33b2b0d3b2e0f3637333637323636ab3636aa359ad1359ae8359aea3aa6973aa69e359ae63636d73636d83636d63636d539ade2381a7e3738d5349a2537379b3738d63738a63637393636bc359ab33636c33636ce3636d037379e3738d93738a936373e3636c23636cd359ab5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3738cf3738a13737953737993738d03738d43738a23738a53637293637353636a63636ad359ae4359ae93737923738cd37389f3737933738ce3738a03637283636a5359ae33737973738d23738a43637343636ac359ae53e27e03e2a653e2a1f3e27de3e2a633e2a1d3e27df3e27e13e2a643e2a663e2a1e3e2a202a27292a27302a26ca2a26d64292f54292fe3636da3636d92a26e637379c3738d73738a737379d3738d83738a836373a3636bd359ab437379f3738da3738aa36373f3636c43636cf359ab640bd903e27e63f43d63e2a6b41bfc63e2a2640bd913e27e73f43d73e2a6c3f439c3e2a273dbd8b2a273f3dbd782a26e80896a508933540bd923e27e83f43d83e2a6d3f439d3e2a283dbd8c2a27403dbd792a26f70896a6089336),
      (46, 0x40bd083f43d243362640bd0540bd063f43ce3f43d0471a3541bfcb40bd0940bd0a40bd0c3f43cf3f43d13f43d33f438e3f43933f43943dbcfb3dbcfc3dbcfe4699ad3dbcdf3dbce108968008968108968340bd073f43d441bfc440bd0b3f43d53f43973dbcfd3dbce008968245bb7c45bb7645bb734424f24424e90896843737983738d3433615373794)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 0, 0, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x49092b49095a49095149092c49095b49095248091a4809074808b2480910)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 0, 7, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x663eeb65e7f964d33463e2c05bd2aa6024b35fbade6293646197166021e75fa2f75e180d5e180e5e180f5d15b75d15b95d15b65c1bbf5bd3705a929b5945b00b4b2f50c6824f18064f17be5732e85899245732ed5732ee562e074d28574c93b14a2438550a114e28b0542ab9542ab84e28b1542abb542aba0b28b40b28b30894004e26074e2873542ab0471a564e2874542ab2542ab14d28414c93910893ff4e28ba542abe542abd0b28bd0b28bc0894064f17ac542ac1349a234e28f9542ac3542ac20b28fe0b28fd0893fe53a0ef53a0f052a01751201050a08808940207272207273d4f17c14f17c34a3b954e2a334d28474d283a4c93a14c93a04a24394a243a4b1d3d0b2a724b1d3e0b2a714b1d3f4a24040b4be60b2a430b4bfb0b2a70),
      (46, 0x4f17ab544c21349a224a3b82544c23544c220b4b486c48304a241b4f18004f18014f18044f17b84f17b94f17bc6aa5cc6864d6544c1b58992758992a5899296aa5f54a3b934a3b946aa5f66b68aa544c1d6aa5f763e2c1544c1c6aa5b04d285d4d284d4c93af4c93b04c93ae4a24354a24364a2437691dda691ddc68649867d32e589921589920663eea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 0, 7, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 5, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 0, 0, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0x685fd858d808409f98306168306148306158306178206330685c481066f81067404864b808bd27f86d47315b07c1f7d7d95707315697b1ea87b1ea77b1eb57e06d27d993e7b1eb3749bff73159d7315257b1eac7b1eab7c1f7c7b1eaa7a804779809c78075777858f76069e75921a721e82749bf073159673151e721e7f718a1d70016f6f87560115696e1ea76e1ea86d9570)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x878dce068600858d81878e11731f6d862001861ffe878dfc862009830611)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (62, 0x4889a04889904889b038e6b038e6a038e6c03ac8d03ac8c7c25e2048af50488ef0488ed038e71038e7003ac8f03ac8e038e36038e35038e378d137803ac646d954204881b0488ea04889d038e5f038e5a038e4e03ac8603ac8403ac7a048896038e6903ac8b038e348c2b7a0488240488a2038e5b038e4f8ba03d6da0140488a0038e6d8ba03f038e386d9ffc04881604889c038e59038e4d8ba03e8aa07c03a6e403a6e203a6e389a2ef881b8c03a6c603a6c76d954e6da0a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (76, 0xa61399abb8b2349cd2aa90fda9110da91117a80cd4a80cf1a80ca5a7a43aa613a0a5a83aa1aa33a497c3a317c9a317cfa317d3a2a0d22b2078941313a1a77c7da282289b71a1aa342713b7a0130d9da6c87d954e9e1b8c9da6c79da6c67da0a790a7d89f278690a7d290a7d711a6e27d993890a76e9b9de69e1b7f9da7219da71f9da7229da7209c164c90a76d9b9dfd9a00df8f825e9901359882018f82658f82648f824997811d9605db9507cb75920e8e13008e12ff9412e09412e17188399300d492861c91100a90a78690a77d90a78711a6c690a74d90a74c90a74b8f82428e1349)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x9e3ad6aec3a6aec3a5b0171e3c3417349ce9b53c66af3dacaec3daaec3e8aec3d9aec3e7ad3d68b4b302ad3dcdad3dcead3dc2ad3dc394168bac16baac16bbaf3d28b33f13b33f11b23af1b23aebac16f8ad3d66ad3dc7ad3dc8ad3e04b13075b019adaec38e349a35af3cfbaec3cfaec3cead3d09ad3d05ac1680ad3dfaad3dfdad3dffaf3d15aec3aaaec3a9ad3e12ad3df9ad3dfcac16f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xaec39c433fc6af3d8baf3d9faec3d7aec3dcaec3d6aec3dbad3d91ad3dcfad3d90ad3dc4ac16a5ac16bcaf3ce0aec397433fc4af3cfdaec3d5aec3d4ad3d0bad3d07ac1682af3d17aec3b0aec3afad3e15ad3e01ac16f98aa7a6b8aa98b8aa978aa6e8b8aa27b8aa268aa73f8aa759b8aa6cb8aa83b8aa6bb8aa82b8a7e7b8a7fcb8a7e6b8a7fbac1335ac134fad3dc9ad3e05b8a7fdaf3cdfaec393433fcbaf3cfcaec3d1aec3d0ad3d0aad3d06ac1681af3d16aec3acaec3abad3e13ad3dfbad3dfeac16f5b9b6a68aa6caabb8a2b8aa1eabb8a1b8aa1db9b7298aa729abb8d0b8aa64abb8cfb8aa63abb795b8a7dfabb794b8a7deb71ae4b612f5b9b7128aa70cabb8c5b8aa4cabb8c4b8aa4babb777b8a7c1abb776b8a7c0b71b02b61319),
      (46, 0xb9b6ecabb8ae433604b9b6bcb9b6bdabb8a6abb8a8471a25abb8a7b9b739b9b73ab9b743abb8d6abb8d8abb8dfabb8d5abb8d7abb8deabb79babb79dabb7a5ba9a7eabb79cabb7a4b71ab3b71ab4b71ac2b9b6a5abb8a0abb89fb9b728abb8ceabb8cdabb793abb792b71ae3b9b711abb8c3abb8c28c35d58c35ceb71b01af3d48aec39e4335f5af3d78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2574
