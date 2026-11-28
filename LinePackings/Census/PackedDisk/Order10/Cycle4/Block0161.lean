module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0161

private def images : List Nat := [
  0x702623412b2b60d3aa4f1a4803026e232291adaf3aa511a48000206121ed2ac409a88c4c4ef1024822a2f3b406608044a9f012a20230e99b848680d02ae6e79d328b1640096374d306100614160338a99b04c9808e3a5708014e2311338c52680d02ad2e5020c23a4919cc87804a2c66c9b04e2010682c0a8919379c69201ca64e0919cce608045a63212904019ed9c52372e7061006901c46456919d86988045a62f01982011698bc48710066ae7120192545c919dd34808c19e2a99d2f8b164008074be2c5900294520230677aa334808c19dea201537311138cd07284061133201d25320919c48810067b57374ccb2010264404918488bdab63a62011693c5d0608045a4f31290e202066cdc6988046ad31038cb20102644487808a3c66c12a20230f34b8ce608044aa50339820112a8c9d0330804095303a623412b2b448780d22b5709b8cc2010254402811526bce9331c40096884848710065b27112904019ae9c6274be4c59002009ca2321349dc0811935a4670488e30948836236266e5100613906011aa945921388041a0b14146011ec9a586988044aa2f019820112a8bc025388c944e933a04009686c880541cc44ce32014e6491138dd33308040951129860122e4cc48518047b23301246121f06ad8e988044a8f1941a0120af3aa487804a2c4ec0115030a487b404720469c16d22988101c684c007288c8246771a620116c4c40c1388041a0b2014e30a086cc02438c0511919b920230678aa70680ce2ac692015030a487b404789123b570012623392b6c0003a9af1a480201e2448ed5c000608044a8ef201461222f6cd02818046a9f220146121f06cd02518047b23301148119ec8cc02418046a9f11290401a2f6ce4f51e2c408041410d3014474c4853cc061213341c81018454848810066b9730118811a2e9ac4a410067c1b3748cc2010254450438c05119350a46011ec8a40e240c25224d00946011ec8a480530c2821d371a04009686c880620468ba6b9b5e35c10601040540c8649e5000cc2391058c023494473229121503018474c0e33080409512014e30a4883660238c25220d700903094893640238c25220d00090309487b400238c25220d,
  0x9b6035b906011237ae323b08058d2d9c4ee2018a1388041a130094e2311289c0c238c25221301206121ed5cc02828889b4ef009c4019ab4c542810066b93301206121ae5cc02710065b1315022464de71a413238c25220d14d0e30144644133308e44163901e4545a71a640789103b4ab7a8ec9446920186888045a5f21011271a0d2ac0224a066392b61a220112a7ca2f3a9b31a4807b4ea9446920004888cc4cd6e79d5193102011931388041a0b321c20116c9c448618048ba6b419e0128b19b1636a6707980448d719b9a6011c6608045a632838cb2010264c40438d0934ab1020c33a4b2a4043464c439632019033a691ae4c888045a4ef50a20230f34b8d0608044aa4f719820112a8ca0e3308040953009c83419359440919107b4ab932220112a3be067284061133010d36391058c04331d044963331e20112a94053580ce2a62c71904009aa8cd4f3b2511a48060904019f05ccd2680482be2a33222011697c84a918047b13102a461222f2b406608045a5f0121c4019ab8c84e990066ad31009136120a3bc067284061131011461222f6cc48818046a9f2332220112a7c986810025a1f2121c40196c8c8024308a93cf10118811a2e5cc04518487c1b31220c201c65cc0234944731310114e30a086cc0c888044a8ef03cea6c46920006710025a1b0034ea83c6920242680d02ad2e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6440 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 1, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6441 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 2, 3, 2, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6442 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 2, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6443 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 1, 0, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6444 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 3, 2, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6445 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6446 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6447 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6448 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6449 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6450 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 2, 3, 2, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6451 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6452 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6453 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x306e6060e441015b0202aa04047e060e480810a80b11b01623802c47401887803116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6454 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 2, 3, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6455 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 2, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6456 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 3, 2, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6457 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 2, 0, 2, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6458 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 2, 0, 2, 0, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6459 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 2, 0, 2, 3, 2, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6460 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6461 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6462 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 3, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6463 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0xe01961b1d383252e06cea80c95be00c4f4018a085ec520a47fe12d0cc2178403e3fe06e8620a29841415e828b06)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6464 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x1040582105ee4108a8821020f82311e9cea3d46585c3d28ec07e1ce1ce2e51a87605f8e710a170f462e1e905627b0ac1ea1b4bb834b860662f408d9da18cbc22016843f98387f21e1728d02e51a4582980ac29a14479c27a6dc4a2a588dc5b07c7ca20172c3f9a407f247)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6465 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x4b0ad89866792caff24e17a49c2dc8c1c91130ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6466 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x158138271f8e4e6e309c7e4139b8d271fa84e6e88058a100b1432ae27852b3f421782941f7327169a4e2d389c185138b6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6467 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (67, 0xa024914073da80e7a4f1e689b50f53b6af26d43e4c5c0897a70d2acfc24c97c4992fa90035d2012da39a0b38d38a8d9bf114f1da20f02128a9a8613e8e34e3a1126e36b566830619015ad9fd0ab3e16320f8f4c402e41eb1d63d645077279cf352f9dcfe03b9fc4773aa8c28c71d64cf1621a8736df45ca370b9470160a94611724511ea9c69bc128a946fadd0da8711a8ad0341dc8683b88ce995996ce33128bc617620bf78a03e399100b8e0dd0bcb999396a9bc07c7aa2017241ba1816344e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6468 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x14a18929433351bdd0a37bbd468fea8d1f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6469 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (79, 0xd652f8da7289b4e476a2f50931b2126364b203c96407dad281f1a12e5b425ba453c8a881568662f2b3841f36b39283012d98bb50c65dd100b3ecacaf995968a4c63b498c7a9318119041aad93f6641016c62830ee332312ad461ce4c319790402ceb073d72e6454bea56176eb5af29635dbade52b3f970b7218944c5b361e771bb8f35301dc78c3b8f1c771d40c28b51d64d05a259c736df85c3d48b87ab5a0bce6116806d2ef2cee2e198bce6fac94da733ac0b69572fb2ae5f6158c5eaaaf5e31289a6175c8bf77f8c65e5100b3ca7d184b9994aa2e2e18cbbc2016814fa30163442)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6470 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 4 12 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0xef7761deeeda80cf67646a0d615d1d91c43ae709744b82e615f9cc2c2b6ae646d5886e5b10dc75ec278ed9704a46ddb591bd255376d5d6d5ca4dab075b353c366a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6471 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x80597100b38201716012653fdb6f7f9f56ef77adfabbbbf57767dd42cf96281e18f63db1b6528700f4731de40ff3c3220)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6472 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x369c772e5c0da8c1ccb4e219528a6d45ea526365c983b4198bc928ca9d2631f24c605930fc2771996483fe3e58147cb026f962162a85541715281e57103cade46454c30bb25c2dc70a25260f96e4832a33b8ddf1530ccee3c79dc75189948c2e1eaa262768cc5e67cadc31e2d4a185e742894a83e54907ca960b8b6c0f29881e52f03ca594a1b829436b52868b192e1546f7ca8def18c9fd8a348394690347409f880a12a039f23449e2793ed8d1d149e57a136a1d3e58054da876f961a13c79aa6d4397cb0cf192e11f2c353e58694992ff1602444a2a63c31ae3b93d11530c8ee7f1c28e9b8994d62e51be262808945497cadbb1029dcd0772c3884d86179f0a258a118d1c1f2a382e37903ca560794a40f293),
      (42, 0x2325bebbdde977bbc73a218140972bf56f17eae84a033ddfaba0464b7b7eae82fd5cfdcc2cab98582730b033813c670277c64b7e9bd47335b86e327f4ccab8a72d88f1a23913c9bf468cfa98a968f96029f2c05be58707cb0e49e3b69f2c37be58718c96f8f961d1f2c39c64fe87cb0dcf961b63a0119b44d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6473 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6474 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xb7af096f5f72debeda4c97eb7afbd6f5f76debed5088df33a62e674c5ae2b71dc56e4b8adcf715b8ae2b735c56ec0d93596f5a66deb505bd698b7ad3f6f5b06deb4f5bd6c0ac29396f5a5edeb4e5bd6bdb7ad376f5af2deb5d8b946db7ad7f6f5afa2c0c045815089838b1307662c1084581f18984424b1542be674db40e4b55c3768b11ecd51cd96b8aa616fd4c3fa69476c58ed3ab1da6d6183b2c3075d860f0b0c1df5f103ebe204d717a7addc5f478dc967716a02b190d8cc53e781eb0e1bd58268aa3425405b9ea6e58541738a02dd33e7814363764f9e009e4ab74f7b0e9ef651c69df38d7054c2dea987f3d28f33a4dac3478cb0e34e2202b5a38d38d44694a8446ed018b49f3c081b27967ceffcf255a),
      (60, 0x4992dc8e683af770b9b5a0e5012dd72238e949bedbd788b7afc56f5f85264b6dbd7e4b7afc76f5f8140493de1702b7afd96f5e3adebf5dbd7ea498d956f5fbadebf6dbd7e9b7af236f5e42debf85bd78fb7afdf5841c2ec9a45c58b4b8b16771630eeaa515c56e9b8add1715bb6deb52dbd6a4b7ad916f5a8edeb63d6149eb7ad456f5b12deb50dbd6c3b7ad842e1ea2deb635bd6c54993028e68429ef681b5a235012d97224f6e449dd293ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6475 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 8 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x631d215025c8fd5de5fabbc398587c63a958c45013c9be3e589e7cb13ef962871889464812f6a30719105f71d8c763b12852871d8c7583188ad6280b44f27d69b50f1f2c4e3e589dc46202830601060bfa0c1883fba947f45030ea829fd13f3fba967f4507082a8610546c18a1180a85afe592df0918)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6476 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 2, 3, 2, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6477 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 2, 0, 2, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6478 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 2, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6479 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 2, 0, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0xce0f8e6d6790da7366707c436ba926d44fb31593662b76ce0f719f9b63383dae6a938cc564597adc3280ee650227)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0161
